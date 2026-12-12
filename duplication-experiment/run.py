#!/usr/bin/env python3
"""Census the two Lake projects and run the pinned duplication judge."""

import argparse
import fcntl
import hashlib
import itertools
import json
import os
import re
import subprocess
import sys
from collections import Counter
from concurrent.futures import FIRST_COMPLETED, ThreadPoolExecutor, wait
from datetime import datetime, timezone
from pathlib import Path

import terra

HERE = Path(__file__).resolve().parent
UPSTREAM = HERE / "upstream"
sys.path.insert(0, str(UPSTREAM))
import leanscan

SONNET = "claude-sonnet-5-5"
MODELS = {"sonnet": SONNET, "terra": terra.MODEL}
EFFORT = "high"
PROTOCOL_REV = "09c11a92a869045066fc003517031e96534b5d89"
KINDS = leanscan.THEOREM_KW | {
    "def", "abbrev", "structure", "class", "inductive", "coinductive",
    "instance", "opaque", "axiom", "irreducible_def", "alias",
}
POSITIVE = {"duplicate", "special_case"}
SCHEMA = json.loads((UPSTREAM / "schema.json").read_text())
PROMPT = (UPSTREAM / "prompt.md").read_text()
MESSAGE = (UPSTREAM / "message.md").read_text()
ADAPTATION = (HERE / "non-theorem.md").read_text()
CLAUDE_ENV = {
    key: value
    for key, value in os.environ.items()
    if key not in {
        "ANTHROPIC_API_KEY", "ANTHROPIC_AUTH_TOKEN", "ANTHROPIC_BASE_URL",
        "CLAUDE_CODE_OAUTH_TOKEN", "CLAUDE_CODE_USE_BEDROCK", "CLAUDE_CODE_USE_VERTEX",
        "CLAUDE_CODE_USE_FOUNDRY", "CLAUDECODE", "CLAUDE_CODE_ENTRYPOINT",
    }
}


def output(command, cwd=None, env=None):
    return subprocess.check_output(command, cwd=cwd, env=env, text=True).strip()


def read_json(path):
    return json.loads(path.read_text())


def write_json(path, value):
    temporary = path.with_suffix(path.suffix + ".tmp")
    temporary.write_text(json.dumps(value, ensure_ascii=False, indent=2) + "\n")
    temporary.replace(path)


def sha256(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def protocol_hashes():
    return {
        path.name: sha256(path) for path in (
            UPSTREAM / "prompt.md", UPSTREAM / "message.md", UPSTREAM / "schema.json",
            UPSTREAM / "config.toml", UPSTREAM / "leanscan.py", HERE / "non-theorem.md",
        )
    }


def dependency_roots(project, manifest):
    roots = {}
    for name in ("mathlib", "batteries"):
        package, = (p for p in manifest["packages"] if p["name"] == name)
        directory = (project / manifest["packagesDir"] / name).resolve()
        actual = output(["git", "rev-parse", "HEAD"], cwd=directory)
        if actual != package["rev"] or output(["git", "status", "--porcelain"], cwd=directory):
            raise ValueError(f"{directory} must be a clean checkout of {package['rev']}")
        roots[name] = {"path": str(directory), "revision": actual}
    toolchain = (project / "lean-toolchain").read_text().strip()
    prefix = output(["lean", "--print-prefix"], cwd=project)
    core = Path(prefix) / "src" / "lean"
    if not core.is_dir() or prefix != output(["lean", f"+{toolchain}", "--print-prefix"], cwd=project):
        raise ValueError(f"Lean core for the pinned toolchain is unavailable in {project}")
    roots["lean"] = {"path": str(core), "revision": toolchain}
    return roots


def targets_for_file(source, compiled, project, relative):
    text = source.read_text()
    # Check the source census against Lean's declaration ranges and resolved names.
    declarations, docs = leanscan.scan(text, kinds=KINDS)
    names = read_json(compiled)["decls"]
    remaining = {
        name: span for name, span in names.items()
        if not name.lstrip("«").startswith("_aux_")
    }
    targets = []
    for declaration in declarations:
        command = declaration.cmd
        head_line = text.count("\n", 0, command.head_pos)
        matches = [
            name for name, span in remaining.items()
            if span[0] == command.line - 1 or span[4] == head_line
        ]
        if len(matches) != 1:
            raise ValueError(f"{relative}:{command.line}: expected one named declaration, got {matches}")
        name, = matches
        del remaining[name]
        source_kind = command.head
        targets.append({
            "id": f"{project}-{relative.with_suffix('').as_posix().replace('/', '-')}-{head_line + 1}",
            "project": project,
            "path": relative.as_posix(),
            "line": command.line,
            "end_line": declaration.end_line,
            "name": name,
            "kind": source_kind,
            "auxiliary": relative.as_posix() in {"Challenge.lean", "Solution.lean"},
            "private": "private" in command.mods,
            "deprecated": declaration.deprecated,
            "snippet": leanscan.render_context(
                text, docs, declaration, keep_docs=source_kind not in leanscan.THEOREM_KW
            ),
        })
    if remaining:
        raise ValueError(f"{relative}: declarations missed by source scanner: {sorted(remaining)}")
    return targets


def prepare(args):
    if (args.work / "manifest.json").exists():
        raise ValueError(f"{args.work} already has a manifest. Use run to resume.")
    args.work.mkdir(parents=True, exist_ok=True)
    manifest = {
        "upstream_revision": PROTOCOL_REV,
        "protocol_sha256": protocol_hashes(),
        "projects": {},
    }
    for project, root, library, main_files in (
        ("auto", args.auto.resolve(), "Hochster", ("Hochster.lean", "Challenge.lean", "Solution.lean")),
        ("human", args.human.resolve(), "HochsterTheorem", ("HochsterTheorem.lean",)),
    ):
        lake_manifest = root / "lake-manifest.json"
        dependencies = dependency_roots(root, read_json(lake_manifest))
        files = sorted(p.relative_to(root) for p in (root / library).rglob("*.lean"))
        files.extend(Path(name) for name in main_files)
        source_root = args.work / "sources" / project
        targets = []
        for file in files:
            source = root / file
            compiled = root / ".lake/build/lib/lean" / file.with_suffix(".ilean")
            targets.extend(targets_for_file(source, compiled, project, file))
            copy = source_root / file
            copy.parent.mkdir(parents=True, exist_ok=True)
            copy.write_bytes(source.read_bytes())
        manifest["projects"][project] = {
            "dependencies": dependencies,
            "library": library,
            "lake_manifest_sha256": sha256(lake_manifest),
            "source_sha256": {file.as_posix(): sha256(source_root / file) for file in files},
            "target_count": len(targets),
        }
        write_json(args.work / f"{project}-targets.json", targets)
        print(project, len(targets), dict(Counter(target["kind"] for target in targets)), flush=True)
    write_json(args.work / "manifest.json", manifest)


def user_message(target, dependencies):
    dirs = "\n".join(
        f"- {label} ({dependencies[key]['revision']}): " + chr(96) +
        dependencies[key]["path"] + chr(96)
        for key, label in (("mathlib", "Mathlib"), ("batteries", "Batteries"), ("lean", "Lean core"))
    )
    return MESSAGE.format(**target, dirs=dirs)


def validate_verdict(value):
    if not isinstance(value, dict) or value.keys() != SCHEMA["properties"].keys():
        raise ValueError("answer does not have the schema's fields")
    for name, field in SCHEMA["properties"].items():
        expected = str if field["type"] == "string" else bool
        if not isinstance(value[name], expected):
            raise ValueError(f"invalid type for {name}")
    if value["verdict"] not in SCHEMA["properties"]["verdict"]["enum"]:
        raise ValueError("unknown verdict")
    fields = [value[key].strip() for key in ("mathlib_declaration", "file", "derivation")]
    if value["verdict"] in POSITIVE and not all(fields):
        raise ValueError("positive verdict without a declaration, file and derivation")
    if value["verdict"] == "none_found" and (any(fields) or value["proof_uses_it"]):
        raise ValueError("none_found carries evidence of a positive result")


class SubscriptionLimit(Exception):
    pass


def judge_sonnet(system, message, cwd, deps, log_prefix, timeout):
    command = [
        "claude", "-p", "--model", SONNET, "--effort", EFFORT, "--tools", "Read,Grep,Glob",
        "--allowedTools", "Read,Grep,Glob", "--permission-mode", "dontAsk",
        "--safe-mode", "--restricted", "--strict-mcp-config", "--no-session-persistence",
        "--system-prompt", system, "--json-schema", json.dumps(SCHEMA),
        "--output-format", "stream-json", "--verbose",
    ]
    for dependency in deps.values():
        command.extend(["--add-dir", dependency["path"]])
    run = subprocess.run(
        command, cwd=cwd, env=CLAUDE_ENV, input=message,
        capture_output=True, text=True, timeout=timeout,
    )
    log_prefix.with_suffix(".jsonl").write_text(run.stdout)
    log_prefix.with_suffix(".stderr").write_text(run.stderr)
    events = [json.loads(line) for line in run.stdout.splitlines() if line.startswith("{")]
    for event in events:
        info = event.get("rate_limit_info")
        if info and (info.get("isUsingOverage") or info.get("status") == "rejected"):
            raise SubscriptionLimit(json.dumps(info))
    result = next((event for event in reversed(events) if event.get("type") == "result"), {})
    if run.returncode or result.get("is_error"):
        raise RuntimeError(str(result.get("result") or result.get("errors") or run.stderr)[-500:])
    init = next((event for event in events if event.get("subtype") == "init"), {})
    usage = result.get("modelUsage", {})
    if init.get("apiKeySource") != "none" or init.get("model") != SONNET or set(usage) != {SONNET}:
        raise ValueError("unexpected Claude Code authentication or model")
    return result.get("structured_output"), result.get("usage"), result.get("duration_ms")


def judge(target, work, manifest, timeout, judge_name):
    deps = manifest["projects"][target["project"]]["dependencies"]
    system = PROMPT
    if target["kind"] not in leanscan.THEOREM_KW:
        system += "\n\n" + ADAPTATION
    cwd = work / "sources" / target["project"]
    message = user_message(target, deps)
    judge_dir = verdict_directory(work, judge_name)
    logs = judge_dir / "logs"
    attempts = sorted(logs.glob(target["id"] + "-attempt-*.jsonl"))
    log_prefix = logs / f"{target['id']}-attempt-{len(attempts) + 1}"
    if judge_name == "terra":
        roots = [dependency["path"] for dependency in deps.values()]
        try:
            verdict, usage, duration = terra.judge(
                system, message, UPSTREAM / "schema.json", cwd, roots, log_prefix, EFFORT, timeout
            )
        except RuntimeError as exc:
            transcript = log_prefix.with_suffix(".jsonl")
            if transcript.exists():
                for line in reversed(transcript.read_text().splitlines()):
                    event = json.loads(line)
                    if event.get("type") == "turn.failed":
                        failure = event.get("error", {}).get("message", "")
                        if re.search(r"out of credits|usage limit|rate limit", failure, re.I):
                            raise terra.UsageLimit(failure) from exc
                        if failure:
                            raise RuntimeError(failure) from exc
            raise
    else:
        verdict, usage, duration = judge_sonnet(system, message, cwd, deps, log_prefix, timeout)
    validate_verdict(verdict)
    record = {
        **{key: value for key, value in target.items() if key != "snippet"},
        **verdict,
        "model": MODELS[judge_name],
        "effort": EFFORT,
        "usage": usage,
        "duration_ms": duration,
        "judged_utc": datetime.now(timezone.utc).isoformat(timespec="seconds"),
    }
    write_json(judge_dir / "results" / (target["id"] + ".json"), record)
    return record


def targets(work):
    lists = [read_json(work / f"{project}-targets.json") for project in ("auto", "human")]
    return [target for pair in itertools.zip_longest(*lists) for target in pair if target]


def check_prepared_sources(work, manifest):
    if manifest["protocol_sha256"] != protocol_hashes():
        raise ValueError("Judge prompts, schema or scanner changed after preparation")
    for project, inputs in manifest["projects"].items():
        for relative, digest in inputs["source_sha256"].items():
            if sha256(work / "sources" / project / relative) != digest:
                raise ValueError(f"{project} source changed: {relative}")
        for key in ("mathlib", "batteries"):
            dependency = inputs["dependencies"][key]
            directory = Path(dependency["path"])
            if (output(["git", "rev-parse", "HEAD"], cwd=directory) != dependency["revision"]
                    or output(["git", "status", "--porcelain"], cwd=directory)):
                raise ValueError(f"{project} dependency changed: {key}")


def verdict_directory(work, judge_name):
    return work / "terra" if judge_name == "terra" else work


def judge_metadata(judge_name):
    metadata = {"model": MODELS[judge_name], "effort": EFFORT}
    if judge_name == "terra":
        auth = subprocess.check_output(
            ["codex", "login", "status"], env=terra.ENV, stderr=subprocess.STDOUT, text=True
        )
        if "Logged in using ChatGPT" not in auth:
            raise ValueError("Codex needs an authenticated ChatGPT account")
        return {
            **metadata,
            "backend": "codex",
            "codex_cli": output(["codex", "--version"], env=terra.ENV),
            "source_tools_sha256": sha256(terra.SOURCE_TOOLS),
            "terra_runner_sha256": sha256(Path(terra.__file__)),
        }
    auth = json.loads(output(["claude", "auth", "status"], env=CLAUDE_ENV))
    if not (auth.get("loggedIn") and auth.get("authMethod") == "claude.ai"
            and auth.get("apiProvider") == "firstParty" and auth.get("subscriptionType")):
        raise ValueError("Claude Code needs an authenticated first-party subscription")
    return {**metadata, "claude_code": output(["claude", "--version"], env=CLAUDE_ENV)}


def run(args):
    manifest = read_json(args.work / "manifest.json")
    check_prepared_sources(args.work, manifest)
    judge_dir = verdict_directory(args.work, args.judge)
    judge_dir.mkdir(exist_ok=True)
    metadata = judge_metadata(args.judge)
    for directory in ("results", "logs"):
        (judge_dir / directory).mkdir(exist_ok=True)
    with (judge_dir / "run.lock").open("w") as lock:
        fcntl.flock(lock, fcntl.LOCK_EX | fcntl.LOCK_NB)
        metadata_file = judge_dir / "judge.json"
        if metadata_file.exists():
            if read_json(metadata_file) != metadata:
                raise ValueError("Judge settings differ from the existing run")
        else:
            if args.judge == "sonnet" and manifest.get("claude_code", metadata["claude_code"]) != metadata["claude_code"]:
                raise ValueError("Claude Code version differs from the prepared run")
            write_json(metadata_file, metadata)
        census = targets(args.work)
        todo = [t for t in census if not (judge_dir / "results" / (t["id"] + ".json")).exists()]
        completed = len(census) - len(todo)
        if args.limit:
            todo = todo[:args.limit]
        print(f"Starting {len(todo)} {metadata['model']} targets with {args.jobs} workers", flush=True)
        queue = iter(todo)
        blocked = False
        failures = []
        with ThreadPoolExecutor(max_workers=args.jobs) as executor:
            pending = {}

            def submit_next():
                target = next(queue, None)
                if target:
                    future = executor.submit(judge, target, args.work, manifest, args.timeout, args.judge)
                    pending[future] = target

            for _ in range(args.jobs):
                submit_next()
            while pending:
                done, _ = wait(pending, return_when=FIRST_COMPLETED)
                for future in done:
                    target = pending.pop(future)
                    try:
                        record = future.result()
                    except (SubscriptionLimit, terra.UsageLimit) as exc:
                        blocked = True
                        failures.append(target["id"])
                        print(f"Subscription limit: {exc}", file=sys.stderr, flush=True)
                    except Exception as exc:
                        failures.append(target["id"])
                        print(f"{target['id']}: {exc}", file=sys.stderr, flush=True)
                    else:
                        completed += 1
                        if completed % 10 == 0 or args.limit:
                            print(f"{completed}/{len(census)} {target['id']}: {record['verdict']}", flush=True)
                if not blocked:
                    while len(pending) < args.jobs:
                        previous = len(pending)
                        submit_next()
                        if len(pending) == previous:
                            break
        print(f"{completed}/{len(census)} valid verdicts; {len(failures)} failed calls", flush=True)
        return bool(failures)


def counts(records):
    verdicts = Counter(record["verdict"] for record in records)
    flagged = sum(verdicts[key] for key in POSITIVE)
    return {
        "judged": len(records),
        "duplicate": verdicts["duplicate"],
        "special_case": verdicts["special_case"],
        "none_found": verdicts["none_found"],
        "flagged": flagged,
        "proof_uses_it": sum(record["proof_uses_it"] for record in records),
    }


def summarize(args):
    manifest = read_json(args.work / "manifest.json")
    check_prepared_sources(args.work, manifest)
    judge_dir = verdict_directory(args.work, args.judge)
    records = []
    missing = []
    for target in targets(args.work):
        result = judge_dir / "results" / (target["id"] + ".json")
        if result.exists():
            record = read_json(result)
            validate_verdict({key: record[key] for key in SCHEMA["properties"]})
            checks = ("id", "project", "path", "line", "end_line", "name", "kind")
            if any(record[key] != target[key] for key in checks):
                raise ValueError(f"Verdict does not match target: {target['id']}")
            if record["model"] != MODELS[args.judge] or record["effort"] != EFFORT:
                raise ValueError(f"Verdict does not match judge: {target['id']}")
            records.append(record)
        else:
            missing.append(target["id"])
    summary = {}
    for project in manifest["projects"]:
        project_records = [record for record in records if record["project"] == project]
        summary[project] = {
            "all": counts(project_records),
            "theorems_and_lemmas": counts([
                record for record in project_records if record["kind"] in leanscan.THEOREM_KW
            ]),
            "other_declarations": counts([
                record for record in project_records if record["kind"] not in leanscan.THEOREM_KW
            ]),
        }
        print(project, len(project_records), "/", manifest["projects"][project]["target_count"],
              summary[project]["all"])
    if missing:
        print(f"{len(missing)} targets still pending")
        return True
    if args.export:
        metadata_file = judge_dir / "judge.json"
        if metadata_file.exists():
            manifest.pop("claude_code", None)
            manifest.update(read_json(metadata_file))
        for project in manifest["projects"].values():
            for dep in project["dependencies"].values():
                del dep["path"]
        args.export.mkdir(parents=True, exist_ok=True)
        write_json(args.export / "manifest.json", manifest)
        write_json(args.export / "summary.json", summary)
        with (args.export / "verdicts.jsonl").open("w") as file:
            for record in records:
                file.write(json.dumps(record, ensure_ascii=False) + "\n")
    return False


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--work", type=lambda value: Path(value).resolve(), default=HERE / ".work")
    commands = parser.add_subparsers(dest="command", required=True)
    prep = commands.add_parser("prepare")
    prep.add_argument("--auto", type=Path, default=HERE.parent)
    prep.add_argument("--human", type=Path, required=True, help="built copy of the archived project")
    prep.set_defaults(action=prepare)
    judge_parser = commands.add_parser("run")
    judge_parser.add_argument("--judge", choices=MODELS, default="sonnet")
    judge_parser.add_argument("--jobs", type=int, default=12)
    judge_parser.add_argument("--timeout", type=int, default=360)
    judge_parser.add_argument("--limit", type=int)
    judge_parser.set_defaults(action=run)
    summary_parser = commands.add_parser("summarize")
    summary_parser.add_argument("--judge", choices=MODELS, default="sonnet")
    summary_parser.add_argument("--export", type=Path)
    summary_parser.set_defaults(action=summarize)
    args = parser.parse_args()
    raise SystemExit(args.action(args))


if __name__ == "__main__":
    main()
