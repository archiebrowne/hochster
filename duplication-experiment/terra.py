"""Codex judge using the upstream protocol's read-only source tools."""

import json
import os
import re
import signal
import subprocess
import sys
import tempfile
import time
from pathlib import Path

MODEL = "gpt-6.1-terra"
SOURCE_TOOLS = Path(__file__).resolve().parent / "upstream" / "source_tools.py"
ENV = {
    key: value for key, value in os.environ.items()
    if key not in {"OPENAI_API_KEY", "OPENAI_BASE_URL", "CODEX_API_KEY", "CODEX_THREAD_ID"}
}
SETTINGS = {
    "approval_policy": "never",
    "project_doc_max_bytes": 0,
    "web_search": "disabled",
    "developer_instructions": "",
    "include_apps_instructions": False,
    "include_collaboration_mode_instructions": False,
    "skills.include_instructions": False,
    "skills.bundled.enabled": False,
    "tools.update_plan.enabled": False,
    "tools.experimental_request_user_input.enabled": False,
    "mcp_servers.sources.required": True,
    "mcp_servers.sources.default_tools_approval_mode": "auto",
    **dict.fromkeys([
        "features.shell_tool", "features.shell_snapshot", "features.plugins",
        "features.remote_plugin", "features.apps", "features.hooks", "features.memories",
        "features.code_mode", "features.code_mode_only", "features.multi_agent",
        "features.multi_agent_v2", "features.deferred_executor", "features.enable_fanout",
        "features.context_management", "features.current_time_reminder", "features.token_budget",
        "features.request_permissions_tool", "features.tool_suggest", "features.js_repl",
        "features.view_image", "features.image_generation", "features.goals",
    ], False),
    "features.skip_host_skill_discovery": True,
}


class UsageLimit(Exception):
    pass


def execute(command, message, cwd, timeout):
    with subprocess.Popen(
        command, cwd=cwd, env=ENV, stdin=subprocess.PIPE, stdout=subprocess.PIPE,
        stderr=subprocess.PIPE, text=True, start_new_session=True,
    ) as proc:
        try:
            stdout, stderr = proc.communicate(message, timeout=timeout)
        except subprocess.TimeoutExpired:
            os.killpg(proc.pid, signal.SIGKILL)
            proc.communicate()
            raise
        return subprocess.CompletedProcess(command, proc.returncode, stdout, stderr)


def judge(system, message, schema_path, cwd, roots, log_prefix, effort, timeout):
    system = system.replace(
        "with the Read, Grep and Glob tools", "with the sources MCP tools Read, Grep and Glob"
    )
    started = time.monotonic()
    with tempfile.TemporaryDirectory(prefix="hochster-terra-") as directory:
        scratch = Path(directory)
        prompt = scratch / "system.md"
        prompt.write_text(system)
        answer = scratch / "verdict.json"
        command = [
            "codex", "exec", "--ignore-user-config", "--ignore-rules", "--ephemeral",
            "--skip-git-repo-check", "--sandbox", "read-only", "--json", "--color", "never",
            "--model", MODEL, "--output-schema", str(schema_path),
            "--output-last-message", str(answer),
        ]
        settings = {
            **SETTINGS,
            "model_reasoning_effort": effort,
            "model_instructions_file": str(prompt),
            "mcp_servers.sources.command": sys.executable,
            "mcp_servers.sources.args": [str(SOURCE_TOOLS), str(cwd), *map(str, roots)],
        }
        for key, value in settings.items():
            command.extend(["-c", f"{key}={json.dumps(value)}"])
        run = execute([*command, "-"], message, cwd, timeout)
        log_prefix.with_suffix(".jsonl").write_text(run.stdout)
        log_prefix.with_suffix(".stderr").write_text(run.stderr)
        events = [json.loads(line) for line in run.stdout.splitlines() if line.strip()]
        completed = [event for event in events if event.get("type") == "turn.completed"]
        if run.returncode or not completed or not answer.exists():
            evidence = run.stdout[-2200:] + run.stderr[-1200:]
            if re.search(r"usage limit|too many requests|\brate.limit\b|\b429\b", evidence, re.I):
                raise UsageLimit(evidence[-1800:])
            raise RuntimeError(f"Codex exited {run.returncode}: {evidence[-1300:]}")
        for event in events:
            item = event.get("item", {})
            if item.get("type") in {"command_execution", "file_change", "web_search"}:
                raise RuntimeError("Codex used a non-source tool. See the local transcript.")
            if item.get("type") == "mcp_tool_call":
                if item.get("server") != "sources" or item.get("tool") not in {"Read", "Grep", "Glob"}:
                    raise RuntimeError("Codex used an unexpected MCP tool. See the local transcript.")
                if re.search(r"requires approval|permission denied|not allowed", str(item.get("error")), re.I):
                    raise RuntimeError("The judge was denied source access. See the local transcript.")
            if event.get("type") in {"thread.started", "turn.started", "turn.completed"}:
                if event.get("model", MODEL) != MODEL:
                    raise RuntimeError(f"Codex reported an unexpected model: {event['model']}")
        return (
            json.loads(answer.read_text()), completed[-1]["usage"],
            round((time.monotonic() - started) * 1000),
        )
