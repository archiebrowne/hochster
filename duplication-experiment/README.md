# Mathlib duplication experiment

This experiment applies the Tau Ceti duplication indicator to the autoformalisation of
Hochster's theorem and the supplied human archive, FMLJohn-HochsterTheorem-9274ecd.
The autoformalisation source is from commit c69d77f30c0b0a59bb8dff72fb81aa0afeab983e.
The results manifest records SHA-256 hashes for the Lean sources and Lake manifests.

The census covers source-declared theorems, lemmas, definitions, structures,
abbreviations and instances. It includes private declarations and the four comparator
declarations in Challenge.lean and Solution.lean. The upstream source scanner
collects each declaration and its surrounding context. Lean's compiled declaration
index supplies fully qualified names, including instance names, and cross-checks
coverage.

Each target gets a fresh Claude Code session with Claude Sonnet 5.5 at high effort.
The judge receives the upstream system prompt, message template and answer schema,
and gets Read, Grep and Glob access to the formalisation and to the Mathlib, Batteries
and Lean core sources pinned by its project. For declarations other than theorems or
lemmas, the system prompt adds the replacement criterion in [non-theorem.md](non-theorem.md).
Both projects pin Mathlib at 8f9d9cff6bd728b17a24e163c9402775d9e6a365.

A positive verdict is either a duplicate or a special case that the judge can
derive or express in one or two short lines using a single substantive library
declaration. The verdict records the candidate, source path, proposed derivation
and whether the original proof already uses it. The independent citation check
resolves the cited name in the pinned Lean environment. The headline rates are the
judge's first-pass findings.

The [experiment protocol](https://taucetiproject.org/blog/2026-10-28-simple-quality-indicators-for-lean-libraries/)
and [upstream repository](https://github.com/RemyDegenne/lean-quality-indicators/tree/09c11a92a869045066fc003517031e96534b5d89/indicators/duplicates-mathlib)
describe the original theorem indicator. Files under [upstream](upstream) are
unchanged copies from that revision, distributed under its [Apache 2.0 licence](upstream/LICENSE).

## Results

| Formalisation | Judged | Duplicates | Short special cases | Flagged |
| --- | ---: | ---: | ---: | ---: |
| Archived human | 325 | 2 | 22 | 24 (7.4%) |
| Autoformalisation | 228 | 1 | 14 | 15 (6.6%) |

The [verdicts](results/verdicts.jsonl) record one result per declaration. The
[summary](results/summary.json) includes the breakdown for theorem and lemma targets
and the number of flagged declarations whose original code uses the cited result.

Lean resolved 38 of the 39 reported citation strings directly. The remaining
citation described the anonymous Pi instance in Mathlib/RingTheory/Nilpotent/Defs.lean.
Its generated name is `instIsReducedForall`. A Mathlib-only Lean check confirmed
that `inferInstance` supplies the type of `Pi.isReduced_of_forall_isReduced`
from the archived human code. The exact strings and resolution results are in
[citations.jsonl](results/citations.jsonl).

## Reproduce

Use Python 3.10 or later, Lean and Lake, and an authenticated first-party Claude
Code subscription. Build the autoformalisation with both comparator targets and
run a normal Lake build in a copy of the human archive. Run these commands from
the autoformalisation repository.

~~~sh
lake build Hochster Challenge Solution
python3 duplication-experiment/run.py prepare --human /path/to/built/human/archive
python3 duplication-experiment/run.py run --jobs 16
python3 duplication-experiment/run.py summarize --export duplication-experiment/results
lake env lean --run duplication-experiment/CheckCitations.lean \
  duplication-experiment/results/verdicts.jsonl \
  > duplication-experiment/results/citations.jsonl
~~~

The run saves completed verdicts as it goes. Repeat the run command to pick up
pending targets after a failed request or a subscription reset. Local logs and
judge workspaces live in the ignored .work directory.
