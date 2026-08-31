#!/usr/bin/env python3
"""Count physical Lean lines containing code, excluding comments and blanks."""

from __future__ import annotations

import argparse
from pathlib import Path


def count_code_lines(path: Path) -> int:
    """Count lines with at least one token outside Lean comments."""
    code_lines = 0
    block_comment_depth = 0
    string_delimiter: str | None = None
    escaped = False

    for line in path.read_text(encoding="utf-8").splitlines():
        has_code = False
        index = 0
        while index < len(line):
            character = line[index]
            next_character = line[index + 1] if index + 1 < len(line) else ""

            if block_comment_depth:
                if character == "/" and next_character == "-":
                    block_comment_depth += 1
                    index += 2
                elif character == "-" and next_character == "/":
                    block_comment_depth -= 1
                    index += 2
                else:
                    index += 1
                continue

            if string_delimiter:
                has_code = True
                if escaped:
                    escaped = False
                elif character == "\\":
                    escaped = True
                elif character == string_delimiter:
                    string_delimiter = None
                index += 1
                continue

            if character == "-" and next_character == "-":
                break
            if character == "/" and next_character == "-":
                block_comment_depth = 1
                index += 2
                continue
            if character in {"\"", "'"}:
                if character == "'" and not has_character_literal(line, index):
                    has_code = True
                    index += 1
                    continue
                string_delimiter = character
                has_code = True
                index += 1
                continue
            if not character.isspace():
                has_code = True
            index += 1

        if has_code:
            code_lines += 1

    return code_lines


def has_character_literal(line: str, start: int) -> bool:
    """Distinguish a character literal from an apostrophe in an identifier."""
    escaped = False
    for index in range(start + 1, len(line)):
        character = line[index]
        if escaped:
            escaped = False
        elif character == "\\":
            escaped = True
        elif character == "'":
            return True
        elif character.isspace():
            return False
    return False


def lean_files(paths: list[Path]) -> list[Path]:
    files: list[Path] = []
    for path in paths:
        if path.is_dir():
            files.extend(sorted(path.rglob("*.lean")))
        elif path.is_file() and path.suffix == ".lean":
            files.append(path)
        else:
            raise SystemExit(f"error: not a Lean file or directory: {path}")
    return sorted(set(files))


def main() -> None:
    parser = argparse.ArgumentParser(
        description="Count nonblank Lean lines after removing line and block comments."
    )
    parser.add_argument(
        "paths",
        nargs="*",
        type=Path,
        help="Lean files or directories (default: Hochster)",
    )
    parser.add_argument("--total-only", action="store_true", help="print only the total")
    arguments = parser.parse_args()

    files = lean_files(arguments.paths or [Path("Hochster")])
    total = 0
    for path in files:
        count = count_code_lines(path)
        total += count
        if not arguments.total_only:
            print(f"{path}: {count}")
    print(f"total: {total}")


if __name__ == "__main__":
    main()
