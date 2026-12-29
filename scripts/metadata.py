"""Fail on mismatched metadata, statement limits, or proof-source restrictions."""
from pathlib import Path
from urllib.parse import urlsplit
import json
import re

import yaml


def check(label, value, expected):
    print(f"{label} = {value!r}")
    if value != expected:
        raise SystemExit(f"Expected {expected!r} for {label}")


def read(path):
    if path.is_symlink() or not path.is_file():
        raise SystemExit(f"Expected a regular file at {path}")
    return path.read_text(encoding="utf-8")


metadata = yaml.safe_load(read(Path("formalization.yaml")))
project = metadata["project"]
check("version", metadata["version"], "v0.4")
check("authors", project["authors"], ["Hirofumi Nakano"])
check("responsible_maintainers", project["responsible_maintainers"], ["Hirofumi Nakano"])
check("README excluded name occurrences", read(Path("README.md")).count("\u306a\u304b\u306e"), 0)
license_text = read(Path("LICENSE"))
check("LICENSE copyright and year", (
    "Copyright 2026 Hirofumi Nakano" in license_text,
    license_text.count("[" + "yyyy" + "]"),
), (True, 0))
print("Metadata checks passed (5/5)")

url = "https://github.com/nakanoh/a7-max-diameter-19"
check("project.repository", project["repository"], url)
check("repository.url", metadata["repository"]["url"], url)
revision = "d3dbc6f0a6e87ee69238d653b045db30ca5a6c63"
location = "FormalConjectures/Wikipedia/DiameterSimpleFiniteGroups.lean"
check("pinned source", any(
    s.get("revision") == revision and s.get("location") == location
    and s.get("id") == f"https://github.com/google-deepmind/formal-conjectures/blob/{revision}/{location}"
    for s in metadata["sources"]
), True)
check("comparator", json.loads(read(Path("comparator.json"))), {
    "challenge_module": "Challenge",
    "solution_module": "Solution",
    "theorem_names": ["A7.result"],
    "permitted_axioms": ["propext", "Quot.sound", "Classical.choice"],
})

for path in (Path("Challenge.lean"), Path("Solution.lean")):
    read(path)
forbidden = re.compile(r"\b(?:sorry|admit|axiom|native_decide|unsafe|implemented_by|sorryAx|ofReduceBool)\b")
files = 0
hits = []
for path in sorted(Path(".").rglob("*.lean")):
    if {".lake", ".git"}.intersection(path.parts):
        continue
    files += 1
    source = read(path)
    lines = source.splitlines()
    challenge = path == Path("Challenge.lean")
    if not lines or lines[0].strip() != "module":
        raise SystemExit(f"Missing module header in {path}")
    if len(lines) > (1000 if challenge else 10000):
        raise SystemExit(f"Line limit exceeded in {path}")
    if challenge:
        check("Challenge within 100 KiB", path.stat().st_size <= 100 * 1024, True)
    else:
        for number, line in enumerate(lines, 1):
            hits.extend(f"{path}:{number} {word}" for word in forbidden.findall(line))
check("proof token matches", hits, [])
print(f"Checked {files} Lean sources")

# Static screening supplements review. Report locations without echoing any
# potentially sensitive values. URLs outside known public hosts need review.
public_hosts = {
    "www.apache.org", "apache.org", "spdx.org", "lean-lang.org", "github.com",
    "raw.githubusercontent.com", "arxiv.org", "oeis.org", "hexagonmath.org",
    "palomar-registry.org", "data.palomar-registry.org", "journals.pnu.edu.ua",
    "doi.org", "en.wikipedia.org", "mathlib.org", "docs.github.com",
}
checks = {
    "local path": re.compile(
        r"(?<![\w/])/(?:working_dir|tmp|var/tmp|home|Users|workspace|workspaces|"
        r"mnt|private|root|content|run/user|opt|scratch|srv)/|[A-Za-z]:\\(?:Users|Temp)\\|file:/{2}"
    ),
    "credential": re.compile(
        r"(?i)(?:gh[pousr]_[a-z0-9]{20,}|github_pat_[a-z0-9_]{20,}|"
        r"sk-(?:proj-)?[a-z0-9_-]{24,}|(?:AKIA|ASIA)[A-Z0-9]{16}|"
        r"-----BEGIN (?:[A-Z0-9]+ )?PRIVATE KEY-----|"
        r"(?:authorization|token|password|api[_-]?key|secret)\s*[:=]\s*['\"]?"
        r"(?:bearer\s+)?[a-z0-9+._/-]{12,}|[?&](?:x-amz-signature|sig)=)"
    ),
}
urls = re.compile(r"""(?i)https?://[^\s"'<>]+""")
counts = dict.fromkeys([*checks, "unreviewed URL"], 0)
for path in sorted(Path(".").rglob("*")):
    if {".lake", ".git", "__pycache__"}.intersection(path.parts):
        continue
    if path.is_symlink():
        raise SystemExit(f"Unexpected symbolic link at {path}")
    if not path.is_file():
        continue
    for i, line in enumerate(path.read_text(encoding="utf-8", errors="replace").splitlines(), 1):
        for key, pattern in checks.items():
            if pattern.search(line):
                counts[key] += 1
                print(f"{path}:{i} {key}")
        for url in urls.findall(line):
            parsed = urlsplit(url)
            if parsed.hostname not in public_hosts or parsed.username is not None:
                counts["unreviewed URL"] += 1
                print(f"{path}:{i} unreviewed URL")
for key, count in counts.items():
    check(f"{key} matches", count, 0)
