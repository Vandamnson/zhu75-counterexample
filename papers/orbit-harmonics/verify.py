"""Run the supplementary calculations and compare their output with the tables."""
from pathlib import Path
import re
import subprocess
import sys

if sys.version_info < (3,9):
    raise SystemExit("Use Python 3.9 or later.")
root = Path(__file__).resolve().parent/"checks"
for name in ("profiles","product","check","cubic","colors"):
    expected = (root/(name+".txt")).read_text(encoding="utf-8")
    p = subprocess.run([sys.executable, "-I", "-B", "-c",
                        "import runpy,sys;sys.path.insert(0,'.');"
                        "runpy.run_path(sys.argv[1],run_name='__main__')",
                        name+".py"], cwd=root, check=True,
                       text=True, encoding="utf-8",stdout=subprocess.PIPE)
    if p.stdout != expected:
        raise SystemExit("Output mismatch in "+name+".py")
    print("Verified", name+".txt", flush=True)

# Compare the typeset examples as well as the saved program output.
computed = {}
for line in (root / "check.txt").read_text(encoding="utf-8").splitlines():
    if re.fullmatch(r"\d+ \d+ \d+ -?\d+", line):
        a, b, degree, value = map(int, line.split())
        computed[a, b] = degree, value

source = (root.parent / "main.tex").read_text(encoding="utf-8")
rows = source.split(r"\captionof{table}{Sample pairings", 1)[0].rsplit(r"\midrule", 1)[-1]
seen = set()
for line in rows.splitlines():
    if "&" not in line:
        continue
    pair, _, degree, value, _ = (cell.strip().strip("$") for cell in line.split("&"))
    key = tuple(map(int, pair.strip("()").split(",")))
    printed = int(degree), int(value.replace(r"\,", ""))
    if computed.get(key) != printed:
        raise SystemExit(f"Table 1 at {key} gives {printed}, computed {computed.get(key)}")
    if key in seen:
        raise SystemExit(f"Duplicate Table 1 entry at {key}")
    seen.add(key)
if len(seen) != 5:
    raise SystemExit(f"Expected 5 examples in Table 1, found {len(seen)}")
print("Verified the degrees and pairings in Table 1")
