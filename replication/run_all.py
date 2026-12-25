"""Run the seven programs and compare their output with expected_output.txt.

python -I run_all.py          run and compare
python -I run_all.py --write  run and write expected_output.txt
"""
from pathlib import Path
import subprocess
import sys

ROOT = Path(__file__).resolve().parent
PROGRAMS = ["two_player_identities.py", "two_player_reduction.py", "regret_upper_bound.py",
            "alternating_moves.py", "more_players.py",
            "three_player_table.py", "three_player_finite_tests.py"]

def run(name):
    return subprocess.check_output([sys.executable, "-I", "-B", str(ROOT/name)], cwd=ROOT, text=True)

result = "\n".join("== "+name+" ==\n"+run(name) for name in PROGRAMS)
result += "\nAll seven programs passed. They check finite cases and do not replace the proofs.\n"
print(result, end="")
saved = ROOT/"expected_output.txt"
if "--write" in sys.argv[1:]:
    saved.write_text(result, encoding="utf-8", newline="\n")
elif result != saved.read_text(encoding="utf-8"):
    raise SystemExit("Output differs from expected_output.txt")
