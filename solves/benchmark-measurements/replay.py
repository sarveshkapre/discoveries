"""Run the eight fixed calculations in this directory and check their reports."""
import json
from pathlib import Path
import subprocess
import sys

HERE = Path(__file__).resolve().parent
REPORTS = {
    "stopped_population.py": "stopped-population-results.json",
    "check_stopped_population.py": "stopped-population-check-results.json",
    "verifier_audits.py": "verifier-audit-results.json",
    "check_polynomial.py": "polynomial-check-results.json",
    "polynomial_diagnostics.py": "polynomial-diagnostic-results.json",
    "check_triple_marks.py": "triple-check-results.json",
    "triple_marks.py": "triple-mark-results.json",
    "refinements.py": "refinements.json"
}


def run():
    for script, report in REPORTS.items():
        data = subprocess.check_output([sys.executable, "-BESs", script], cwd=HERE)
        if json.loads(data) != json.loads((HERE / report).read_text(encoding="utf-8")):
            raise ValueError(f"Reproduction mismatch in {report}")
        print("verified", report)


if __name__ == "__main__":
    run()
