"""Negative checks for the axiom auditor, in temporary files outside the library."""

from pathlib import Path
import subprocess
import tempfile


project = Path(__file__).resolve().parents[1]
audit = (project / "BGK" / "AxiomAudit.lean").read_text()
marker = "open Lean Elab Command in\n"
assert audit.count(marker) == 1

probes = [
    (
        "ExtraAxiom",
        "public axiom BGK.auditAxiomProbe : False\n\n",
        "unapproved axiom BGK.auditAxiomProbe",
    ),
    (
        "AdmittedProof",
        "public theorem BGK.auditSorryProbe : False := by sorry\n\n",
        "unapproved axiom sorryAx",
    ),
]

with tempfile.TemporaryDirectory(prefix="bgk-audit-") as directory:
    for name, declaration, expected in probes:
        probe = Path(directory) / f"{name}.lean"
        probe.write_text(audit.replace(marker, declaration + marker))
        result = subprocess.run(
            ["lake", "env", "lean", str(probe)],
            cwd=project,
            text=True,
            stdout=subprocess.PIPE,
            stderr=subprocess.STDOUT,
            check=False,
        )
        if result.returncode == 0 or expected not in result.stdout:
            raise SystemExit(f"Audit negative check failed: {name}\n{result.stdout}")
        print(f"PASS: auditor rejected {name}.")
