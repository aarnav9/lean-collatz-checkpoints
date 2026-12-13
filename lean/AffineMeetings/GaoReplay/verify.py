"""Replay the affine-clock results with the repository's Lean toolchain.

Run from the repository root with
    lake env python3 lean/AffineMeetings/GaoReplay/verify.py
"""

import hashlib
import os
from pathlib import Path
import re
import subprocess
import tarfile
import tempfile


REVISION = "ff098740e4afc40ea1509d623134d17564ed9b31"
SHA256 = "c73b537c413db367194ecad235f254969fb13dc18dc17b2d343ecb74d01567c8"
URL = f"https://codeload.github.com/theswordofthemorning/gao-palomar/tar.gz/{REVISION}"
ROOT = Path(__file__).resolve().parents[3]
IMPORTS = re.compile(r"^(?:public )?import GaoCoalescence\.(\w+)", re.MULTILINE)


def build_upstream(archive, work, env):
    built = set()

    def build(name):
        if name in built:
            return
        path = Path("GaoCoalescence", f"{name}.lean")
        entry = f"gao-palomar-{REVISION}/{path.as_posix()}"
        with archive.extractfile(entry) as source_file:
            source = source_file.read().decode()
        for dependency in IMPORTS.findall(source):
            build(dependency)

        # Nat.padicValNat_def identifies the two spellings for all naturals.
        if name in {"UmbralRachas", "Lagartijas"}:
            source = source.replace("padicValNat 2 ", "multiplicity 2 ")
        if name == "Lagartijas":
            source = source.replace(":= pow_padicValNat_dvd\n", ":= pow_multiplicity_dvd _ _\n")
        (work / path).write_text(source)
        result = subprocess.run(
            ["lean", "-Dlinter.deprecated=false", "-o", path.with_suffix(".olean"), path],
            cwd=work, env=env, text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
        )
        if result.returncode:
            raise SystemExit(result.stdout)
        built.add(name)

    build("Tejonas")
    return len(built)


def main():
    if "LEAN_PATH" not in os.environ:
        raise SystemExit("Use lake env python3 lean/AffineMeetings/GaoReplay/verify.py")
    subprocess.run(
        ["lake", "build", "AffineMeetings.AffineClockClassification", "AffineMeetings.CheckpointMeetingClocks"],
        cwd=ROOT, check=True,
    )
    with tempfile.TemporaryDirectory(prefix="collatz-gao-") as temp:
        work = Path(temp)
        download = work / "source.tar.gz"
        subprocess.run(["curl", "-fsSL", "--retry", "2", "-o", download, URL], check=True)
        if hashlib.sha256(download.read_bytes()).hexdigest() != SHA256:
            raise SystemExit("Upstream source archive has a different SHA-256 digest")
        (work / "GaoCoalescence").mkdir()
        env = dict(os.environ)
        env["LEAN_PATH"] = os.pathsep.join((str(work), env["LEAN_PATH"]))
        print("Rebuilding the pinned coalescence proof", flush=True)
        with tarfile.open(download, "r:gz") as archive:
            count = build_upstream(archive, work, env)
        print(f"Rebuilt {count} upstream modules. Checking the bridge and its axioms.", flush=True)
        subprocess.run(
            ["lean", "-DwarningAsError=true", "lean/AffineMeetings/GaoReplay/CheckpointDensity.lean"],
            cwd=ROOT, env=env, check=True,
        )


if __name__ == "__main__":
    main()
