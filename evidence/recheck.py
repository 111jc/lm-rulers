"""Reproduce the coordinate enumeration against the original released ZIP (C++17)."""
import argparse
import ast
import hashlib
from pathlib import Path
import re
import shutil
import subprocess
import tempfile
import zipfile

EXPECTED = "da8d84ae21ae1aa5f23bcf75538ef8c0012e480cd2d036538c9471cf31c597c2"


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("release", type=Path)
    args = parser.parse_args()
    if hashlib.sha256(args.release.read_bytes()).hexdigest() != EXPECTED:
        raise ValueError("This audit is pinned to the v1.0 research ZIP.")
    with tempfile.TemporaryDirectory(prefix="ruler-coordinate-replay-") as temporary:
        root = Path(temporary)
        (root / "source").mkdir()
        rows = {}
        with zipfile.ZipFile(args.release) as archive:
            if archive.testzip() is not None:
                raise ValueError("ZIP integrity check failed")
            manifest = archive.read("SHA256SUMS.txt").decode("utf-8").splitlines()
            for line in manifest:
                checksum, name = line.split("  ", 1)
                if hashlib.sha256(archive.read(name)).hexdigest() != checksum:
                    raise ValueError(f"Manifest mismatch for {name}")
            for name in archive.namelist():
                if not (name.startswith("Rulers/Certificates/") and name.endswith(".lean")):
                    continue
                contents = archive.read(name).decode("utf-8")
                for q, expr in re.findall(r"def core(\d+)\s*:\s*List Nat\s*:=\s*(\[.*?\])\.flatten", contents, re.S):
                    if int(q) in rows:
                        raise ValueError(f"Duplicate cutoff {q}")
                    chunks = ast.literal_eval(expr)
                    rows[int(q)] = [v for chunk in chunks for v in chunk]
            (root / "source/diameters.txt").write_bytes(archive.read("diameters.txt"))
        if sorted(rows) != list(range(3, 102)):
            raise ValueError("Missing half-words")
        (root / "independent-cores.txt").write_text(
            "".join(" ".join(map(str, [q, *rows[q]])) + "\n" for q in sorted(rows)), encoding="ascii")
        compiler = shutil.which("g++") or shutil.which("clang++")
        if compiler is None:
            raise RuntimeError("A C++17 compiler (g++ or clang++) is required")
        exe = root / "coordinate-audit.exe"
        subprocess.run([compiler, "-std=c++17", "-O3", str(Path(__file__).with_name("coordinate-audit.cpp")), "-o", str(exe)], check=True)
        subprocess.run([str(exe)], cwd=root, check=True)


if __name__ == "__main__":
    main()

