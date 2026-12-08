#!/usr/bin/env python3
"""Regenerate and independently verify the complete exact six-point result.

Requirements: Python3 and a C++17 compiler named g++ (or set CXX).
The independent mathematical replay uses only the Python standard library.
"""
import os
from pathlib import Path
import subprocess
import sys

HERE = Path(__file__).resolve().parent


def main():
    compiler = os.environ.get("CXX", "g++")
    executable = HERE / "exact_six"
    subprocess.run([compiler, "-O3", "-std=c++17", "-Wall", "-Wextra",
                    str(HERE / "exact_six.cpp"), "-o", str(executable)], check=True)
    with (HERE / "full_run.log").open("w") as log:
        result = subprocess.run([str(executable), "100000", "0",
                                 str(HERE / "certificates.csv")], stdout=log)
    # Status2 reports the expected one failed partition (not a failed H proof).
    if result.returncode != 2:
        raise RuntimeError(f"Unexpected enumeration status: {result.returncode}")
    log = (HERE / "full_run.log").read_text()
    expected = "SUMMARY checked=268989 of=268989 passed=268988 cutoff=0 failed=1 "
    if expected not in log:
        raise RuntimeError("Incomplete or changed enumeration; inspect full_run.log")
    print(log.splitlines()[-1], flush=True)
    subprocess.run([sys.executable, str(HERE / "exceptional_hoffman.py")], check=True)
    subprocess.run([sys.executable, str(HERE / "verify_n6.py")], check=True)
    print("Complete exact replay passed: no H counterexample on at most six points.")


if __name__ == "__main__":
    main()
