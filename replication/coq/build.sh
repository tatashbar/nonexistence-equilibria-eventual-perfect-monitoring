#!/bin/sh
# One-command build and check.  Needs Coq 8.18 (Debian/Ubuntu: apt-get install coq).
# Usage: sh build.sh            (compiles a copy in a temporary directory)
set -e
src=$(cd "$(dirname "$0")" && pwd)
tmp=$(mktemp -d); trap 'rm -rf "$tmp"' EXIT
cd "$tmp"
files="Laws Fubini Core Payoff SharpA Game SharpB Main"
for f in $files; do cp "$src/$f.v" .; done
if grep -nE '\b(Admitted|admit|Axiom|Axioms|Parameter|Parameters|Conjecture|Abort|Unset|bypass_check)\b' ./*.v; then
  echo "FORBIDDEN WORD FOUND"; exit 1; fi
coqc --version
for f in $files; do echo "coqc $f.v"; coqc -q "$f.v"; done
echo "independent re-check of the compiled files (coqchk):"
coqchk -silent -o Main
echo "ALL CHECKED"
