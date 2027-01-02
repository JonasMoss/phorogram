#!/bin/sh
# About five minutes, one process.
cd "$(dirname "$0")" && g++ -O3 -march=native -o ${TMPDIR:-/tmp}/vs_check check.cpp || exit 1
{ for m in shrink edge tie count "excess 1500"; do ${TMPDIR:-/tmp}/vs_check $m; done; } | tee output.txt
