#!/usr/bin/env bash

set -euo pipefail

cd -- "$(dirname -- "$0")"
./scripts/subverso-rev.sh --check

(
    cd examples
    lake build
    lake build subverso-extract-mod
)

(
    cd book
    lake exe tpil
)

python3 scripts/check-publication.py
