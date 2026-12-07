#!/usr/bin/env bash

set -euo pipefail

cd -- "$(dirname -- "$0")/book"
exec lake exe verso-serve
