#!/bin/sh
# Build one module, or the library and both audits. Preserve Lake's exit status.
# Usage: sh build.sh [Module.Name]
export PATH="$HOME/.elan/bin:$PATH"
cd "$(dirname "$0")"
if [ "$#" -eq 0 ]; then
  exec lake build
else
  exec lake build "$@"
fi
