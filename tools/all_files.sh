#!/bin/sh
# All the files of a clone that only has some of them: git clone --depth=1 --filter=blob:none --sparse ..., then sh tools/all_files.sh
# GitHub sends some 8 MB a second to a connection, and the records are a gigabyte: eight connections take the parts of it at once.
# For publish.yml, and for the build of the site.
set -e
cd "$(dirname "$0")/.."
parts=$(mktemp -d)
trap 'rm -rf "$parts"' EXIT
git ls-tree -r HEAD data | cut -f 1 | cut -d ' ' -f 3 | sort -u | split -n r/8 - "$parts/"
pids=
for part in "$parts"/*; do
  # As git does by itself for the files that a command needs, but for all of them in one go.
  git -c fetch.negotiationAlgorithm=noop -c maintenance.auto=false fetch --quiet --no-tags --no-write-fetch-head --recurse-submodules=no \
    --filter=blob:none --stdin origin < "$part" &
  pids="$pids $!"
done
for pid in $pids; do wait "$pid" || true; done
# Git asks for what a connection that failed has left out, and stops when it cannot have it.
git -c checkout.workers=0 sparse-checkout disable
# Nothing is missing any more: a git that believes so reads the whole gigabyte again at each fetch.
git config --unset-all remote.origin.promisor
git config --unset-all remote.origin.partialclonefilter
