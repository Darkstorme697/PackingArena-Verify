#!/usr/bin/env bash
# Prepares a machine of GitHub (Ubuntu 24.04) to judge the proofs of others:
#
#     sudo bash tools/setup_judge.sh
#
# A proof is a program. Lean compiles it in a sandbox (bubblewrap), which hides the home
# folders, the other programs and the network. The user of these machines may do anything:
# use sudo, and talk to Docker. So that the sandbox is not the only barrier, the judge is
# a user of its own, without any right:
#
#     sudo -u judge env -i HOME=/home/judge PATH=/home/judge/.elan/bin:/usr/bin:/bin \
#         python3 /opt/checker/tools/judge_lean.py --mathlib /opt/mathlib ...
set -euo pipefail

ELAN=https://github.com/leanprover/elan/releases/download/v4.5.0/elan-x86_64-unknown-linux-gnu.tar.gz
ELAN_SHA256=797beeb1244d07a6887942f85b32b5c03339c5a69adbb24ffa6ca747eb6bd5e4

here=$(cd "$(dirname "$0")/.." && pwd)

apt-get update -q
apt-get install -y -q bubblewrap
# The sandbox needs user namespaces, which Ubuntu 24.04 keeps from ordinary programs.
sysctl -w kernel.apparmor_restrict_unprivileged_userns=0
useradd --create-home judge

# The judge reads the checker and cannot change it.
mkdir /opt/checker
cp -r "$here/packing_verify" "$here/tools" "$here/lean" "$here/data" "$here/tests" /opt/checker/
chmod -R a+rX /opt/checker

# Mathlib is outside the home folders: the sandbox hides them.
install -d -o judge /opt/mathlib
cp "$here"/lean/{lakefile.toml,lake-manifest.json,lean-toolchain,Definitions.lean} /opt/mathlib/
chown -R judge /opt/mathlib

cd /
sudo -u judge env -i HOME=/home/judge PATH=/home/judge/.elan/bin:/usr/bin:/bin ELAN="$ELAN" ELAN_SHA256="$ELAN_SHA256" bash -euo pipefail -c '
  cd "$HOME"
  curl -sSfL -o elan.tar.gz "$ELAN"
  echo "$ELAN_SHA256  elan.tar.gz" | sha256sum --check
  tar xzf elan.tar.gz
  ./elan-init -y --default-toolchain none
  cd /opt/mathlib
  lake exe cache get
  lake build Definitions'
