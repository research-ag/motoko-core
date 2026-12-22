#!/usr/bin/env bash
# Downloads the pinned tools into ./tools (Linux x86-64). Needs curl, python3
# and rustup; compare.sh also needs wasmtime.
set -e
. "$(dirname "$(readlink -f "$0")")/../env.sh"
mkdir -p "$P"/tools/{dl,verus,moc}; cd "$P/tools/dl"
VERUS=0.2026.12.20.7c69201 MOC=1.16.0
curl -sSfLO "https://github.com/verus-lang/verus/releases/download/release/$VERUS/verus-$VERUS-x86-linux.zip"
curl -sSfLO "https://github.com/caffeinelabs/motoko/releases/download/$MOC/motoko-Linux-x86_64-$MOC.tar.gz"
sha256sum -c <<S
eadaef1792343e7bb8c220d63411d228d898085f5a66bca79e15754cf443b365  verus-$VERUS-x86-linux.zip
a56f96abca9274c916d0ef5af0b895787eb8ec364878304173d53d671485898b  motoko-Linux-x86_64-$MOC.tar.gz
S
python3 -I -m zipfile -e "verus-$VERUS-x86-linux.zip" ../verus
chmod u+x ../verus/verus-x86-linux/{verus,rust_verify,z3,cargo-verus}
tar xzf "motoko-Linux-x86_64-$MOC.tar.gz" -C ../moc
rustup toolchain install "$RUSTUP_TOOLCHAIN" --profile minimal --no-self-update
