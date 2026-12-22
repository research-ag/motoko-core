# Source this before the check commands. The tools stay in ./tools.
P="$(cd "$(dirname "$(readlink -f "${BASH_SOURCE[0]}")")" && pwd)"
export RUSTUP_HOME="$P/tools/rustup" CARGO_HOME="$P/tools/cargo"
export RUSTUP_TOOLCHAIN=1.100.1-x86_64-unknown-linux-gnu
export PATH="$P/tools/verus/verus-x86-linux:$P/tools/moc:$HOME/.cargo/bin:$HOME/.local/bin:$PATH"
