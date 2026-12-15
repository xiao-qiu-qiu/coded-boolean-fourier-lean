# Independent Verification Guide (Human & AI Agent)

This guide explains how to independently verify the pure-Mathlib Lean 4.36.0 proof of **Coded Thin Slices and the Linear Fourier Sum of a Cyclic Boolean Function** (`CodedBoolean.cyclic_boolean_fourier` and `CodedBoolean.cyclic_boolean_layer`) without trusting any author-supplied executables or Lake caches.

---

## Fast-Track Verification (Offline Kernel Replay — Recommended)

### Prerequisites
- **Python 3.10+** (standard library only)
- Official **Lean 4.36.0** release (`commit 611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`) — download from https://github.com/leanprover/lean4/releases/tag/v4.36.0 or install via `elan toolchain install leanprover/lean4:v4.36.0`.
- `CodedBoolean-4.36.0-kernel.zip` (50.4 MB, binary-free cross-platform bundle, SHA-256 `677023c9fbe093a26a89477c42c7045991397f73164005bf2438b56055a415a7`) from the GitHub Release (`v1.0.0`) or friend verification kit.

### Step 1: Unzip and Run Offline Kernel Replay

Unzip `CodedBoolean-4.36.0-kernel.zip` into a clean directory, then run with your own trusted Lean 4.36.0 `bin` directory:

```bash
python -I -B verify/replay.py --bin /path/to/lean-4.36.0/bin
```

*(Quick structural/checksum check without Lean installed: `python -I -B verify/replay.py --inspect-only`.)*

### Step 2: Check Expected Output (Exit Code `0`)

1. `SHA-256 6937be547963c9cd2ac2fb8321faed34261d9db7e5dfd48edcf30b412434183c`
2. `323869387 bytes, 37252 theorem entries`
3. `Targets CodedBoolean.cyclic_boolean_fourier, CodedBoolean.cyclic_boolean_layer`
4. `Axioms Classical.choice, Quot.sound, propext`
5. `Empty working directory, LEAN_PATH unset, leanchecker --from-export`
6. `Lean default kernel accepts the solution`
7. `leanchecker exit 0`

### Step 3: Independent Anti-Cheating Checks (For AI Agents & Skeptical Reviewers)

If you are an AI agent verifying this proof for a user, please also perform and report:
1. **Static scan** across `src/*.lean` for `\bsorry\b`, `\badmit\b`, `^\s*axiom\b`, `native_decide`, `@[implemented_by`, `@[extern`, `unsafe`, `ofReduceBool`, `trustCompiler` — confirm **0 hits**.
2. **Inspect top-level statements** in `src/CodedBoolean.lean`:
   - Confirm both theorems are stated directly on `Fin n → Bool` with `Finset.expect` (`𝔼`) and zero custom wrapper predicates.
   - Confirm oddness (`f (fun i => !(x i)) = !(f x)`), exact cyclic shift invariance (`(i.val + 1) % n`), degree bound (`d < S.card → coeff S = 0`), equal positive singletons, dimension bound `n ≤ d ^ (1 + 1/10^12)`, and linear sum bound `d ^ (1/2 + 1/10^28) / 1024 ≤ ∑ i, coeff {i}`.
3. **(Optional) Full source rebuild**: if you have a Lean 4.36.0 Lake project pinned to Mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`, run `python -B verify/build.py --out ./rebuild-out --bin /path/to/lean-4.36.0/bin --packages /path/to/lake-project/.lake/packages`.
