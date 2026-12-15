# Coded Thin Slices and the Linear Fourier Sum of a Cyclic Boolean Function (Lean 4)

[![Lean 4.36.0](https://img.shields.io/badge/Lean-4.36.0-blue.svg)](https://github.com/leanprover/lean4/releases/tag/v4.36.0)
[![Axioms](https://img.shields.io/badge/Axioms-propext%20%7C%20Classical.choice%20%7C%20Quot.sound-brightgreen.svg)](#verification-summary)
[![Pure Mathlib](https://img.shields.io/badge/Dependencies-Pure%20Mathlib-informational.svg)](#verification-summary)
[![License](https://img.shields.io/badge/License-Apache--2.0-lightgrey.svg)](LICENSE)

> [中文说明 (README_zh.md)](README_zh.md) · [English Paper PDF (8 pages)](paper/coded_boolean_fourier_paper.pdf) · [中文译本 PDF (4 pages)](paper/coded_boolean_fourier_paper_zh.pdf) · [Verification Guide](verify/AGENT_VERIFY_GUIDE.md)

An unconditional, **pure-Mathlib Lean 4.36.0** formalization and self-contained manuscript constructing, for **every** degree budget $d \ge 1$, an **odd, full-coordinate cyclically invariant** Boolean function $f : \{-1,1\}^n \to \{-1,1\}$ on near-linear dimension $n \le d^{1+10^{-12}}$ of degree $\le d$ whose equal positive singleton Fourier coefficients sum to at least $d^{1/2+10^{-28}}/1024$ — plus the matching level-$j$ corollary for all $1 \le j \le d$.

---

## Main Result

Let $\widehat{f}(S) = \mathbb{E}\big[f(X)\prod_{i \in S} X_i\big]$ on independent uniform signs $X \in \{-1,1\}^n$, and $S_j(f) = \sum_{|S|=j} \widehat{f}(S)$.

**Theorem 1 (`CodedBoolean.cyclic_boolean_fourier`).** For every integer $d \ge 1$, there exist $1 \le n \le d^{1+10^{-12}}$ and an **odd**, **cyclically invariant** Boolean function $f : \{-1,1\}^n \to \{-1,1\}$ of degree at most $d$ such that

$$
\widehat{f}(\{1\}) = \cdots = \widehat{f}(\{n\}) > 0, \qquad S_1(f) \ge \frac{d^{1/2 + 10^{-28}}}{1024}.
$$

**Corollary 1 (`CodedBoolean.cyclic_boolean_layer`).** For every pair of integers $1 \le j \le d$, there exist $1 \le n \le d^{1+10^{-12}}$ and a cyclically invariant Boolean function $f$ of degree at most $d$ with $\widehat{f}(S) = 0$ for all $|S| < j$, all nonzero level-$j$ coefficients equal and positive, and

$$
S_j(f) \ge \left(\frac{(d/j)^{1/2 + 10^{-28}}}{2048}\right)^j.
$$

### Context & Contribution

- Addresses the Gopalan–Servedio square-root degree bound question (O'Donnell, *Open Problems in Analysis of Boolean Functions*, 2012, p. 9; not its sharper majority variant).
- While OpenAI (Sept 26, 2026, Theorem 1.1) proved unbounded violations without a useful dimension-growth bound (and Towell's public verification added explicit recursive budgets), this work introduces a **distance-three dual-checksum leaf code**, **actual-sum thin slicing**, and a **35-bit cyclic necklace selector** to achieve explicit power gain, near-linear dimension $n \le d^{1+10^{-12}}$, oddness, and exact full-coordinate cyclic invariance simultaneously — with **zero** black-box external results.

---

## Formal Statements (Zero Custom Wrappers)

Both top-level theorems in [`lean/src/CodedBoolean.lean`](lean/src/CodedBoolean.lean) are stated directly on `Fin n → Bool` using uniform cube expectations `Finset.expect` and real arithmetic (`true` = $+1$, `false` = $-1$):

```lean
theorem cyclic_boolean_fourier (d : ℕ) (hd : 1 ≤ d) :
    ∃ (n : ℕ) (hn : 0 < n) (f : (Fin n → Bool) → Bool),
      let coeff := fun S : Finset (Fin n) =>
        𝔼 x : Fin n → Bool, (if f x then (1:ℝ) else -1) *
          ∏ i ∈ S, (if x i then (1:ℝ) else -1)
      (n : ℝ) ≤ (d : ℝ) ^ (1 + (1 : ℝ)/10^12) ∧
      (∀ x, f (fun i => !(x i)) = !(f x)) ∧
      (∀ x, f (fun i => x ⟨(i.val+1) % n, Nat.mod_lt _ hn⟩) = f x) ∧
      (∀ S : Finset (Fin n), d < S.card → coeff S = 0) ∧
      (∀ i j : Fin n, coeff {i} = coeff {j}) ∧
      (∀ i : Fin n, 0 < coeff {i}) ∧
      (d : ℝ) ^ (1/2 + (1 : ℝ)/10^28) / 1024 ≤ ∑ i : Fin n, coeff {i}
```

---

## Offline Kernel Replay (Zero Mathlib / Lake Needed)

Download the binary-free cross-platform kernel bundle `CodedBoolean-4.36.0-kernel.zip` (50.4 MB) from the **GitHub Release (`v1.0.0`)** assets, unzip it, and run with your own official **Lean 4.36.0** (`611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`) and Python 3.10+:

```bash
python -I -B verify/replay.py --bin /path/to/lean-4.36.0/bin
```

Expected verified output (exit code `0`):
- `SHA-256 6937be547963c9cd2ac2fb8321faed34261d9db7e5dfd48edcf30b412434183c`
- `323869387 bytes, 37252 theorem entries`
- `Targets CodedBoolean.cyclic_boolean_fourier, CodedBoolean.cyclic_boolean_layer`
- `Axioms Classical.choice, Quot.sound, propext`
- `Lean default kernel accepts the solution`
- `leanchecker exit 0`

See [`verify/AGENT_VERIFY_GUIDE.md`](verify/AGENT_VERIFY_GUIDE.md) for full standalone & AI-agent verification instructions.

---

## Verification Summary & Honest Boundaries

- **Proof corpus**: 41 pure-Mathlib modules, 717 declarations, 559 theorems; zero `sorry`, zero `admit`, zero custom axioms, zero `native_decide`.
- **Honest scope**: This addresses the general Boolean square-root degree question (not the majority variant); the explicit exponents ($10^{-28}$, $10^{-12}$) are not optimized, and deterministic finite search is not intended to be computationally efficient.

---

## AI Contribution Statement & Acknowledgements

> This work was conducted through human–AI collaboration. The core mathematical construction and Lean 4 formalization were developed **primarily by AI systems** (GPT-6.3-Astra via Dots and Codex) purely over Mathlib. **Gemini 4 Neon** (via Antigravity) assisted with independent top-level statement/axiom auditing, cross-platform verification-kit packaging, manuscript editing, the Chinese edition, and repository setup. The human author directed problem selection, workflow orchestration, independent verification, and academic integrity review, and assumes responsibility for the published results.

**Upstream Acknowledgements:** **Lean 4.36.0** and **Mathlib** (commit `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`).
