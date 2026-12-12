# Factor-Width-3 Rank of the Cube, Weighted Circular Ladders, and $K_{2,3}$-Free Bipartite Graphs

> [!NOTE]
> **Disclaimer**: I do not understand this subfield and cannot manually vouch for the human-language prose — this is a spare-quota AI math + Lean 4 verification test. Please rely on the Lean 4 compiler (`0 sorry`, standard axioms only) and `code/verify_all.py` rather than my word.

**Author:** Ziyang Wang (`danton89@163.com`)  
**Date:** December 2026  
**Zenodo Concept DOI (always latest version):** [`10.5281/zenodo.25133088`](https://doi.org/10.5281/zenodo.25133088) (v1: [`10.5281/zenodo.25133089`](https://zenodo.org/records/25133089))  

## Overview

This repository accompanies the manuscript *"Factor-Width-3 Rank of the Cube, Weighted Circular Ladders, and $K_{2,3}$-Free Bipartite Graphs"*, which resolves **both open conjectures** in Section 6, Example 2 of Naomi Shaked-Monderer, *"On factor-width ranks"*, *Linear Algebra and its Applications* **752** (2027), 308–331 (online September 11, 2026, DOI `10.1016/j.laa.2026.09.011`):

1. **$\mathbb{F}_2$-Parity Lower Bound (Theorem 1.1 & Corollary 1.2):** For every $K_{2,3}$-free bipartite graph $G$ and every Hermitian matrix $A$ over $\mathbb{F} \in \{\mathbb{R}, \mathbb{C}\}$ with $G(A) = G$,
   $$2|E(G)| + o(G) \le 4\,\operatorname{frank}_3^{\mathbb{F}}(A),$$
   sharpened to $2|E(G)| + o(G) + 2p \le 4m'$ for any distinct-support factorization of length $m'$ with $p$ pure columns (so $p = 0$ at equality). For every odd hypercube $Q_d$ ($d = 2\ell+1 \ge 3$), $\operatorname{frank}_3^{\mathbb{F}}(A) \ge (d+1)2^{d-2}$. At $d = 3$, this proves $\operatorname{frank}_3^{\mathbb{F}}(A) \ge 8$ uniformly across all factor widths and both fields $\mathbb{R}$ and $\mathbb{C}$, **confirming Shaked-Monderer's lower-bound conjecture** (originally posed in the factor-width-$3$ case).
2. **Disproof of the Factor-Width-$2$ Minimum Conjecture ($\operatorname{frank}_3(W W^\top) = 10$) & Arbitrary-Weight Circular Ladders (Theorem 1.3):** Using opposing width-$3$ triples on each quadrilateral face and a 1D Möbius fixed point on $[-1, 0]$, every arbitrary positive-weighted Laplacian $L_w(C_m \square K_2)$ ($m \ge 3$) admits a real width-$3$ factorization of length $2m$. For all even $m = 2r \ge 4$ and all positive weights,
   $$\operatorname{frank}_3^{\mathbb{R}}(L_w) = \operatorname{frank}_3^{\mathbb{C}}(L_w) = \operatorname{frank}_3^{\mathbb{R}}(W_w W_w^\top) = \operatorname{frank}_3^{\mathbb{C}}(W_w W_w^\top) = 4r.$$
   At $r = 2$ with unit weights ($C_4 \square K_2 \cong Q_3$), an explicit closed-form real factorization arising from an $8$-term positive-weighted rank-one sum in $\mathbb{Q}(\sqrt{3})$ (with real normalization factors $\sqrt{2/(3\pm\sqrt{3})} \notin \mathbb{Q}(\sqrt{3})$) gives $\operatorname{frank}_3^{\mathbb{R}}(W W^\top) = \operatorname{frank}_3^{\mathbb{C}}(W W^\top) = 8 < 10$, **refuting Shaked-Monderer's conjecture** that $10$ is the minimum factor-width-$3$ rank in the factor-width-$2$ regime.
3. **Shifted Ladders and Strictly Positive Definite Family (Theorem 1.4):** For every $r \ge 2$ and every $\delta \ge 0$, $\operatorname{frank}_3^{\mathbb{F}}(L(C_{2r}\square K_2) + \delta I_{4r}) = \operatorname{frank}_3^{\mathbb{F}}(W_{2r} W_{2r}^\top + \delta I_{4r}) = 4r$ over $\mathbb{R}$ and $\mathbb{C}$, and both matrices are strictly positive definite over $\mathbb{R}$ and $\mathbb{C}$ whenever $\delta > 0$.
4. **Sharpness (Proposition 1.5):** Explicit integer witnesses with $G(A_q) = K_{2,q}$ for every odd $q \ge 3$ achieve $\operatorname{frank}_3^{\mathbb{R}}(A_q) = \operatorname{frank}_3^{\mathbb{C}}(A_q) = q < q + 1 = \lceil(2|E| + o)/4\rceil$.

## Repository Structure

```text
.
├── LICENSE                          # MIT License
├── README.md                        # This file
├── code/
│   └── verify_all.py                # Zero-floating-point Python finite verification suite (stdlib only)
├── lean/
│   ├── lean-toolchain               # leanprover/lean4:v4.36.0
│   ├── lakefile.toml                # Lake project configuration (Mathlib)
│   ├── lake-manifest.json           # Pinned Mathlib dependency manifest
│   ├── CubeFW3.lean                 # Library root import
│   └── CubeFW3/
│       ├── Defs.lean                # Core definitions, PSD, invariances, Lemma 2.1 (401 lines)
│       ├── BipartiteParity.lean     # Theorem 1.1 (+2p, p=0), Corollary 1.2, Prop. 1.5 (1,768 lines)
│       ├── CircularLadders.lean     # Theorems 1.3 & 1.4, literal 8x12 cube W, 4 PosDef theorems (1,806 lines)
│       └── CheckAxioms.lean         # #print axioms audit of 31 selected core declarations (33 lines)
└── manuscript/
    ├── paper.tex                    # Complete LaTeX manuscript (with TikZ figure)
    └── paper.pdf                    # Compiled PDF
```

## Reproducing the Verification

### 1. Zero-Floating-Point Exact Python Checks (finite test suites)

Requires Python 3.9+ (standard library only; no third-party packages; runtime checks enforced under `-O`; runs in under one second on our test machine):

```bash
python3 -O code/verify_all.py
```

### 2. Lean 4 + Mathlib Formal Verification (4,011 lines, 80 proved theorems/lemmas, 0 `sorry`)

Requires `elan` / `lake` (toolchain `leanprover/lean4:v4.36.0`, Mathlib pinned in `lean/lake-manifest.json`):

```bash
cd lean
lake exe cache get          # download prebuilt Mathlib oleans (recommended)
lake build CubeFW3
lake env lean CubeFW3/CheckAxioms.lean
```

The main rank bounds, equality theorems, positive-definiteness results, and $K_{2,q}$ sharpness families are formalized in Lean 4 (while the explicit closed-form $\mathbb{Q}(\sqrt{3})$ cube formulas of Theorem 1.3(c) and finite symbolic test suites are verified by `code/verify_all.py`). All 31 selected core declarations audited in `CheckAxioms.lean` (and all 80 proved declarations across the library) compile with zero `sorry`, zero warnings, and zero custom axioms, depending only on subsets of Lean's three standard axioms `[propext, Classical.choice, Quot.sound]`.

### 3. Compiling the Manuscript

```bash
cd manuscript
pdflatex paper.tex && pdflatex paper.tex
```
