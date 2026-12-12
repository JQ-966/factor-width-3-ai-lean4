# Direct-Sum Additivity of Factor-Width-3 Rank and Minimal Counterexamples for Higher Widths

> [!NOTE]
> **Disclaimer**: I do not understand this subfield and cannot manually vouch for the human-language prose — this is a spare-quota AI math + Lean 4 verification test. Please rely on the Lean 4 compiler (`0 sorry`, standard axioms only) and `code/verify_all.py` rather than my word.

Machine-checked Lean 4 formalization, exact zero-floating-point Python verification suite, and manuscript for:

> **Ziyang Wang**, *Direct-Sum Additivity of Factor-Width-3 Rank and Minimal Counterexamples for Higher Widths*, December 2026.  
> **Zenodo Concept DOI (always latest version)**: [`10.5281/zenodo.25126761`](https://doi.org/10.5281/zenodo.25126761)

This work completely resolves **Question 2** of Naomi Shaked-Monderer, *On factor-width ranks*, *Linear Algebra and its Applications* 752 (2027), 308–331 ([DOI: 10.1016/j.laa.2026.09.011](https://doi.org/10.1016/j.laa.2026.09.011)) over both $\mathbb{R}$ and $\mathbb{C}$:

| Factor Width $k$ | $\mathrm{frank}_k^{\mathbb{F}}(B \oplus C) = \mathrm{frank}_k^{\mathbb{F}}(B) + \mathrm{frank}_k^{\mathbb{F}}(C)$ | Result |
| :---: | :---: | --- |
| $k = 1$ | Always holds | Elementary (nonzero diagonal count) |
| $k = 2$ | Always holds | Shaked-Monderer (2027, Lemma 2) |
| **$k = 3$** | **Always holds ($\mathbb{R}$ and $\mathbb{C}$)** | **Theorem 1.1 & Cor. 1.2** — unified constructive proof ($O(m)$ arithmetic ops) |
| **$k = 4$** | **Fails in general ($\mathbb{R}$ and $\mathbb{C}$)** | **Theorem 1.3 & Prop. 1.4** — strictly minimal order $7 = 6 + 1$, length $4$ ($4 < 5$) |
| **$k \ge 5$** | **Fails in general ($\mathbb{R}$ and $\mathbb{C}$)** | **Theorem 1.5** — strictly minimal order $k + 2 = (k + 1) + 1$, length $3$ ($3 < 4$) |

---

## Repository Contents

```text
.
├── manuscript/
│   ├── paper.tex                 # Complete LaTeX manuscript
│   └── paper.pdf                 # Compiled PDF
├── lean/                         # Lean 4 (v4.36.0) + Mathlib formalization (~4,000 lines, 0 sorry)
│   ├── lean-toolchain            # leanprover/lean4:v4.36.0
│   ├── lakefile.toml
│   ├── FactorWidth3.lean
│   └── FactorWidth3/
│       ├── Defs.lean             # Exact definitions + Matrix.PosSemidef & V*Vᴴ bridges
│       ├── SparseElim.lean       # Lemma 3.1 (sparse auxiliary-supergraph elimination)
│       ├── MainTheorem.lean      # Theorem 1.1 (ENat & Nat) & Cor. 1.2 finite direct sums (ENat)
│       ├── CounterexampleK4.lean # Theorem 1.3 (order-7 width-4 witness, rank 3, exact width 3)
│       ├── CounterexampleK5.lean # Theorem 1.5 core (order-(k+2), 3-col k>=5 + universal bounds)
│       └── CheckAxioms.lean      # #print axioms audit for 30 main exported declarations
├── code/
│   └── verify_all.py             # Standalone exact Q and Q[i] Python 3 verifier (zero float)
├── LICENSE                       # MIT License
└── README.md
```

---

## 1. Reproducing the Lean 4 Machine-Checked Proof

**Toolchain**: Lean `v4.36.0` + Mathlib `v4.36.0` (pinned in `lean/lean-toolchain` and `lean/lakefile.toml`).

```bash
cd lean
lake exe cache get   # optional: download prebuilt Mathlib .olean files
lake build FactorWidth3 FactorWidth3.CheckAxioms
```

Expected output:
- Clean build with **zero `sorry`**, **zero custom axioms**, and **zero errors**.
- `FactorWidth3/CheckAxioms.lean` prints that all **30** main exported declarations depend strictly on Lean's three standard axioms:
  `[propext, Classical.choice, Quot.sound]`.
- Note: Auxiliary rank/width observations ($\mathrm{rank}([39]) = 1$, $\mathrm{rank}(A_k) = 2$, $\mathrm{rank}(B_k) = 1$, factor width $\le k - 1$ for $A_k \oplus B_k$), the matrix-graph connected-component specialization of Corollary 1.2, Proposition 1.4's $k = 4$-specific $n_1 + n_2 \le 6$ and $m \le 3$ minimality exclusion, and Section 3.3's asymptotic complexity analysis are proved analytically in the manuscript rather than formalized in Lean 4.

### Map from Manuscript Theorems to Lean 4 Declarations

| Manuscript Result | Lean 4 Declaration | File |
| --- | --- | --- |
| Equivalence with $A = V V^*$ (§2.2, finite domain) | `FactorWidth3.hasWidthKFactorization_iff_mul_conjTranspose`, `frank_eq_coe_frankNat` | `Defs.lean` |
| Equivalence with Mathlib `Matrix.PosSemidef` | `FactorWidth3.isPSD_iff_posSemidef_real`, `_complex` | `Defs.lean` |
| Reindexing invariance ($\mathrm{Fin}(n_1+n_2) \simeq \mathrm{Fin}\,n_1 \oplus \mathrm{Fin}\,n_2$) | `FactorWidth3.frank_submatrix_equiv` | `Defs.lean` |
| **Lemma 3.1** (Sparse elimination) | `FactorWidth3.sparse_elimination_lemma` | `SparseElim.lean` |
| **Theorem 1.1** (Separation) | `FactorWidth3.exists_separated_width3_factorization` | `MainTheorem.lean` |
| **Theorem 1.1** ($\mathrm{frank}_3$ over $\mathbb{R}, \mathbb{C}$) | `FactorWidth3.frank3_directSum`, `frankNat3_directSum`, `frank3_directSum_real`, `frank3_directSum_complex` | `MainTheorem.lean` |
| **Corollary 1.2** (Arbitrary finite direct sums) | `FactorWidth3.frank3_blockDiagonal'` | `MainTheorem.lean` |
| **Theorem 1.3** (Minimal $6\times 6 \oplus 1\times 1$, $k = 4$) | `FactorWidth3.frank4_directSum_counterexample_exact_real`, `_complex`, `A_k4_rank`, `directSum_k4_exact_factorWidth3` | `CounterexampleK4.lean` |
| PSD certification of $A$ and $B=[39]$ | `FactorWidth3.A_k4_posSemidef_real/complex`, `B_k4_posSemidef_real/complex` | `CounterexampleK4.lean` |
| **Theorem 1.5** (Minimal order-$(k+2)$, $3$-col, all $k \ge 5$) | `FactorWidth3.frank_ge5_directSum_counterexample_exact_real`, `_complex`, `A_k5_posSemidef_real/complex`, `B_k5_posSemidef_real/complex` | `CounterexampleK5.lean` |
| **Theorem 1.5** (Universal minimality bounds, all $k \ge 1$) | `FactorWidth3.frank_directSum_of_total_order_le` ($n_1 + n_2 \le k + 1$), `frank_directSum_of_length_le_two` ($m \le 2$) | `CounterexampleK5.lean` |

---

## 2. Reproducing the Exact Zero-Floating-Point Python Verification

Requires **Python 3.9+ standard library only** (no third-party packages; uses strictly exact `fractions.Fraction`, Gaussian rationals $\mathbb{Q}[i]$, and integer nanosecond timing `time.perf_counter_ns` with zero floating-point operations anywhere, plus explicit runtime checks enforced even under `python3 -O`). Note: this script validates the mathematical constructions using simple dense/list data structures rather than implementing the queue-based $O(m)$ structures of Section 3.3.

```bash
python3 code/verify_all.py
```

Completing in a few seconds on a standard laptop, this verifies:
1. **1,203** exact constructive width-3 separation tests (`600` real $\mathbb{Q}$, `600` complex Hermitian $\mathbb{Q}[i]$, `3` adversarial boundary cases; hitting `463` terminal zero pivots) — exact Gram reconstruction, width $\le 3$, positive weights, length $\le m$;
2. **3** direct Lemma 3.1 adversarial supergraph tests over $\mathbb{Q}$ and $\mathbb{Q}[i]$ (including a parallel-edge supergraph) explicitly triggering **5** nonterminal zero pivots (**1** initial and **4** Schur-induced, while $|V| \ge 2$);
3. **11,251** labelled connected simple graphs ($1 \le v \le 6$, $e \le v + 1$) exhaustively checked under the multiplicity-sensitive multigraph update of Lemma 3.1;
4. Exact symbolic certificates for Theorem 1.3 (`7` cut lines, `21/21` pairs strictly non-orthogonal) and Theorem 1.5 for every $k = 5, \dots, 30$ (cross-cancellation $X_k y = 0$, column supports $(5, k, k)$, exact rank $2$, every entry of $A_k$ in $\{-1, 1, 2\}$).

---

## License

Code, Lean 4 formalization, and scripts are released under the [MIT License](LICENSE).
