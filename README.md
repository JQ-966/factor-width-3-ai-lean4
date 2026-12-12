# Factor-Width-3 Rank: Spare-Quota AI Math & Lean 4 Stress Test

> [!IMPORTANT]
> **Honest Disclaimer — I Do Not Understand This Area**
>
> I am **not** a matrix-theory researcher, I do **not** specialize in factor-width rank, and I cannot manually vouch for the human-language proofs in these manuscripts. This repository is simply an open experiment **burning spare AI quota** to stress-test automated mathematical reasoning, adversarial AI auditing, and machine-checked formal verification (**Lean 4 + Mathlib**).
>
> **Do not trust me, and do not trust the AI-written LaTeX prose — trust only the Lean 4 kernel and exact scripts.** All core theorems compile with **0 `sorry`** and **0 custom axioms** (depending only on subsets of Lean's standard axioms `[propext, Classical.choice, Quot.sound]`), supplemented by standalone zero-floating-point Python verification scripts. Anyone can clone this repository and re-verify everything independently. Issues or PRs pointing out any gap or mismatch between the prose and the Lean statements are very welcome.

> [!NOTE]
> **坦诚声明 — 本人完全不懂这个方向，只是消耗多余额度测试 AI 数学能力**
>
> 本人完全不懂矩阵论或 factor-width 领域，也没有能力用人力替这些自然语言证明做担保。建这个仓库纯粹是因为手里有多余的 AI 额度，想拿近期期刊里刚发表的公开小猜想，实测一下「AI 自动推导 + 敌对式复审 + Lean 4 机器证明」到底能做到什么程度。
>
> **请不要相信我，也不要轻信 AI 写的论文正文，只信 Lean 4 编译器内核。** 两篇成果的核心定理合计 **7,999 行** Lean 4 + Mathlib 代码，全部 **0 `sorry`**、**0 自定义公理**，并附带零浮点纯分数 Python 脚本。欢迎拉代码本地验真，更欢迎提 Issue 挑刺（特别是挑出论文自然语言和 Lean 命题之间的任何细微偏差）。

---

## What the AI Produced (and What Lean 4 Checked)

Both companion preprints target open problems posed in Naomi Shaked-Monderer, *On factor-width ranks*, *Linear Algebra and its Applications* **752** (2027), 308–331 (online September 11, 2026, [DOI: 10.1016/j.laa.2026.09.011](https://doi.org/10.1016/j.laa.2026.09.011)):

| Directory | Target Problem in Shaked-Monderer (2027) | Main Results | Zenodo Preprint | Lean 4 Verification | Python Exact Check |
| --- | --- | --- | --- | --- | --- |
| [`paper1-direct-sum-additivity/`](./paper1-direct-sum-additivity/) | **Question 2** (direct-sum additivity of $\operatorname{frank}_k$) | Proves $\operatorname{frank}_3^{\mathbb{F}}(B \oplus C) = \operatorname{frank}_3^{\mathbb{F}}(B) + \operatorname{frank}_3^{\mathbb{F}}(C)$ over $\mathbb{R}, \mathbb{C}$, and constructs strictly minimal counterexamples for $k = 4$ (order $7 = 6+1$, length $4 < 5$) and all $k \ge 5$ (order $k+2$, length $3 < 4$). | Concept DOI [`10.5281/zenodo.25126761`](https://doi.org/10.5281/zenodo.25126761) (v2: [`25129343`](https://zenodo.org/records/25129343)) | **3,988 lines** across 7 `.lean` files, **0 `sorry`**, 30 audited core declarations (`[propext, Classical.choice, Quot.sound]`). | Zero-float $\mathbb{Q}$ & $\mathbb{Q}[i]$ tests (1,203 constructive separations + 11,251 graphs + minimal witnesses $k=4..30$). |
| [`paper2-cube-and-circular-ladders/`](./paper2-cube-and-circular-ladders/) | **Section 6, Example 2** (both $Q_3$ cube conjectures) | Proves $\mathbb{F}_2$-parity lower bound $2|E|+o \le 4\operatorname{frank}_3^{\mathbb{F}}(A)$ for $K_{2,3}$-free bipartite graphs ($\ge 8$ for $Q_3$, $\ge (d+1)2^{d-2}$ for odd $Q_d$, sharp via $K_{2,q}$); refutes $\operatorname{frank}_3(W W^\top)=10$ by proving $\operatorname{frank}_3^{\mathbb{R}}(W W^\top) = \operatorname{frank}_3^{\mathbb{C}}(W W^\top) = 8$; proves exact $= 4r$ for arbitrary positive-weighted circular ladders $C_{2r}\square K_2$ and shifted PD ladders $L + \delta I$, $W_{2r}W_{2r}^\top + \delta I$. | Concept DOI [`10.5281/zenodo.25133088`](https://doi.org/10.5281/zenodo.25133088) (v1: [`25133089`](https://zenodo.org/records/25133089)) | **4,011 lines** across 5 `.lean` files, **80** proved theorems/lemmas, **0 `sorry`**, 31 audited core declarations (standard axioms only). | Zero-float $\mathbb{Q}(\sqrt{3})$, $\mathbb{Q}(\sqrt{D})$, pure-`Fraction` Möbius & integer checks (50 weighted + 16 PD-shifted + 60 arbitrary-weight ladders + 5 $K_{2,q}$ witnesses). |

> **Scope honesty**: Each sub-README documents precisely which auxiliary observations or explicit finite certificates are checked analytically or by Python rather than formalized in Lean (for example, in Paper 2, Lean proves $\operatorname{frank}_3^{\mathbb{F}}(W W^\top) = 8$ directly for the literal $8 \times 12$ cube incidence matrix $W$ via the arbitrary-weight ladder theorem, while the explicit displayed $\mathbb{Q}(\sqrt{3})$ formulas in Theorem 1.3(c) are checked by `code/verify_all.py`).

---

## Repository Structure

```text
.
├── LICENSE                                  # MIT License
├── README.md                                # This file
├── paper1-direct-sum-additivity/
│   ├── README.md                            # Full theorem-to-Lean map & scope notes for Paper 1
│   ├── code/verify_all.py                   # Zero-float Python verifier (stdlib only)
│   ├── lean/                                # Lean 4 v4.36.0 + Mathlib project (3,988 lines)
│   └── manuscript/                          # paper.tex + compiled paper.pdf
└── paper2-cube-and-circular-ladders/
    ├── README.md                            # Full theorem-to-Lean map & scope notes for Paper 2
    ├── code/verify_all.py                   # Zero-float Python verifier (stdlib only)
    ├── lean/                                # Lean 4 v4.36.0 + Mathlib project (4,011 lines)
    └── manuscript/                          # paper.tex + compiled paper.pdf
```

---

## Quick Verification (Trust the Compiler, Not Me)

### 1. Zero-Floating-Point Python Checks (~2 seconds total, Python 3.9+ stdlib only)

```bash
python3 -O paper1-direct-sum-additivity/code/verify_all.py
python3 -O paper2-cube-and-circular-ladders/code/verify_all.py
```

### 2. Lean 4 + Mathlib Formal Proofs (Lean `v4.36.0`)

```bash
# Paper 1 (3,988 lines, 0 sorry)
cd paper1-direct-sum-additivity/lean
lake exe cache get
lake build FactorWidth3 FactorWidth3.CheckAxioms
lake env lean FactorWidth3/CheckAxioms.lean

# Paper 2 (4,011 lines, 80 proved declarations, 0 sorry)
cd ../../paper2-cube-and-circular-ladders/lean
lake exe cache get
lake build CubeFW3 CubeFW3.CheckAxioms
lake env lean CubeFW3/CheckAxioms.lean
```

Every declaration printed by `CheckAxioms.lean` in both projects depends strictly on Lean's standard axioms `[propext, Classical.choice, Quot.sound]`.

---

## License

Code, Lean 4 formalizations, and verification scripts are released under the [MIT License](./LICENSE).
