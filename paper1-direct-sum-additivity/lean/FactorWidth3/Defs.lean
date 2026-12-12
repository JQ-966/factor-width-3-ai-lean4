import Mathlib.Analysis.RCLike.Basic
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.Data.ENat.Lattice
import Mathlib.Data.Sym.Sym2
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected

open scoped Matrix BigOperators ComplexOrder

namespace FactorWidth3

variable {𝕜 : Type*} [RCLike 𝕜]

/-- The support of a vector `v : ι → 𝕜`, i.e., the set of indices where `v i ≠ 0`. -/
noncomputable def vecSupport {ι : Type*} [Fintype ι] [DecidableEq ι] (v : ι → 𝕜) : Finset ι := by
  classical
  exact Finset.univ.filter (fun i => v i ≠ 0)

@[simp]
lemma mem_vecSupport {ι : Type*} [Fintype ι] [DecidableEq ι] {v : ι → 𝕜} {i : ι} :
    i ∈ vecSupport v ↔ v i ≠ 0 := by
  classical
  simp [vecSupport]

/-- The rank-one positive semidefinite outer product `v v*`. -/
def rankOne {ι : Type*} (v : ι → 𝕜) : Matrix ι ι 𝕜 :=
  Matrix.of fun i j => v i * star (v j)

@[simp]
lemma rankOne_apply {ι : Type*} (v : ι → 𝕜) (i j : ι) :
    rankOne v i j = v i * star (v j) := rfl

lemma rankOne_zero {ι : Type*} : rankOne (0 : ι → 𝕜) = 0 := by
  ext i j
  simp [rankOne]

lemma rankOne_conjTranspose {ι : Type*} (v : ι → 𝕜) :
    (rankOne v)ᴴ = rankOne v := by
  ext i j
  simp [rankOne, Matrix.conjTranspose_apply, mul_comm]

/-- Hermitian positive semidefiniteness over any `RCLike` field (`ℝ` or `ℂ`):
    `M` is Hermitian (`Mᴴ = M`) and `Re(x* M x) ≥ 0` for all `x`. -/
def IsPSD {ι : Type*} [Fintype ι] (M : Matrix ι ι 𝕜) : Prop :=
  M.IsHermitian ∧ ∀ x : ι → 𝕜, 0 ≤ RCLike.re (star x ⬝ᵥ M.mulVec x)

lemma isPSD_zero {ι : Type*} [Fintype ι] : IsPSD (0 : Matrix ι ι 𝕜) := by
  refine ⟨Matrix.isHermitian_zero, fun x => ?_⟩
  simp

lemma isPSD_add {ι : Type*} [Fintype ι] {A B : Matrix ι ι 𝕜}
    (hA : IsPSD A) (hB : IsPSD B) : IsPSD (A + B) := by
  refine ⟨hA.1.add hB.1, fun x => ?_⟩
  rw [Matrix.add_mulVec, dotProduct_add, map_add]
  exact add_nonneg (hA.2 x) (hB.2 x)

lemma isPSD_sum {ι α : Type*} [Fintype ι] (s : Finset α) (f : α → Matrix ι ι 𝕜)
    (hf : ∀ a ∈ s, IsPSD (f a)) : IsPSD (∑ a ∈ s, f a) := by
  classical
  refine Finset.induction_on s ?_ ?_ hf
  · intro _; simp [isPSD_zero]
  · intro a s ha ih hfs
    rw [Finset.sum_insert ha]
    exact isPSD_add (hfs a (Finset.mem_insert_self a s))
      (ih fun b hb => hfs b (Finset.mem_insert_of_mem hb))

lemma star_dotProduct_rankOne_mulVec {ι : Type*} [Fintype ι] (v x : ι → 𝕜) :
    star x ⬝ᵥ (rankOne v).mulVec x =
      star (∑ j : ι, star (v j) * x j) * (∑ j : ι, star (v j) * x j) := by
  simp only [dotProduct, Matrix.mulVec, rankOne_apply, Pi.star_apply,
    Finset.mul_sum, Finset.sum_mul, star_sum, star_mul, star_star]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

lemma re_star_mul_self_nonneg (c : 𝕜) : 0 ≤ RCLike.re (star c * c) := by
  rw [RCLike.star_def, RCLike.conj_mul]
  rw [show (‖c‖ : 𝕜) ^ 2 = ((‖c‖ ^ 2 : ℝ) : 𝕜) by push_cast; rfl, RCLike.ofReal_re]
  exact sq_nonneg ‖c‖

lemma isPSD_rankOne {ι : Type*} [Fintype ι] (v : ι → 𝕜) :
    IsPSD (rankOne v) := by
  refine ⟨rankOne_conjTranspose v, fun x => ?_⟩
  rw [star_dotProduct_rankOne_mulVec]
  exact re_star_mul_self_nonneg _

/-- Equivalence with Mathlib's `Matrix.PosSemidef` over `ℝ`. -/
lemma isPSD_iff_posSemidef_real {ι : Type*} [Fintype ι] (M : Matrix ι ι ℝ) :
    IsPSD M ↔ M.PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  rfl

/-- Equivalence with Mathlib's `Matrix.PosSemidef` over `ℂ`. -/
lemma isPSD_iff_posSemidef_complex {ι : Type*} [Fintype ι] (M : Matrix ι ι ℂ) :
    IsPSD M ↔ M.PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  constructor
  · rintro ⟨hH, hre⟩
    refine ⟨hH, fun x => ?_⟩
    rw [Complex.nonneg_iff]
    refine ⟨hre x, ?_⟩
    have hconj : star (star x ⬝ᵥ M.mulVec x) = star x ⬝ᵥ M.mulVec x := by
      simp only [dotProduct, Matrix.mulVec, Pi.star_apply, star_sum, star_mul, star_star,
        Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      have hji : star (M j i) = M i j := by
        have := congr_fun (congr_fun hH i) j
        simpa [Matrix.conjTranspose_apply] using this
      rw [hji]; ring
    have him := congr_arg Complex.im hconj
    simp only [RCLike.star_def, Complex.conj_im] at him
    linarith
  · rintro ⟨hH, hpos⟩
    refine ⟨hH, fun x => (Complex.nonneg_iff.mp (hpos x)).1⟩

/-- A `width-k factorization` of length `m` for `A : Matrix ι ι 𝕜`:
    `A = ∑ j : Fin m, (v j)(v j)*` where every column `v j` has at most `k` nonzero entries.
    Matches Johnston–Moein–Plosker (LAA 2025, Def. 2) and Shaked-Monderer (LAA 2027, §2.2). -/
def HasWidthKFactorization {ι : Type*} [Fintype ι] [DecidableEq ι]
    (k m : ℕ) (A : Matrix ι ι 𝕜) : Prop :=
  ∃ v : Fin m → (ι → 𝕜),
    (∀ j : Fin m, (vecSupport (v j)).card ≤ k) ∧
    A = ∑ j : Fin m, rankOne (v j)

/-- `A` has factor width at most `k` if it admits a width-`k` factorization. -/
def HasFactorWidthAtMost {ι : Type*} [Fintype ι] [DecidableEq ι]
    (k : ℕ) (A : Matrix ι ι 𝕜) : Prop :=
  ∃ m : ℕ, HasWidthKFactorization k m A

/-- The factor-width-`k` rank `frank_k(A)` taking values in `ℕ∞`
    (`0` for the zero matrix, `⊤` if `A` does not have factor width at most `k`). -/
noncomputable def frank {ι : Type*} [Fintype ι] [DecidableEq ι]
    (k : ℕ) (A : Matrix ι ι 𝕜) : ℕ∞ :=
  sInf { n : ℕ∞ | ∃ m : ℕ, n = m ∧ HasWidthKFactorization k m A }

/-- Natural-number factor-width-`k` rank for a matrix of factor width at most `k`,
    directly matching Shaked-Monderer's `frank_k(A) ∈ ℕ`. -/
noncomputable def frankNat {ι : Type*} [Fintype ι] [DecidableEq ι]
    (k : ℕ) (A : Matrix ι ι 𝕜) (h : HasFactorWidthAtMost k A) : ℕ := by
  classical
  exact Nat.find h

lemma hasWidthKFactorization_zero {ι : Type*} [Fintype ι] [DecidableEq ι] (k : ℕ) :
    HasWidthKFactorization k 0 (0 : Matrix ι ι 𝕜) :=
  ⟨Fin.elim0, fun j => Fin.elim0 j, by simp⟩

lemma frank_zero {ι : Type*} [Fintype ι] [DecidableEq ι] (k : ℕ) :
    frank k (0 : Matrix ι ι 𝕜) = 0 := by
  apply le_antisymm
  · exact sInf_le ⟨0, rfl, hasWidthKFactorization_zero k⟩
  · exact bot_le

lemma hasWidthKFactorization_isPSD {ι : Type*} [Fintype ι] [DecidableEq ι]
    {k m : ℕ} {A : Matrix ι ι 𝕜} (h : HasWidthKFactorization k m A) :
    IsPSD A := by
  rcases h with ⟨v, _, rfl⟩
  exact isPSD_sum Finset.univ (fun j => rankOne (v j)) fun j _ => isPSD_rankOne (v j)

lemma hasWidthKFactorization_mono {ι : Type*} [Fintype ι] [DecidableEq ι]
    {k₁ k₂ m : ℕ} {A : Matrix ι ι 𝕜} (hk : k₁ ≤ k₂)
    (h : HasWidthKFactorization k₁ m A) : HasWidthKFactorization k₂ m A := by
  rcases h with ⟨v, hv, hsum⟩
  exact ⟨v, fun j => (hv j).trans hk, hsum⟩

lemma hasWidthKFactorization_le_length {ι : Type*} [Fintype ι] [DecidableEq ι]
    {k m₁ m₂ : ℕ} {A : Matrix ι ι 𝕜} (hm : m₁ ≤ m₂)
    (h : HasWidthKFactorization k m₁ A) : HasWidthKFactorization k m₂ A := by
  rcases h with ⟨v, hv, rfl⟩
  let w : Fin m₂ → (ι → 𝕜) := fun j =>
    if hj : j.1 < m₁ then v ⟨j.1, hj⟩ else 0
  refine ⟨w, fun j => ?_, ?_⟩
  · dsimp [w]
    split_ifs with hj
    · exact hv ⟨j.1, hj⟩
    · simp [vecSupport]
  · have hsum : ∑ j : Fin m₂, rankOne (w j) =
        ∑ j : Fin m₁, rankOne (v j) := by
      have hsub := Fin.sum_univ_add (a := m₁) (b := m₂ - m₁)
        (f := fun j : Fin (m₁ + (m₂ - m₁)) =>
          rankOne (w (j.cast (Nat.add_sub_of_le hm))))
      have heq : ∑ j : Fin m₂, rankOne (w j) =
          ∑ j : Fin (m₁ + (m₂ - m₁)), rankOne (w (j.cast (Nat.add_sub_of_le hm))) := by
        refine (Equiv.sum_comp (finCongr (Nat.add_sub_of_le hm)) _).symm
      rw [heq, hsub]
      have h1 : ∑ i : Fin m₁, rankOne (w ((Fin.castAdd (m₂ - m₁) i).cast (Nat.add_sub_of_le hm))) =
          ∑ i : Fin m₁, rankOne (v i) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        simp [w, i.2]
      have h2 : ∑ i : Fin (m₂ - m₁), rankOne (w ((Fin.natAdd m₁ i).cast (Nat.add_sub_of_le hm))) = 0 := by
        refine Finset.sum_eq_zero fun i _ => ?_
        have hnot : ¬ (m₁ + i.1 < m₁) := by omega
        simp [w, hnot, rankOne_zero]
      rw [h1, h2, add_zero]
    exact hsum.symm

lemma hasWidthKFactorization_add {ι : Type*} [Fintype ι] [DecidableEq ι]
    {k m₁ m₂ : ℕ} {A B : Matrix ι ι 𝕜}
    (hA : HasWidthKFactorization k m₁ A) (hB : HasWidthKFactorization k m₂ B) :
    HasWidthKFactorization k (m₁ + m₂) (A + B) := by
  rcases hA with ⟨v₁, hv₁, rfl⟩
  rcases hB with ⟨v₂, hv₂, rfl⟩
  refine ⟨Fin.append v₁ v₂, fun j => ?_, ?_⟩
  · refine Fin.addCases (fun i => ?_) (fun i => ?_) j
    · simpa [Fin.append_left] using hv₁ i
    · simpa [Fin.append_right] using hv₂ i
  · rw [Fin.sum_univ_add]
    congr 1 <;> refine Finset.sum_congr rfl fun i _ => ?_
    · simp [Fin.append_left]
    · simp [Fin.append_right]

lemma hasWidthKFactorization_fromBlocks {ι₁ ι₂ : Type*}
    [Fintype ι₁] [Fintype ι₂] [DecidableEq ι₁] [DecidableEq ι₂]
    {k m₁ m₂ : ℕ} {B : Matrix ι₁ ι₁ 𝕜} {C : Matrix ι₂ ι₂ 𝕜}
    (hB : HasWidthKFactorization k m₁ B) (hC : HasWidthKFactorization k m₂ C) :
    HasWidthKFactorization k (m₁ + m₂) (Matrix.fromBlocks B 0 0 C) := by
  rcases hB with ⟨v₁, hv₁, rfl⟩
  rcases hC with ⟨v₂, hv₂, rfl⟩
  let u₁ : Fin m₁ → (ι₁ ⊕ ι₂ → 𝕜) := fun j => Sum.elim (v₁ j) 0
  let u₂ : Fin m₂ → (ι₁ ⊕ ι₂ → 𝕜) := fun j => Sum.elim 0 (v₂ j)
  have hu₁_supp : ∀ j, (vecSupport (u₁ j)).card ≤ k := by
    intro j
    have hsub : vecSupport (u₁ j) ⊆ (vecSupport (v₁ j)).map ⟨Sum.inl, Sum.inl_injective⟩ := by
      intro x hx
      rw [mem_vecSupport] at hx
      cases x with
      | inl a =>
        exact Finset.mem_map.mpr ⟨a, mem_vecSupport.mpr hx, rfl⟩
      | inr b =>
        simp [u₁] at hx
    exact (Finset.card_le_card hsub).trans (by simpa using hv₁ j)
  have hu₂_supp : ∀ j, (vecSupport (u₂ j)).card ≤ k := by
    intro j
    have hsub : vecSupport (u₂ j) ⊆ (vecSupport (v₂ j)).map ⟨Sum.inr, Sum.inr_injective⟩ := by
      intro x hx
      rw [mem_vecSupport] at hx
      cases x with
      | inl a =>
        simp [u₂] at hx
      | inr b =>
        exact Finset.mem_map.mpr ⟨b, mem_vecSupport.mpr hx, rfl⟩
    exact (Finset.card_le_card hsub).trans (by simpa using hv₂ j)
  refine ⟨Fin.append u₁ u₂, fun j => ?_, ?_⟩
  · refine Fin.addCases (fun i => ?_) (fun i => ?_) j
    · simpa [Fin.append_left] using hu₁_supp i
    · simpa [Fin.append_right] using hu₂_supp i
  · rw [Fin.sum_univ_add]
    ext x y
    cases x <;> cases y <;> simp [u₁, u₂, Fin.append_left, Fin.append_right,
      Matrix.fromBlocks, rankOne, Matrix.sum_apply]

lemma hasWidthKFactorization_fromBlocks_left {ι₁ ι₂ : Type*}
    [Fintype ι₁] [Fintype ι₂] [DecidableEq ι₁] [DecidableEq ι₂]
    {k m : ℕ} {B : Matrix ι₁ ι₁ 𝕜} {C : Matrix ι₂ ι₂ 𝕜}
    (h : HasWidthKFactorization k m (Matrix.fromBlocks B 0 0 C)) :
    HasWidthKFactorization k m B := by
  rcases h with ⟨v, hv, hsum⟩
  refine ⟨fun j i => v j (Sum.inl i), fun j => ?_, ?_⟩
  · have hsub : (vecSupport (fun i => v j (Sum.inl i))).map ⟨Sum.inl, Sum.inl_injective⟩ ⊆
        vecSupport (v j) := by
      intro x hx
      rcases Finset.mem_map.mp hx with ⟨a, ha, rfl⟩
      rw [mem_vecSupport] at ha ⊢
      exact ha
    have hcard := Finset.card_le_card hsub
    rw [Finset.card_map] at hcard
    exact hcard.trans (hv j)
  · ext i i'
    have := congr_arg (fun M : Matrix (ι₁ ⊕ ι₂) (ι₁ ⊕ ι₂) 𝕜 => M (Sum.inl i) (Sum.inl i')) hsum
    simpa [Matrix.fromBlocks, Matrix.sum_apply, rankOne] using this

lemma hasWidthKFactorization_fromBlocks_right {ι₁ ι₂ : Type*}
    [Fintype ι₁] [Fintype ι₂] [DecidableEq ι₁] [DecidableEq ι₂]
    {k m : ℕ} {B : Matrix ι₁ ι₁ 𝕜} {C : Matrix ι₂ ι₂ 𝕜}
    (h : HasWidthKFactorization k m (Matrix.fromBlocks B 0 0 C)) :
    HasWidthKFactorization k m C := by
  rcases h with ⟨v, hv, hsum⟩
  refine ⟨fun j i => v j (Sum.inr i), fun j => ?_, ?_⟩
  · have hsub : (vecSupport (fun i => v j (Sum.inr i))).map ⟨Sum.inr, Sum.inr_injective⟩ ⊆
        vecSupport (v j) := by
      intro x hx
      rcases Finset.mem_map.mp hx with ⟨a, ha, rfl⟩
      rw [mem_vecSupport] at ha ⊢
      exact ha
    have hcard := Finset.card_le_card hsub
    rw [Finset.card_map] at hcard
    exact hcard.trans (hv j)
  · ext i i'
    have := congr_arg (fun M : Matrix (ι₁ ⊕ ι₂) (ι₁ ⊕ ι₂) 𝕜 => M (Sum.inr i) (Sum.inr i')) hsum
    simpa [Matrix.fromBlocks, Matrix.sum_apply, rankOne] using this

lemma frank_eq_coe_frankNat {ι : Type*} [Fintype ι] [DecidableEq ι]
    {k : ℕ} {A : Matrix ι ι 𝕜} (h : HasFactorWidthAtMost k A) :
    frank k A = (frankNat k A h : ℕ∞) := by
  classical
  apply le_antisymm
  · exact sInf_le ⟨frankNat k A h, rfl, Nat.find_spec h⟩
  · refine le_sInf fun n hn => ?_
    rcases hn with ⟨m, rfl, hm⟩
    exact_mod_cast Nat.find_min' h hm

lemma frank_eq_top_of_not_hasFactorWidthAtMost {ι : Type*} [Fintype ι] [DecidableEq ι]
    {k : ℕ} {A : Matrix ι ι 𝕜} (h : ¬ HasFactorWidthAtMost k A) :
    frank k A = ⊤ := by
  have hempty : { n : ℕ∞ | ∃ m : ℕ, n = m ∧ HasWidthKFactorization k m A } = ∅ := by
    ext n
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_exists, not_and]
    intro m _ hm
    exact h ⟨m, hm⟩
  simp [frank, hempty]

lemma frank_fromBlocks_le {ι₁ ι₂ : Type*}
    [Fintype ι₁] [Fintype ι₂] [DecidableEq ι₁] [DecidableEq ι₂]
    (k : ℕ) (B : Matrix ι₁ ι₁ 𝕜) (C : Matrix ι₂ ι₂ 𝕜) :
    frank k (Matrix.fromBlocks B 0 0 C) ≤ frank k B + frank k C := by
  classical
  by_cases hB : HasFactorWidthAtMost k B
  · by_cases hC : HasFactorWidthAtMost k C
    · rw [frank_eq_coe_frankNat hB, frank_eq_coe_frankNat hC]
      have hBC := hasWidthKFactorization_fromBlocks (Nat.find_spec hB) (Nat.find_spec hC)
      exact sInf_le ⟨frankNat k B hB + frankNat k C hC, by push_cast; rfl, hBC⟩
    · rw [frank_eq_top_of_not_hasFactorWidthAtMost hC, add_top]
      exact le_top
  · rw [frank_eq_top_of_not_hasFactorWidthAtMost hB, top_add]
    exact le_top

lemma rank_le_of_hasWidthKFactorization {ι : Type*} [Fintype ι] [DecidableEq ι]
    {k m : ℕ} {A : Matrix ι ι 𝕜} (h : HasWidthKFactorization k m A) :
    A.rank ≤ m := by
  rcases h with ⟨v, _, rfl⟩
  let V : Matrix ι (Fin m) 𝕜 := Matrix.of fun i j => v j i
  have hfact : ∑ j : Fin m, rankOne (v j) = V * Vᴴ := by
    ext i i'
    simp [V, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.sum_apply, rankOne]
  rw [hfact]
  have h1 : (V * Vᴴ).rank ≤ V.rank := Matrix.rank_mul_le_left V Vᴴ
  have h2 : V.rank ≤ Fintype.card (Fin m) := Matrix.rank_le_card_width V
  simpa using h1.trans h2

/-- Equivalence with the matrix factorization definition `A = V Vᴴ` where every column of `V`
    has at most `k` nonzero entries (Shaked-Monderer, LAA 2027, §2.2). -/
lemma hasWidthKFactorization_iff_mul_conjTranspose {ι : Type*} [Fintype ι] [DecidableEq ι]
    (k m : ℕ) (A : Matrix ι ι 𝕜) :
    HasWidthKFactorization k m A ↔
      ∃ V : Matrix ι (Fin m) 𝕜,
        (∀ j : Fin m, (vecSupport (fun i => V i j)).card ≤ k) ∧ A = V * Vᴴ := by
  constructor
  · rintro ⟨v, hv, rfl⟩
    refine ⟨Matrix.of fun i j => v j i, hv, ?_⟩
    ext i i'
    simp [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.sum_apply, rankOne]
  · rintro ⟨V, hV, rfl⟩
    refine ⟨fun j i => V i j, hV, ?_⟩
    ext i i'
    simp [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.sum_apply, rankOne]

/-- Invariance of `HasWidthKFactorization` under reindexing by any equivalence `e : ι' ≃ ι`
    (for instance, `finSumFinEquiv.symm : Fin (n₁ + n₂) ≃ Fin n₁ ⊕ Fin n₂`). -/
lemma hasWidthKFactorization_submatrix_equiv {ι ι' : Type*}
    [Fintype ι] [Fintype ι'] [DecidableEq ι] [DecidableEq ι']
    (e : ι' ≃ ι) (k m : ℕ) (A : Matrix ι ι 𝕜) :
    HasWidthKFactorization k m (A.submatrix e e) ↔ HasWidthKFactorization k m A := by
  have hcard_comp : ∀ (f : ι → 𝕜), (vecSupport (f ∘ e)).card = (vecSupport f).card := by
    intro f
    have hmap : (vecSupport (f ∘ e)).map e.toEmbedding = vecSupport f := by
      ext i
      simp only [Finset.mem_map, Equiv.toEmbedding_apply, mem_vecSupport, Function.comp_apply]
      constructor
      · rintro ⟨i', hi', rfl⟩; exact hi'
      · intro hi; exact ⟨e.symm i, by simpa using hi, e.apply_symm_apply i⟩
    rw [← hmap, Finset.card_map]
  constructor
  · rintro ⟨v, hv, hsum⟩
    refine ⟨fun j => v j ∘ e.symm, fun j => ?_, ?_⟩
    · have h1 := hcard_comp (v j ∘ e.symm)
      have heq : (v j ∘ e.symm) ∘ e = v j := by ext i'; simp
      rw [heq] at h1
      simpa [← h1] using hv j
    · ext i₁ i₂
      have h := congr_fun (congr_fun hsum (e.symm i₁)) (e.symm i₂)
      simpa [Matrix.submatrix_apply, Matrix.sum_apply, rankOne] using h
  · rintro ⟨v, hv, hsum⟩
    refine ⟨fun j => v j ∘ e, fun j => by rw [hcard_comp]; exact hv j, ?_⟩
    ext i₁ i₂
    have h := congr_fun (congr_fun hsum (e i₁)) (e i₂)
    simpa [Matrix.submatrix_apply, Matrix.sum_apply, rankOne] using h

/-- Invariance of `frank k A` under reindexing `e : ι' ≃ ι`. -/
lemma frank_submatrix_equiv {ι ι' : Type*}
    [Fintype ι] [Fintype ι'] [DecidableEq ι] [DecidableEq ι']
    (e : ι' ≃ ι) (k : ℕ) (A : Matrix ι ι 𝕜) :
    frank k (A.submatrix e e) = frank k A := by
  simp only [frank, hasWidthKFactorization_submatrix_equiv]

end FactorWidth3
