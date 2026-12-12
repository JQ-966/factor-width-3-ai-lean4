import Mathlib.Analysis.RCLike.Basic
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Data.ENat.Lattice
import Mathlib.Data.Fintype.Card
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

open scoped Matrix BigOperators ComplexOrder

namespace CubeFW3

variable {𝕜 : Type*} [RCLike 𝕜]

/-! ### Core Definitions (Matching Shaked-Monderer, LAA 752 (2027), §2.2) -/

/-- Support of a vector `v : ι → 𝕜` as a finite set of indices where `v i ≠ 0`. -/
noncomputable def vecSupport {ι : Type*} [Fintype ι] (v : ι → 𝕜) : Finset ι :=
  letI := Classical.decEq 𝕜
  Finset.univ.filter fun i => v i ≠ 0

lemma mem_vecSupport {ι : Type*} [Fintype ι] {v : ι → 𝕜} {i : ι} :
    i ∈ vecSupport v ↔ v i ≠ 0 := by
  classical
  simp [vecSupport]

lemma vecSupport_eq_empty_iff {ι : Type*} [Fintype ι] {v : ι → 𝕜} :
    vecSupport v = ∅ ↔ v = 0 := by
  classical
  constructor
  · intro h
    ext i
    by_contra hi
    have : i ∈ vecSupport v := mem_vecSupport.mpr hi
    rw [h] at this
    exact Finset.notMem_empty i this
  · rintro rfl
    ext i
    simp [mem_vecSupport]

/-- The Hermitian rank-one outer product `v v*`. -/
def rankOne {ι : Type*} (v : ι → 𝕜) : Matrix ι ι 𝕜 :=
  Matrix.of fun i j => v i * star (v j)

@[simp]
lemma rankOne_apply {ι : Type*} (v : ι → 𝕜) (i j : ι) :
    rankOne v i j = v i * star (v j) := rfl

@[simp]
lemma rankOne_zero {ι : Type*} : rankOne (0 : ι → 𝕜) = 0 := by
  ext i j; simp [rankOne]

/-- `A` admits a width-`k` factorization of length `m`: `A = ∑_{j : Fin m} v_j v_j*`
    with `|supp(v_j)| ≤ k` for every `j`. -/
def HasWidthKFactorization {ι : Type*} [Fintype ι] (k m : ℕ) (A : Matrix ι ι 𝕜) : Prop :=
  ∃ v : Fin m → (ι → 𝕜),
    (∀ j, (vecSupport (v j)).card ≤ k) ∧
    A = ∑ j : Fin m, rankOne (v j)

/-- `A` has factor width at most `k`. -/
def HasFactorWidthAtMost {ι : Type*} [Fintype ι] (k : ℕ) (A : Matrix ι ι 𝕜) : Prop :=
  ∃ m : ℕ, HasWidthKFactorization k m A

/-- Factor-width-`k` rank `frank_k(A)` in `ℕ∞` (returning `⊤` if no width-`k` factorization exists). -/
noncomputable def frank {ι : Type*} [Fintype ι] (k : ℕ) (A : Matrix ι ι 𝕜) : ℕ∞ :=
  sInf { n : ℕ∞ | ∃ m : ℕ, n = (m : ℕ∞) ∧ HasWidthKFactorization k m A }

/-- Natural-number factor-width-`k` rank `frankNat_k(A) := (frank k A).toNat`.
    Note that `ENat.toNat ⊤ = 0` in Mathlib; `frankNat` is therefore intended to be used
    only when `HasFactorWidthAtMost k A` holds (see `frank_eq_coe_frankNat`). -/
noncomputable def frankNat {ι : Type*} [Fintype ι] (k : ℕ) (A : Matrix ι ι 𝕜) : ℕ :=
  (frank k A).toNat

/-- Equivalence with the matrix-product formulation `A = V * Vᴴ` of Shaked-Monderer §2.2. -/
theorem hasWidthKFactorization_iff_mul_conjTranspose {ι : Type*} [Fintype ι]
    (k m : ℕ) (A : Matrix ι ι 𝕜) :
    HasWidthKFactorization k m A ↔
      ∃ V : Matrix ι (Fin m) 𝕜,
        (∀ j : Fin m, (vecSupport (fun i => V i j)).card ≤ k) ∧
        A = V * Vᴴ := by
  constructor
  · rintro ⟨v, hsupp, hsum⟩
    refine ⟨Matrix.of fun i j => v j i, hsupp, ?_⟩
    rw [hsum]
    ext i r
    simp [Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, rankOne]
  · rintro ⟨V, hsupp, hmul⟩
    refine ⟨fun j i => V i j, hsupp, ?_⟩
    rw [hmul]
    ext i r
    simp [Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, rankOne]

lemma frank_le_of_hasWidthKFactorization {ι : Type*} [Fintype ι]
    {k m : ℕ} {A : Matrix ι ι 𝕜} (h : HasWidthKFactorization k m A) :
    frank k A ≤ (m : ℕ∞) :=
  sInf_le ⟨m, rfl, h⟩

lemma le_frank_of_forall {ι : Type*} [Fintype ι]
    {k : ℕ} {A : Matrix ι ι 𝕜} {b : ℕ}
    (hb : ∀ m : ℕ, HasWidthKFactorization k m A → b ≤ m) :
    (b : ℕ∞) ≤ frank k A := by
  refine le_sInf ?_
  rintro n ⟨m, rfl, hm⟩
  exact_mod_cast hb m hm

lemma frank_eq_coe_frankNat {ι : Type*} [Fintype ι]
    {k : ℕ} {A : Matrix ι ι 𝕜} (hfw : HasFactorWidthAtMost k A) :
    frank k A = (frankNat k A : ℕ∞) := by
  rcases hfw with ⟨m, hm⟩
  have hle : frank k A ≤ (m : ℕ∞) := frank_le_of_hasWidthKFactorization hm
  have hne : frank k A ≠ ⊤ := ne_top_of_le_ne_top (ENat.natCast_ne_top m) hle
  exact (ENat.natCast_toNat hne).symm

/-- Every matrix admitting a width-`k` factorization over `ℝ` is Mathlib `Matrix.PosSemidef`. -/
theorem posSemidef_of_hasWidthKFactorization_real {ι : Type*} [Fintype ι]
    {k m : ℕ} {A : Matrix ι ι ℝ} (h : HasWidthKFactorization k m A) :
    A.PosSemidef := by
  rw [hasWidthKFactorization_iff_mul_conjTranspose] at h
  rcases h with ⟨V, _, rfl⟩
  simpa using Matrix.posSemidef_conjTranspose_mul_self Vᴴ

/-- Every matrix admitting a width-`k` factorization over `ℂ` is Mathlib `Matrix.PosSemidef`. -/
theorem posSemidef_of_hasWidthKFactorization_complex {ι : Type*} [Fintype ι]
    {k m : ℕ} {A : Matrix ι ι ℂ} (h : HasWidthKFactorization k m A) :
    A.PosSemidef := by
  rw [hasWidthKFactorization_iff_mul_conjTranspose] at h
  rcases h with ⟨V, _, rfl⟩
  simpa using Matrix.posSemidef_conjTranspose_mul_self Vᴴ

/-- Reindexing invariance of `frank`. -/
lemma hasWidthKFactorization_submatrix_equiv {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    (e : ι₁ ≃ ι₂) {k m : ℕ} {A : Matrix ι₂ ι₂ 𝕜}
    (h : HasWidthKFactorization k m A) :
    HasWidthKFactorization k m (A.submatrix e e) := by
  rcases h with ⟨v, hsupp, hsum⟩
  refine ⟨fun j i => v j (e i), fun j => ?_, ?_⟩
  · have hmap : (vecSupport (fun i => v j (e i))).map e.toEmbedding = vecSupport (v j) := by
      ext y
      simp only [Finset.mem_map, Equiv.coe_toEmbedding, mem_vecSupport]
      constructor
      · rintro ⟨x, hx, rfl⟩; exact hx
      · intro hy; exact ⟨e.symm y, by simpa using hy, e.apply_symm_apply y⟩
    have hcard : (vecSupport (fun i => v j (e i))).card = (vecSupport (v j)).card := by
      rw [← hmap, Finset.card_map]
    rw [hcard]
    exact hsupp j
  · ext i r
    simp [hsum, Matrix.submatrix_apply, Matrix.sum_apply, rankOne]

theorem frank_submatrix_equiv {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    (e : ι₁ ≃ ι₂) (k : ℕ) (A : Matrix ι₂ ι₂ 𝕜) :
    frank k (A.submatrix e e) = frank k A := by
  apply le_antisymm
  · refine le_sInf ?_
    rintro n ⟨m, rfl, hm⟩
    exact sInf_le ⟨m, rfl, hasWidthKFactorization_submatrix_equiv e hm⟩
  · refine le_sInf ?_
    rintro n ⟨m, rfl, hm⟩
    have hback := hasWidthKFactorization_submatrix_equiv e.symm hm
    have heq : (A.submatrix e e).submatrix e.symm e.symm = A := by
      ext i j; simp
    rw [heq] at hback
    exact sInf_le ⟨m, rfl, hback⟩

/-- Diagonal scaling by scalars preserves `HasWidthKFactorization`. -/
lemma hasWidthKFactorization_diag_scale {ι : Type*} [Fintype ι]
    {k m : ℕ} {A : Matrix ι ι 𝕜} (d : ι → 𝕜)
    (h : HasWidthKFactorization k m A) :
    HasWidthKFactorization k m (Matrix.of fun i j => d i * A i j * star (d j)) := by
  rcases h with ⟨v, hsupp, hsum⟩
  refine ⟨fun c i => d i * v c i, fun c => ?_, ?_⟩
  · have hsub : vecSupport (fun i => d i * v c i) ⊆ vecSupport (v c) := by
      intro i hi
      rw [mem_vecSupport] at hi ⊢
      intro hv0
      exact hi (by simp [hv0])
    exact (Finset.card_le_card hsub).trans (hsupp c)
  · ext i j
    simp only [Matrix.of_apply, hsum, Matrix.sum_apply, rankOne_apply, star_mul]
    rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun c _ => ?_
    ring

theorem frank_diag_scale {ι : Type*} [Fintype ι]
    (k : ℕ) (A : Matrix ι ι 𝕜) (d : ι → 𝕜) (hd : ∀ i, d i ≠ 0) :
    frank k (Matrix.of fun i j => d i * A i j * star (d j)) = frank k A := by
  apply le_antisymm
  · refine le_sInf ?_
    rintro n ⟨m, rfl, hm⟩
    exact sInf_le ⟨m, rfl, hasWidthKFactorization_diag_scale d hm⟩
  · refine le_sInf ?_
    rintro n ⟨m, rfl, hm⟩
    have hinv := hasWidthKFactorization_diag_scale (fun i => (d i)⁻¹) hm
    have heq : (Matrix.of fun i j => (d i)⁻¹ * (Matrix.of fun i j => d i * A i j * star (d j)) i j * star (d j)⁻¹) = A := by
      ext i j
      simp only [Matrix.of_apply]
      have hds : star (d j) ≠ 0 := by intro h0; exact hd j (by simpa using congr_arg star h0)
      rw [star_inv₀]
      have h1 : (d i)⁻¹ * (d i * A i j * star (d j)) * (star (d j))⁻¹ =
          ((d i)⁻¹ * d i) * A i j * (star (d j) * (star (d j))⁻¹) := by ring
      rw [h1, inv_mul_cancel₀ (hd i), mul_inv_cancel₀ hds, one_mul, mul_one]
    rw [heq] at hinv
    exact sInf_le ⟨m, rfl, hinv⟩

/-- Lifting a real width-`k` factorization to any `[RCLike 𝕜]` via `RCLike.ofReal`. -/
lemma hasWidthKFactorization_ofReal {ι : Type*} [Fintype ι]
    {k m : ℕ} {A : Matrix ι ι ℝ} (h : HasWidthKFactorization k m A) :
    HasWidthKFactorization k m (A.map (RCLike.ofReal : ℝ → 𝕜)) := by
  rcases h with ⟨v, hsupp, hsum⟩
  refine ⟨fun c i => (v c i : 𝕜), fun c => ?_, ?_⟩
  · have hsub : vecSupport (fun i => (v c i : 𝕜)) ⊆ vecSupport (v c) := by
      intro i hi
      rw [mem_vecSupport] at hi ⊢
      intro hv0
      exact hi (by simp [hv0])
    exact (Finset.card_le_card hsub).trans (hsupp c)
  · ext i j
    simp only [Matrix.map_apply, hsum, Matrix.sum_apply, rankOne_apply, RCLike.star_def,
      RCLike.conj_ofReal, star_trivial, map_sum, map_mul]

/-! ### Shaked-Monderer Lemma 1 (Distinct Nonempty Supports via 2-Vector Unitary Rotation) -/

/-- Exact 2-vector rotation identity: given `u, v : ι → 𝕜` and `i₀` with `u i₀ ≠ 0` or `v i₀ ≠ 0`,
    there exist `w₁, w₂` with `rankOne w₁ + rankOne w₂ = rankOne u + rankOne v`,
    `supp(w₁) ⊆ supp(u) ∪ supp(v)`, `supp(w₂) ⊆ (supp(u) ∪ supp(v)) \ {i₀}`. -/
lemma two_vector_zero_coord {ι : Type*} [Fintype ι] [DecidableEq ι]
    (u v : ι → 𝕜) (i₀ : ι) (hpos : u i₀ ≠ 0 ∨ v i₀ ≠ 0) :
    ∃ w₁ w₂ : ι → 𝕜,
      rankOne w₁ + rankOne w₂ = rankOne u + rankOne v ∧
      vecSupport w₁ ⊆ vecSupport u ∪ vecSupport v ∧
      vecSupport w₂ ⊆ (vecSupport u ∪ vecSupport v).erase i₀ := by
  set rsq : ℝ := ‖u i₀‖ ^ 2 + ‖v i₀‖ ^ 2
  have hrsq_pos : 0 < rsq := by
    rcases hpos with hu | hv
    · exact add_pos_of_pos_of_nonneg (sq_pos_of_pos (norm_pos_iff.mpr hu)) (sq_nonneg _)
    · exact add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_pos (norm_pos_iff.mpr hv))
  set r : ℝ := Real.sqrt rsq
  have hr_pos : 0 < r := Real.sqrt_pos.mpr hrsq_pos
  have hr_ne : (r : 𝕜) ≠ 0 := by exact_mod_cast ne_of_gt hr_pos
  have hr_sq : (r : 𝕜) * (r : 𝕜) = (rsq : 𝕜) := by
    exact_mod_cast Real.mul_self_sqrt (le_of_lt hrsq_pos)
  have hu_norm : star (u i₀) * u i₀ = ((‖u i₀‖ ^ 2 : ℝ) : 𝕜) := by
    rw [RCLike.star_def, RCLike.conj_mul]; push_cast; rfl
  have hv_norm : star (v i₀) * v i₀ = ((‖v i₀‖ ^ 2 : ℝ) : 𝕜) := by
    rw [RCLike.star_def, RCLike.conj_mul]; push_cast; rfl
  have hrsq_eq : (rsq : 𝕜) = star (u i₀) * u i₀ + star (v i₀) * v i₀ := by
    simp only [rsq, RCLike.ofReal_add, hu_norm, hv_norm]
  let w₁ : ι → 𝕜 := fun i => (r : 𝕜)⁻¹ * (star (u i₀) * u i + star (v i₀) * v i)
  let w₂ : ι → 𝕜 := fun i => (r : 𝕜)⁻¹ * (v i₀ * u i - u i₀ * v i)
  have hstar_rinv : star ((r : 𝕜)⁻¹) = (r : 𝕜)⁻¹ := by
    rw [← RCLike.ofReal_inv, RCLike.star_def, RCLike.conj_ofReal]
  refine ⟨w₁, w₂, ?_, ?_, ?_⟩
  · ext p q
    simp only [Matrix.add_apply, rankOne_apply, w₁, w₂, star_mul, star_add, star_sub, star_star,
      hstar_rinv]
    have hrr : (r : 𝕜)⁻¹ * (r : 𝕜)⁻¹ * (rsq : 𝕜) = 1 := by
      rw [← hr_sq]
      field_simp [hr_ne]
    calc
      (r : 𝕜)⁻¹ * (star (u i₀) * u p + star (v i₀) * v p) *
          ((star (u q) * u i₀ + star (v q) * v i₀) * (r : 𝕜)⁻¹) +
        (r : 𝕜)⁻¹ * (v i₀ * u p - u i₀ * v p) *
          ((star (u q) * star (v i₀) - star (v q) * star (u i₀)) * (r : 𝕜)⁻¹)
          = (r : 𝕜)⁻¹ * (r : 𝕜)⁻¹ * (star (u i₀) * u i₀ + star (v i₀) * v i₀) *
              (u p * star (u q) + v p * star (v q)) := by ring
      _ = (r : 𝕜)⁻¹ * (r : 𝕜)⁻¹ * (rsq : 𝕜) * (u p * star (u q) + v p * star (v q)) := by
            rw [← hrsq_eq]
      _ = u p * star (u q) + v p * star (v q) := by rw [hrr, one_mul]
  · intro i hi
    rw [mem_vecSupport] at hi
    rw [Finset.mem_union, mem_vecSupport, mem_vecSupport]
    by_contra h
    push Not at h
    exact hi (by simp [w₁, h.1, h.2])
  · intro i hi
    rw [mem_vecSupport] at hi
    rw [Finset.mem_erase, Finset.mem_union, mem_vecSupport, mem_vecSupport]
    refine ⟨?_, ?_⟩
    · intro heq
      subst heq
      exact hi (by simp only [w₂]; ring)
    · by_contra h
      push Not at h
      exact hi (by simp [w₂, h.1, h.2])

/-- **Shaked-Monderer Lemma 1 (Distinct Nonempty Supports).**
    Every width-`k` factorization of length `m` can be transformed into a width-`k`
    factorization of length `m' ≤ m` whose column supports are nonempty and pairwise distinct. -/
theorem exists_distinct_support_factorization {ι : Type*} [Fintype ι] [DecidableEq ι]
    {k m : ℕ} {A : Matrix ι ι 𝕜} (h : HasWidthKFactorization k m A) :
    ∃ m' : ℕ, m' ≤ m ∧
      ∃ v : Fin m' → (ι → 𝕜),
        (∀ j, (vecSupport (v j)).card ≤ k) ∧
        (∀ j, (vecSupport (v j)).Nonempty) ∧
        Function.Injective (fun j => vecSupport (v j)) ∧
        A = ∑ j : Fin m', rankOne (v j) := by
  classical
  -- Strong induction on the total support sum `∑ j, (vecSupport (v j)).card`
  suffices hmain : ∀ N : ℕ, ∀ (r : ℕ) (v : Fin r → (ι → 𝕜)),
      (∑ j : Fin r, (vecSupport (v j)).card) = N →
      (∀ j, (vecSupport (v j)).card ≤ k) →
      ∃ m' : ℕ, m' ≤ r ∧
        ∃ w : Fin m' → (ι → 𝕜),
          (∀ j, (vecSupport (w j)).card ≤ k) ∧
          (∀ j, (vecSupport (w j)).Nonempty) ∧
          Function.Injective (fun j => vecSupport (w j)) ∧
          (∑ j : Fin r, rankOne (v j)) = ∑ j : Fin m', rankOne (w j) by
    rcases h with ⟨v, hsupp, hsum⟩
    rcases hmain _ m v rfl hsupp with ⟨m', hm', w, hw_k, hw_ne, hw_inj, hweq⟩
    exact ⟨m', hm', w, hw_k, hw_ne, hw_inj, hsum.trans hweq⟩
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ih =>
    intro r v hN hsupp
    -- If two distinct nonempty columns share the same support, rotate them to strictly reduce
    -- the total support cardinality and recurse; otherwise filter out any zero columns.
    by_cases hdup : ∃ a b : Fin r, a ≠ b ∧ (vecSupport (v a)).Nonempty ∧
        vecSupport (v a) = vecSupport (v b)
    · rcases hdup with ⟨a, b, hab, hne, heq_supp⟩
      obtain ⟨i₀, hi₀⟩ := hne
      have hua : v a i₀ ≠ 0 := mem_vecSupport.mp hi₀
      obtain ⟨w₁, w₂, hrot, hw1_sub, hw2_sub⟩ := two_vector_zero_coord (v a) (v b) i₀ (Or.inl hua)
      have hunion : vecSupport (v a) ∪ vecSupport (v b) = vecSupport (v a) := by
        rw [← heq_supp, Finset.union_idempotent]
      rw [hunion] at hw1_sub hw2_sub
      let v' : Fin r → (ι → 𝕜) := fun j => if j = a then w₁ else if j = b then w₂ else v j
      have hv'_supp : ∀ j, (vecSupport (v' j)).card ≤ k := by
        intro j
        by_cases hja : j = a
        · subst hja; simp only [v', ↓reduceIte]
          exact (Finset.card_le_card hw1_sub).trans (hsupp j)
        · by_cases hjb : j = b
          · subst hjb; simp only [v', hja, ↓reduceIte]
            exact (Finset.card_le_card (hw2_sub.trans (Finset.erase_subset _ _))).trans (hsupp a)
          · simp only [v', hja, hjb, ↓reduceIte]; exact hsupp j
      have hcard_w1 : (vecSupport w₁).card ≤ (vecSupport (v a)).card := Finset.card_le_card hw1_sub
      have hcard_w2 : (vecSupport w₂).card < (vecSupport (v a)).card :=
        lt_of_le_of_lt (Finset.card_le_card hw2_sub) (Finset.card_erase_lt_of_mem hi₀)
      have hN'_lt : (∑ j : Fin r, (vecSupport (v' j)).card) < N := by
        rw [← hN]
        have hsplit : ∀ f : Fin r → ℕ,
            ∑ j : Fin r, f j = f a + f b + ∑ j ∈ (Finset.univ.erase a).erase b, f j := by
          intro f
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a)]
          have hb_mem : b ∈ Finset.univ.erase a := Finset.mem_erase.mpr ⟨hab.symm, Finset.mem_univ b⟩
          rw [← Finset.add_sum_erase _ _ hb_mem]
          ring
        rw [hsplit (fun j => (vecSupport (v' j)).card), hsplit (fun j => (vecSupport (v j)).card)]
        have hrest : ∑ j ∈ (Finset.univ.erase a).erase b, (vecSupport (v' j)).card =
            ∑ j ∈ (Finset.univ.erase a).erase b, (vecSupport (v j)).card := by
          refine Finset.sum_congr rfl fun j hj => ?_
          have hjb : j ≠ b := (Finset.mem_erase.mp hj).1
          have hja : j ≠ a := (Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).1
          simp [v', hja, hjb]
        have hva' : v' a = w₁ := by simp [v']
        have hvb' : v' b = w₂ := by simp [v', hab.symm]
        rw [hrest, hva', hvb', ← heq_supp]
        omega
      have hsum_eq : ∑ j : Fin r, rankOne (v j) = ∑ j : Fin r, rankOne (v' j) := by
        have hsplit : ∀ f : Fin r → Matrix ι ι 𝕜,
            ∑ j : Fin r, f j = f a + f b + ∑ j ∈ (Finset.univ.erase a).erase b, f j := by
          intro f
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a)]
          have hb_mem : b ∈ Finset.univ.erase a := Finset.mem_erase.mpr ⟨hab.symm, Finset.mem_univ b⟩
          rw [← Finset.add_sum_erase _ _ hb_mem]
          abel
        rw [hsplit (fun j => rankOne (v j)), hsplit (fun j => rankOne (v' j))]
        have hrest : ∑ j ∈ (Finset.univ.erase a).erase b, rankOne (v' j) =
            ∑ j ∈ (Finset.univ.erase a).erase b, rankOne (v j) := by
          refine Finset.sum_congr rfl fun j hj => ?_
          have hjb : j ≠ b := (Finset.mem_erase.mp hj).1
          have hja : j ≠ a := (Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).1
          simp [v', hja, hjb]
        have hva' : v' a = w₁ := by simp [v']
        have hvb' : v' b = w₂ := by simp [v', hab.symm]
        rw [hrest, hva', hvb', hrot]
      rcases ih _ hN'_lt r v' rfl hv'_supp with ⟨m', hm', w, hw_k, hw_ne, hw_inj, hweq⟩
      exact ⟨m', hm', w, hw_k, hw_ne, hw_inj, hsum_eq.trans hweq⟩
    · -- No two distinct nonempty columns share the same support! Just filter to nonempty columns.
      push Not at hdup
      let S : Finset (Fin r) := Finset.univ.filter fun j => (vecSupport (v j)).Nonempty
      let e : Fin S.card ≃ S := (Fintype.equivFinOfCardEq (Fintype.card_coe S)).symm
      refine ⟨S.card, (Finset.card_le_univ S).trans (by simp), fun j => v (e j).1, ?_, ?_, ?_, ?_⟩
      · intro j; exact hsupp (e j).1
      · intro j; exact (Finset.mem_filter.mp (e j).2).2
      · intro j₁ j₂ heq
        by_contra hne
        have he_ne : (e j₁).1 ≠ (e j₂).1 := fun h => hne (e.injective (Subtype.ext h))
        exact hdup (e j₁).1 (e j₂).1 he_ne (Finset.mem_filter.mp (e j₁).2).2 heq
      · have hfilt : ∑ j : Fin r, rankOne (v j) = ∑ j ∈ S, rankOne (v j) := by
          symm
          refine Finset.sum_subset (Finset.subset_univ S) fun j _ hj => ?_
          have hempty : vecSupport (v j) = ∅ := by
            rw [Finset.mem_filter] at hj
            push Not at hj
            exact hj (Finset.mem_univ j)
          have hv0 : v j = 0 := vecSupport_eq_empty_iff.mp hempty
          simp [hv0]
        rw [hfilt]
        rw [← Finset.sum_coe_sort S (fun j => rankOne (v j))]
        exact (Equiv.sum_comp e (fun x : S => rankOne (v x.1))).symm

end CubeFW3
