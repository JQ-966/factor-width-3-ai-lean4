import FactorWidth3.Defs
import Mathlib.LinearAlgebra.Dimension.Finrank

open scoped Matrix BigOperators

namespace FactorWidth3

variable {𝕜 : Type*} [RCLike 𝕜]

/-! ### Elementary properties of Hermitian PSD matrices over `𝕜 ∈ {ℝ, ℂ}` -/

lemma star_ofReal_inv (r : ℝ) : star ((r⁻¹ : ℝ) : 𝕜) = ((r⁻¹ : ℝ) : 𝕜) := by
  rw [RCLike.star_def, RCLike.conj_ofReal]

lemma star_inv_ofReal (r : ℝ) : star ((r : 𝕜)⁻¹) = (r : 𝕜)⁻¹ := by
  rw [← RCLike.ofReal_inv, RCLike.star_def, RCLike.conj_ofReal]

lemma star_mul_self_eq_ofReal_norm_sq (c : 𝕜) : star c * c = ((‖c‖ ^ 2 : ℝ) : 𝕜) := by
  rw [RCLike.star_def, RCLike.conj_mul]
  push_cast
  rfl

lemma IsPSD.diag_im_zero {ι : Type*} [Fintype ι] {M : Matrix ι ι 𝕜}
    (h : IsPSD M) (u : ι) : RCLike.im (M u u) = 0 := by
  have hstar : star (M u u) = M u u := by
    have := congr_fun (congr_fun h.1 u) u
    simpa [Matrix.conjTranspose_apply] using this
  exact RCLike.conj_eq_iff_im.mp (by simpa [RCLike.star_def] using hstar)

lemma IsPSD.diag_eq_ofReal_re {ι : Type*} [Fintype ι] {M : Matrix ι ι 𝕜}
    (h : IsPSD M) (u : ι) : M u u = (RCLike.re (M u u) : 𝕜) := by
  have hstar : star (M u u) = M u u := by
    have := congr_fun (congr_fun h.1 u) u
    simpa [Matrix.conjTranspose_apply] using this
  exact (RCLike.conj_eq_iff_re.mp (by simpa [RCLike.star_def] using hstar)).symm

lemma IsPSD.diag_re_nonneg {ι : Type*} [Fintype ι] [DecidableEq ι] {M : Matrix ι ι 𝕜}
    (h : IsPSD M) (u : ι) : 0 ≤ RCLike.re (M u u) := by
  have hq := h.2 (Pi.single u (1 : 𝕜))
  have hval : star (Pi.single u (1 : 𝕜)) ⬝ᵥ M.mulVec (Pi.single u (1 : 𝕜)) = M u u := by
    simp [dotProduct, Matrix.mulVec, Pi.single_apply]
  rw [hval] at hq
  exact hq

lemma IsPSD.entry_eq_zero_of_diag_eq_zero {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : Matrix ι ι 𝕜} (h : IsPSD M) (u j : ι) (hd : M u u = 0) :
    M u j = 0 ∧ M j u = 0 := by
  have hsym : M j u = star (M u j) := by
    have := congr_fun (congr_fun h.1 j) u
    simpa [Matrix.conjTranspose_apply] using this.symm
  suffices h0 : M u j = 0 by exact ⟨h0, by rw [hsym, h0, star_zero]⟩
  by_cases hju : j = u
  · subst hju; exact hd
  · by_contra hc
    set c : 𝕜 := M u j
    have hns : 0 < ‖c‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hc)
    set t : ℝ := RCLike.re (M j j) / (2 * ‖c‖ ^ 2) + 1
    let x : ι → 𝕜 := Pi.single j (1 : 𝕜) + Pi.single u ((-t : 𝕜) * c)
    have hq := h.2 x
    have hquad : star x ⬝ᵥ M.mulVec x =
        M j j - ((2 * t * ‖c‖ ^ 2 : ℝ) : 𝕜) := by
      have hx_j : x j = 1 := by simp [x, Ne.symm hju]
      have hx_u : x u = (-t : 𝕜) * c := by simp [x, hju]
      have hx_other : ∀ i, i ≠ j → i ≠ u → x i = 0 := by
        intro i hij hiu; simp [x, hij, hiu]
      have hsum_single : ∀ f : ι → 𝕜, (∀ i, i ≠ j → i ≠ u → f i = 0) →
          ∑ i : ι, f i = f j + f u := by
        intro f hf
        rw [← Finset.sum_subset (Finset.subset_univ ({j, u} : Finset ι))]
        · rw [Finset.sum_pair hju]
        · intro i _ hi
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi
          exact hf i hi.1 hi.2
      have hmul : ∀ i, M.mulVec x i = M i j + M i u * ((-t : 𝕜) * c) := by
        intro i
        simp only [Matrix.mulVec, dotProduct]
        rw [hsum_single]
        · rw [hx_j, hx_u, mul_one]
        · intro k hkj hku; rw [hx_other k hkj hku, mul_zero]
      have hst_neg_t : star ((-t : 𝕜)) = (-t : 𝕜) := by
        rw [show (-t : 𝕜) = ((-t : ℝ) : 𝕜) by push_cast; rfl, RCLike.star_def, RCLike.conj_ofReal]
      simp only [dotProduct, Pi.star_apply]
      rw [hsum_single]
      · rw [hx_j, hx_u, hmul j, hmul u, hd, star_one, one_mul, zero_mul, add_zero, hsym,
          star_mul, hst_neg_t]
        change M j j + star c * ((-t : 𝕜) * c) + star c * (-t : 𝕜) * c = M j j - ((2 * t * ‖c‖ ^ 2 : ℝ) : 𝕜)
        have h1 : star c * ((-t : 𝕜) * c) = (-t : 𝕜) * ((‖c‖ ^ 2 : ℝ) : 𝕜) := by
          rw [show star c * ((-t : 𝕜) * c) = (-t : 𝕜) * (star c * c) by ring,
            star_mul_self_eq_ofReal_norm_sq]
        have h2 : star c * (-t : 𝕜) * c = (-t : 𝕜) * ((‖c‖ ^ 2 : ℝ) : 𝕜) := by
          rw [show star c * (-t : 𝕜) * c = (-t : 𝕜) * (star c * c) by ring,
            star_mul_self_eq_ofReal_norm_sq]
        rw [h1, h2]
        push_cast
        ring
      · intro k hkj hku; rw [hx_other k hkj hku, star_zero, zero_mul]
    rw [hquad, map_sub, RCLike.ofReal_re] at hq
    have hcalc : RCLike.re (M j j) - 2 * t * ‖c‖ ^ 2 = -2 * ‖c‖ ^ 2 := by
      dsimp only [t]
      field_simp [ne_of_gt hns]
      ring
    linarith

lemma IsPSD.sub_schur_isPSD {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : Matrix ι ι 𝕜} (h : IsPSD M) (u : ι) (hd : M u u ≠ 0) :
    let d : ℝ := RCLike.re (M u u)
    let z : ι → 𝕜 := fun i => ((Real.sqrt d)⁻¹ : 𝕜) * M i u
    IsPSD (M - rankOne z) := by
  intro d z
  have hd_eq : M u u = (d : 𝕜) := h.diag_eq_ofReal_re u
  have hd_pos : 0 < d := by
    have hnn := h.diag_re_nonneg u
    refine lt_of_le_of_ne hnn fun h0 => hd ?_
    rw [hd_eq, ← h0, RCLike.ofReal_zero]
  have hsq : ((Real.sqrt d) : 𝕜) * ((Real.sqrt d) : 𝕜) = (d : 𝕜) := by
    exact_mod_cast Real.mul_self_sqrt (le_of_lt hd_pos)
  have hinv_sq : ((Real.sqrt d)⁻¹ : 𝕜) * ((Real.sqrt d)⁻¹ : 𝕜) = (d : 𝕜)⁻¹ := by
    rw [← mul_inv, hsq]
  have hinv_star : star (((Real.sqrt d)⁻¹ : 𝕜)) = ((Real.sqrt d)⁻¹ : 𝕜) :=
    star_inv_ofReal (Real.sqrt d)
  refine ⟨h.1.sub (rankOne_conjTranspose z), fun x => ?_⟩
  set s : 𝕜 := ∑ i : ι, M u i * x i
  have hs_star : ∑ i : ι, star (x i) * M i u = star s := by
    simp only [s, star_sum, star_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hij : star (M u i) = M i u := by
      have := congr_fun (congr_fun h.1 i) u
      simpa [Matrix.conjTranspose_apply] using this
    rw [hij, mul_comm]
  let t : 𝕜 := -s / (d : 𝕜)
  let w : ι → 𝕜 := x + Pi.single u t
  have hw : star w ⬝ᵥ M.mulVec w = star x ⬝ᵥ (M - rankOne z).mulVec x := by
    have hM_single : M.mulVec (Pi.single u t) = fun i => M i u * t := by
      ext i; simp [Matrix.mulVec, dotProduct, Pi.single_apply]
    have hdot1 : star x ⬝ᵥ M.mulVec (Pi.single u t) = star s * t := by
      rw [hM_single, ← hs_star]
      simp only [dotProduct, Pi.star_apply, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => by ring
    have hdot2 : star (Pi.single u t) ⬝ᵥ M.mulVec x = star t * s := by
      simp only [dotProduct, Matrix.mulVec, Pi.star_apply, s]
      rw [Finset.sum_eq_single u]
      · simp
      · intro i _ hiu; simp [Pi.single_eq_of_ne hiu]
      · intro hu; exact absurd (Finset.mem_univ u) hu
    have hdot3 : star (Pi.single u t) ⬝ᵥ M.mulVec (Pi.single u t) = star t * t * (d : 𝕜) := by
      rw [hM_single]
      simp only [dotProduct, Pi.star_apply]
      rw [Finset.sum_eq_single u]
      · simp [hd_eq]; ring
      · intro i _ hiu; simp [Pi.single_eq_of_ne hiu]
      · intro hu; exact absurd (Finset.mem_univ u) hu
    have hrank : star x ⬝ᵥ (rankOne z).mulVec x = star s * s / (d : 𝕜) := by
      rw [star_dotProduct_rankOne_mulVec]
      have hz_sum : ∑ j : ι, star (z j) * x j = ((Real.sqrt d)⁻¹ : 𝕜) * s := by
        simp only [z, s, star_mul, hinv_star, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        have hji : star (M j u) = M u j := by
          have := congr_fun (congr_fun h.1 u) j
          simpa [Matrix.conjTranspose_apply] using this
        rw [hji]; ring
      rw [hz_sum, star_mul, hinv_star]
      have hreord : star s * ((Real.sqrt d)⁻¹ : 𝕜) * (((Real.sqrt d)⁻¹ : 𝕜) * s) =
          (((Real.sqrt d)⁻¹ : 𝕜) * ((Real.sqrt d)⁻¹ : 𝕜)) * (star s * s) := by ring
      rw [hreord, hinv_sq, div_eq_inv_mul]
    rw [show star w = star x + star (Pi.single u t) by
      ext i; by_cases hi : i = u <;> simp [w, hi]]
    rw [Matrix.mulVec_add, dotProduct_add, add_dotProduct, add_dotProduct,
      hdot1, hdot2, hdot3, Matrix.sub_mulVec, dotProduct_sub, hrank]
    have hd_ne : (d : 𝕜) ≠ 0 := by exact_mod_cast ne_of_gt hd_pos
    have ht_star : star t = -star s / (d : 𝕜) := by
      simp [t, div_eq_mul_inv, star_mul, mul_comm]
    rw [ht_star]
    dsimp only [t]
    field_simp [hd_ne]
    ring
  rw [← hw]
  exact h.2 w

/-- Deleting a zero row and column `u` preserves matrix rank. -/
lemma rank_submatrix_ne_of_row_col_zero {V : Type*} [Fintype V] [DecidableEq V]
    {T : Matrix V V 𝕜} (u : V)
    (hrow : ∀ j, T u j = 0) (hcol : ∀ i, T i u = 0) :
    (T.submatrix (Subtype.val : {x : V // x ≠ u} → V) (Subtype.val : {x : V // x ≠ u} → V)).rank = T.rank := by
  let T' : Matrix {x : V // x ≠ u} {x : V // x ≠ u} 𝕜 :=
    T.submatrix Subtype.val Subtype.val
  let ext0 : ({x : V // x ≠ u} → 𝕜) →ₗ[𝕜] (V → 𝕜) :=
    { toFun := fun y i => if hi : i = u then 0 else y ⟨i, hi⟩
      map_add' := fun a b => by ext i; by_cases hi : i = u <;> simp [hi]
      map_smul' := fun c a => by ext i; by_cases hi : i = u <;> simp [hi] }
  have hext0_inj : Function.Injective ext0 := by
    intro a b hab
    ext ⟨i, hi⟩
    have := congr_fun hab i
    simpa [ext0, hi] using this
  have hrange : LinearMap.range T.mulVecLin =
      Submodule.map ext0 (LinearMap.range T'.mulVecLin) := by
    ext v
    simp only [LinearMap.mem_range, Submodule.mem_map]
    constructor
    · rintro ⟨x, rfl⟩
      refine ⟨T'.mulVec (fun y => x y.1), ⟨fun y => x y.1, rfl⟩, ?_⟩
      ext i
      by_cases hi : i = u
      · subst hi
        simp only [ext0, LinearMap.coe_mk, AddHom.coe_mk, ↓reduceDIte,
          Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct]
        exact (Finset.sum_eq_zero fun j _ => by rw [hrow j, zero_mul]).symm
      · simp only [ext0, LinearMap.coe_mk, AddHom.coe_mk, hi, ↓reduceDIte,
          Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, T', Matrix.submatrix_apply]
        have hsplit : ∑ j : V, T i j * x j =
            T i u * x u + ∑ j ∈ Finset.univ.erase u, T i j * x j :=
          (Finset.add_sum_erase _ _ (Finset.mem_univ u)).symm
        rw [hsplit, hcol i, zero_mul, zero_add]
        refine Finset.sum_bij (fun (y : {x : V // x ≠ u}) _ => y.1)
          (fun y _ => Finset.mem_erase.mpr ⟨y.2, Finset.mem_univ _⟩)
          (fun _ _ _ _ h => Subtype.ext h)
          (fun j hj => ⟨⟨j, (Finset.mem_erase.mp hj).1⟩, Finset.mem_univ _, rfl⟩)
          (fun _ _ => rfl)
    · rintro ⟨w, ⟨y, rfl⟩, rfl⟩
      refine ⟨ext0 y, ?_⟩
      ext i
      by_cases hi : i = u
      · subst hi
        simp only [ext0, LinearMap.coe_mk, AddHom.coe_mk, ↓reduceDIte,
          Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct]
        exact Finset.sum_eq_zero fun j _ => by rw [hrow j, zero_mul]
      · simp only [ext0, LinearMap.coe_mk, AddHom.coe_mk, hi, ↓reduceDIte,
          Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, T', Matrix.submatrix_apply]
        have hsplit : ∑ j : V, T i j * (if hj : j = u then 0 else y ⟨j, hj⟩) =
            T i u * 0 + ∑ j ∈ Finset.univ.erase u, T i j * (if hj : j = u then 0 else y ⟨j, hj⟩) := by
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ u)]
          simp
        rw [hsplit, mul_zero, zero_add]
        refine Finset.sum_bij (fun j hj => (⟨j, (Finset.mem_erase.mp hj).1⟩ : {x : V // x ≠ u}))
          (fun _ _ => Finset.mem_univ _)
          (fun _ _ _ _ h => congr_arg Subtype.val h)
          (fun z _ => ⟨z.1, Finset.mem_erase.mpr ⟨z.2, Finset.mem_univ _⟩, rfl⟩)
          (fun j hj => by simp [(Finset.mem_erase.mp hj).1])
  change Module.finrank 𝕜 (LinearMap.range T'.mulVecLin) =
    Module.finrank 𝕜 (LinearMap.range T.mulVecLin)
  rw [hrange]
  exact (Submodule.equivMapOfInjective ext0 hext0_inj (LinearMap.range T'.mulVecLin)).finrank_eq

/-- Subtracting the Schur-complement rank-one pivot drops matrix rank by exactly 1. -/
lemma rank_sub_schur_add_one {V : Type*} [Fintype V] [DecidableEq V]
    {M : Matrix V V 𝕜} (h : IsPSD M) (u : V) (hd : M u u ≠ 0) :
    let d : ℝ := RCLike.re (M u u)
    let z : V → 𝕜 := fun i => ((Real.sqrt d)⁻¹ : 𝕜) * M i u
    (M - rankOne z).rank + 1 = M.rank := by
  intro d z
  have hd_eq : M u u = (d : 𝕜) := h.diag_eq_ofReal_re u
  have hd_pos : 0 < d := lt_of_le_of_ne (h.diag_re_nonneg u) fun h0 =>
    hd (by rw [hd_eq, ← h0, RCLike.ofReal_zero])
  have hsqrt_ne : (Real.sqrt d : 𝕜) ≠ 0 := by exact_mod_cast ne_of_gt (Real.sqrt_pos.mpr hd_pos)
  have hsq : (Real.sqrt d : 𝕜) * (Real.sqrt d : 𝕜) = (d : 𝕜) := by
    exact_mod_cast Real.mul_self_sqrt (le_of_lt hd_pos)
  have hinv_star : star (((Real.sqrt d)⁻¹ : 𝕜)) = ((Real.sqrt d)⁻¹ : 𝕜) :=
    star_inv_ofReal (Real.sqrt d)
  set S : Matrix V V 𝕜 := M - rankOne z
  have hzu : z u = (Real.sqrt d : 𝕜) := by
    dsimp only [z]
    rw [hd_eq, ← hsq]
    field_simp [hsqrt_ne]
  have hz_ne : z ≠ 0 := fun h0 => hsqrt_ne (by rw [← hzu, h0]; rfl)
  have hS_row : ∀ j, S u j = 0 := by
    intro j
    have hstar : star (M j u) = M u j := by
      have := congr_fun (congr_fun h.1 u) j
      simpa [Matrix.conjTranspose_apply] using this
    simp only [S, Matrix.sub_apply, rankOne_apply, z, star_mul, hinv_star, hstar, hd_eq]
    rw [← hsq]
    field_simp [hsqrt_ne]
    ring
  have hMz : M.mulVec (Pi.single u ((Real.sqrt d)⁻¹ : 𝕜)) = z := by
    ext i
    simp [Matrix.mulVec, dotProduct, Pi.single_apply, z, mul_comm]
  have hrankOne_mul : ∀ x : V → 𝕜, (rankOne z).mulVec x = (star z ⬝ᵥ x) • z := by
    intro x; ext i
    simp only [Matrix.mulVec, dotProduct, rankOne_apply, Pi.star_apply, Pi.smul_apply,
      smul_eq_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => by ring
  have hrange_eq : LinearMap.range M.mulVecLin =
      LinearMap.range S.mulVecLin ⊔ Submodule.span 𝕜 {z} := by
    apply le_antisymm
    · rintro _ ⟨x, rfl⟩
      have hdecomp : M.mulVecLin x = S.mulVecLin x + (star z ⬝ᵥ x) • z := by
        simp only [Matrix.mulVecLin_apply, S, Matrix.sub_mulVec, hrankOne_mul, sub_add_cancel]
      rw [hdecomp]
      exact Submodule.add_mem_sup ⟨x, rfl⟩ (Submodule.smul_mem _ _ (Submodule.subset_span rfl))
    · refine sup_le ?_ ?_
      · rintro _ ⟨x, rfl⟩
        refine ⟨x - (star z ⬝ᵥ x) • Pi.single u ((Real.sqrt d)⁻¹ : 𝕜), ?_⟩
        simp only [Matrix.mulVecLin_apply, S, Matrix.sub_mulVec, hrankOne_mul,
          Matrix.mulVec_sub, Matrix.mulVec_smul, hMz]
      · rw [Submodule.span_singleton_le_iff_mem]
        exact ⟨Pi.single u ((Real.sqrt d)⁻¹ : 𝕜), hMz⟩
  have hdisj : Disjoint (LinearMap.range S.mulVecLin) (Submodule.span 𝕜 {z}) := by
    rw [Submodule.disjoint_def]
    intro v hvS hvz
    rcases hvS with ⟨x, rfl⟩
    rw [Submodule.mem_span_singleton] at hvz
    rcases hvz with ⟨c, hc⟩
    have hvu : (S.mulVecLin x) u = 0 := by
      simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct]
      exact Finset.sum_eq_zero fun j _ => by rw [hS_row j, zero_mul]
    have hcu : (c • z) u = c * (Real.sqrt d : 𝕜) := by simp [hzu]
    have hc0 : c = 0 := by
      have : c * (Real.sqrt d : 𝕜) = 0 := by rw [← hcu, hc, hvu]
      exact (mul_eq_zero.mp this).resolve_right hsqrt_ne
    rw [← hc, hc0, zero_smul]
  have hinf : LinearMap.range S.mulVecLin ⊓ Submodule.span 𝕜 {z} = ⊥ := hdisj.eq_bot
  have hgrass := Submodule.finrank_sup_add_finrank_inf_eq
    (LinearMap.range S.mulVecLin) (Submodule.span 𝕜 {z})
  rw [← hrange_eq, hinf, finrank_bot, add_zero, finrank_span_singleton hz_ne] at hgrass
  exact hgrass.symm

/-! ### Auxiliary multigraph & Lemma 1 (Sparse Elimination) -/

/-- The simple graph induced by a multiset of non-diagonal edges `E : Multiset (Sym2 V)`. -/
def multisetGraph {V : Type*} (E : Multiset (Sym2 V)) : SimpleGraph V where
  Adj x y := x ≠ y ∧ s(x, y) ∈ E
  symm := ⟨fun _ _ ⟨hne, hm⟩ => ⟨hne.symm, by rwa [Sym2.eq_swap]⟩⟩
  loopless := ⟨fun _ ⟨hne, _⟩ => hne rfl⟩

lemma multisetGraph_adj {V : Type*} {E : Multiset (Sym2 V)} {x y : V} :
    (multisetGraph E).Adj x y ↔ x ≠ y ∧ s(x, y) ∈ E := Iff.rfl

/-- Distinct neighbors of `u` in `multisetGraph E`. -/
noncomputable def distinctNeighbors {V : Type*} [Fintype V] [DecidableEq V]
    (E : Multiset (Sym2 V)) (u : V) : Finset V := by
  classical
  exact Finset.univ.filter (fun w => w ≠ u ∧ s(u, w) ∈ E)

lemma mem_distinctNeighbors {V : Type*} [Fintype V] [DecidableEq V]
    {E : Multiset (Sym2 V)} {u w : V} :
    w ∈ distinctNeighbors E u ↔ w ≠ u ∧ s(u, w) ∈ E := by
  classical
  simp [distinctNeighbors]

/-- Handshaking inequality: `∑ u, (distinctNeighbors E u).card ≤ 2 * E.card`. -/
lemma sum_distinctNeighbors_card_le {V : Type*} [Fintype V] [DecidableEq V]
    (E : Multiset (Sym2 V)) :
    ∑ u : V, (distinctNeighbors E u).card ≤ 2 * E.card := by
  classical
  let E_simple : Finset (Sym2 V) := E.toFinset.filter (fun e => ¬ e.IsDiag)
  have hsum_eq : ∑ u : V, (distinctNeighbors E u).card =
      ∑ e ∈ E_simple, (Finset.univ.filter (fun u : V => u ∈ e)).card := by
    have h1 : ∀ u : V, (distinctNeighbors E u).card =
        (E_simple.filter (fun e => u ∈ e)).card := by
      intro u
      refine Finset.card_bij (fun w _ => s(u, w)) ?_ ?_ ?_
      · intro w hw
        rw [mem_distinctNeighbors] at hw
        simp only [E_simple, Finset.mem_filter, Multiset.mem_toFinset, Sym2.mem_iff,
          Sym2.mk_isDiag_iff]
        exact ⟨⟨hw.2, hw.1.symm⟩, Or.inl trivial⟩
      · intro w₁ hw₁ w₂ hw₂ hpair
        rw [mem_distinctNeighbors] at hw₁ hw₂
        rcases Sym2.eq_iff.mp hpair with ⟨_, h2⟩ | ⟨h1, _⟩
        · exact h2
        · exact absurd h1.symm hw₂.1
      · intro e he
        simp only [E_simple, Finset.mem_filter, Multiset.mem_toFinset] at he
        rcases he with ⟨⟨heE, hnd⟩, hue⟩
        induction e using Sym2.ind with
        | _ a b =>
          have hab : a ≠ b := by simpa [Sym2.mk_isDiag_iff] using hnd
          rcases Sym2.mem_iff.mp hue with rfl | rfl
          · exact ⟨b, mem_distinctNeighbors.mpr ⟨hab.symm, heE⟩, rfl⟩
          · exact ⟨a, mem_distinctNeighbors.mpr ⟨hab, by rwa [Sym2.eq_swap]⟩, Sym2.eq_swap⟩
    simp_rw [h1]
    simp only [Finset.card_eq_sum_ones, Finset.sum_filter]
    exact Finset.sum_comm
  rw [hsum_eq]
  have heach : ∀ e ∈ E_simple, (Finset.univ.filter (fun u : V => u ∈ e)).card ≤ 2 := by
    intro e _
    induction e using Sym2.ind with
    | _ a b =>
      have hsub : Finset.univ.filter (fun u : V => u ∈ s(a, b)) ⊆ {a, b} := by
        intro u hu
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Sym2.mem_iff] at hu
        simp [hu]
      exact (Finset.card_le_card hsub).trans Finset.card_le_two
  calc
    ∑ e ∈ E_simple, (Finset.univ.filter (fun u : V => u ∈ e)).card
        ≤ ∑ _e ∈ E_simple, 2 := Finset.sum_le_sum heach
    _ = E_simple.card * 2 := by simp
    _ = 2 * E_simple.card := mul_comm _ _
    _ ≤ 2 * E.toFinset.card := Nat.mul_le_mul_left 2 (Finset.card_filter_le _ _)
    _ ≤ 2 * E.card := Nat.mul_le_mul_left 2 (Multiset.toFinset_card_le E)

/-- Any multigraph on `v ≥ 1` vertices with `E.card ≤ v + 1` has a vertex with ≤ 2 distinct neighbors. -/
lemma exists_vertex_distinctNeighbors_le_two {V : Type*} [Fintype V] [DecidableEq V]
    [Nonempty V] (E : Multiset (Sym2 V)) (hE : E.card ≤ Fintype.card V + 1) :
    ∃ u : V, (distinctNeighbors E u).card ≤ 2 := by
  by_contra h
  push Not at h
  have hge3 : ∀ u : V, 3 ≤ (distinctNeighbors E u).card := fun u => h u
  have hv4 : 4 ≤ Fintype.card V := by
    obtain ⟨u0⟩ := ‹Nonempty V›
    have hsub : insert u0 (distinctNeighbors E u0) ⊆ Finset.univ := Finset.subset_univ _
    have hnot : u0 ∉ distinctNeighbors E u0 := fun hu => (mem_distinctNeighbors.mp hu).1 rfl
    have hcard := Finset.card_le_card hsub
    rw [Finset.card_insert_of_notMem hnot, Finset.card_univ] at hcard
    have := hge3 u0
    omega
  have hsum_lo : 3 * Fintype.card V ≤ ∑ u : V, (distinctNeighbors E u).card := by
    calc
      3 * Fintype.card V = ∑ _u : V, 3 := by simp [mul_comm]
      _ ≤ ∑ u : V, (distinctNeighbors E u).card := Finset.sum_le_sum fun u _ => hge3 u
  have hsum_hi := sum_distinctNeighbors_card_le E
  omega

/-- **Lemma 1 (Sparse Elimination on an Auxiliary Supergraph).**
    Let `M` be a Hermitian PSD matrix over `𝕜 ∈ {ℝ, ℂ}` on a finite index set `V`.
    Suppose `E : Multiset (Sym2 V)` is a connected auxiliary multigraph (parallel edges and
    zero-valued edges permitted) with `E.card ≤ Fintype.card V + 1` containing every nonzero
    off-diagonal entry of `M`. Then `M` admits a width-3 factorization of length `M.rank`. -/
theorem sparse_elimination_lemma :
    ∀ (n : ℕ) {V : Type*} [Fintype V] [DecidableEq V]
      (M : Matrix V V 𝕜) (E : Multiset (Sym2 V)),
      Fintype.card V = n →
      IsPSD M →
      (multisetGraph E).Connected →
      E.card ≤ n + 1 →
      (∀ i j : V, i ≠ j → M i j ≠ 0 → s(i, j) ∈ E) →
      HasWidthKFactorization 3 M.rank M := by
  intro n
  induction n with
  | zero =>
    intro V _ _ M E hcard _ hconn _ _
    exfalso
    have : IsEmpty V := Fintype.card_eq_zero_iff.mp hcard
    exact isEmptyElim hconn.nonempty.some
  | succ n ih =>
    intro V _ _ M E hcard hPSD hconn hE hsupp
    classical
    have : Nonempty V := hconn.nonempty
    by_cases hn0 : n = 0
    · -- Base case: |V| = 1
      subst hn0
      obtain ⟨u⟩ := ‹Nonempty V›
      have huniq : ∀ x : V, x = u := by
        intro x
        by_contra hxu
        have h2 : 2 ≤ Fintype.card V := by
          have hsub : ({x, u} : Finset V) ⊆ Finset.univ := Finset.subset_univ _
          have := Finset.card_le_card hsub
          rw [Finset.card_pair hxu, Finset.card_univ] at this
          exact this
        omega
      by_cases hdu : M u u = 0
      · have hM0 : M = 0 := by
          ext i j; rw [huniq i, huniq j]; exact hdu
        subst hM0
        rw [Matrix.rank_zero]
        exact hasWidthKFactorization_zero 3
      · have hd_pos : 0 < RCLike.re (M u u) :=
          lt_of_le_of_ne (hPSD.diag_re_nonneg u) fun h0 =>
            hdu (by rw [hPSD.diag_eq_ofReal_re u, ← h0, RCLike.ofReal_zero])
        let z : V → 𝕜 := fun _ => (Real.sqrt (RCLike.re (M u u)) : 𝕜)
        have hM_eq : M = rankOne z := by
          ext i j
          rw [huniq i, huniq j, rankOne_apply]
          dsimp only [z]
          rw [RCLike.star_def, RCLike.conj_ofReal, hPSD.diag_eq_ofReal_re u]
          exact_mod_cast (Real.mul_self_sqrt (le_of_lt hd_pos)).symm
        have hfact1 : HasWidthKFactorization 3 1 M := by
          refine ⟨fun _ => z, fun _ => ?_, by simp [hM_eq]⟩
          calc
            (vecSupport z).card ≤ Fintype.card V := Finset.card_le_univ _
            _ = 1 := hcard
            _ ≤ 3 := by omega
        have hrank_le : M.rank ≤ 1 := rank_le_of_hasWidthKFactorization hfact1
        have hrank_ne : M.rank ≠ 0 := by
          intro hr0
          have hM0 : M = 0 := by
            ext i j
            have hbot : LinearMap.range M.mulVecLin = ⊥ :=
              Submodule.finrank_eq_zero.mp hr0
            have hlin : M.mulVecLin (Pi.single j 1) = 0 := by
              have hmem : M.mulVecLin (Pi.single j 1) ∈ (⊥ : Submodule 𝕜 (V → 𝕜)) := by
                rw [← hbot]; exact ⟨Pi.single j 1, rfl⟩
              exact hmem
            have := congr_fun hlin i
            simpa [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Pi.single_apply] using this
          exact hdu (by rw [hM0]; rfl)
        have hrank1 : M.rank = 1 := by omega
        rw [hrank1]
        exact hfact1
    · -- Inductive step: |V| = n + 1 ≥ 2
      have hcard_ge2 : 2 ≤ Fintype.card V := by omega
      obtain ⟨u, hu_deg⟩ := exists_vertex_distinctNeighbors_le_two E (by omega)
      -- u has at least 1 distinct neighbor because E is connected and |V| ≥ 2
      have hu_nonempty : (distinctNeighbors E u).Nonempty := by
        have hex : ∃ w : V, w ≠ u := by
          by_contra hall
          push Not at hall
          have hle1 : Fintype.card V ≤ 1 := by
            have hsub : (Finset.univ : Finset V) ⊆ {u} := fun x _ => Finset.mem_singleton.mpr (hall x)
            simpa using Finset.card_le_card hsub
          omega
        rcases hex with ⟨w, hwu⟩
        obtain ⟨p⟩ := hconn u w
        cases p with
        | nil => exact absurd rfl hwu
        | @cons _ b _ hadj _ =>
          exact ⟨b, mem_distinctNeighbors.mpr ⟨hadj.1.symm, hadj.2⟩⟩
      -- Prepare the reduced vertex type V' = {x : V // x ≠ u}
      let V' := {x : V // x ≠ u}
      have hV'_nonempty : Nonempty V' := by
        rcases hu_nonempty with ⟨w, hw⟩
        exact ⟨⟨w, (mem_distinctNeighbors.mp hw).1⟩⟩
      have hcard' : Fintype.card V' = n := by
        have h1 : Fintype.card {x : V // x ≠ u} = Fintype.card V - Fintype.card {x : V // x = u} :=
          Fintype.card_subtype_compl (fun x : V => x = u)
        have h2 : Fintype.card {x : V // x = u} = 1 := Fintype.card_unique
        change Fintype.card {x : V // x ≠ u} = n
        omega
      let E_rem_raw : Multiset (Sym2 V) := E.filter (fun e => u ∉ e)
      let E_inc : Multiset (Sym2 V) := E.filter (fun e => u ∈ e)
      have hE_split : E.card = E_rem_raw.card + E_inc.card := by
        have := Multiset.filter_add_not (fun e : Sym2 V => u ∉ e) E
        have hc := congr_arg Multiset.card this
        rw [Multiset.card_add] at hc
        simpa [E_rem_raw, E_inc] using hc.symm
      -- Every distinct neighbor w of u contributes a distinct edge s(u, w) in E_inc
      have hinc_ge : (distinctNeighbors E u).card ≤ E_inc.card := by
        have hinj : Function.Injective (fun w : V => s(u, w)) := by
          intro w₁ w₂ h
          rcases Sym2.eq_iff.mp h with ⟨_, h2⟩ | ⟨h1, h2⟩
          · exact h2
          · exact h2.trans h1
        have hsub : (distinctNeighbors E u).map ⟨fun w => s(u, w), hinj⟩ ⊆ E_inc.toFinset := by
          intro e he
          rcases Finset.mem_map.mp he with ⟨w, hw, rfl⟩
          rw [mem_distinctNeighbors] at hw
          rw [Multiset.mem_toFinset]
          exact Multiset.mem_filter.mpr ⟨hw.2, Sym2.mem_mk_left u w⟩
        have hc := Finset.card_le_card hsub
        rw [Finset.card_map] at hc
        exact hc.trans (Multiset.toFinset_card_le E_inc)
      -- Project E_rem_raw into Multiset (Sym2 V') via total projection toV'
      let toV' : V → V' := fun x => if hx : x = u then hV'_nonempty.some else ⟨x, hx⟩
      let E_base : Multiset (Sym2 V') := E_rem_raw.map (Sym2.map toV')
      have hE_base_card : E_base.card = E_rem_raw.card := Multiset.card_map _ _
      have hmem_E_base : ∀ (a b : V'), s(a.1, b.1) ∈ E → s(a, b) ∈ E_base := by
        intro a b hab
        have hnu : u ∉ s(a.1, b.1) := by
          simp only [Sym2.mem_iff, not_or]
          exact ⟨a.2.symm, b.2.symm⟩
        have hmem_raw : s(a.1, b.1) ∈ E_rem_raw := Multiset.mem_filter.mpr ⟨hab, hnu⟩
        refine Multiset.mem_map.mpr ⟨s(a.1, b.1), hmem_raw, ?_⟩
        change s(toV' a.1, toV' b.1) = s(a, b)
        simp [toV', a.2, b.2]
      -- If u has 2 distinct neighbors p, q, add one fill edge s(p, q)
      let fillPair : (distinctNeighbors E u).card = 2 → Sym2 V' := fun h2 =>
        let h2ex := Finset.card_eq_two.mp h2
        let p := h2ex.choose
        let q := h2ex.choose_spec.choose
        let hpq := h2ex.choose_spec.choose_spec
        have hp_ne : p ≠ u := (mem_distinctNeighbors.mp (by rw [hpq.2]; exact Finset.mem_insert_self p {q})).1
        have hq_ne : q ≠ u := (mem_distinctNeighbors.mp (by rw [hpq.2]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self q))).1
        s(⟨p, hp_ne⟩, ⟨q, hq_ne⟩)
      let E' : Multiset (Sym2 V') :=
        if h2 : (distinctNeighbors E u).card = 2 then
          fillPair h2 ::ₘ E_base
        else E_base
      have hE'_base_sub : ∀ e ∈ E_base, e ∈ E' := by
        intro e he
        dsimp only [E']
        split_ifs
        · exact Multiset.mem_cons_of_mem he
        · exact he
      have hE'_fill : ∀ (a b : V'), a ≠ b → a.1 ∈ distinctNeighbors E u →
          b.1 ∈ distinctNeighbors E u → s(a, b) ∈ E' := by
        intro a b hab ha hb
        have hcard2 : (distinctNeighbors E u).card = 2 := by
          have hle2 := hu_deg
          have hge2 : 2 ≤ (distinctNeighbors E u).card := by
            have hsub : ({a.1, b.1} : Finset V) ⊆ distinctNeighbors E u := by
              intro x hx
              simp only [Finset.mem_insert, Finset.mem_singleton] at hx
              rcases hx with rfl | rfl <;> assumption
            have hc := Finset.card_le_card hsub
            rw [Finset.card_pair (Subtype.coe_ne_coe.mpr hab)] at hc
            exact hc
          omega
        dsimp only [E']
        simp only [hcard2, ↓reduceDIte]
        refine Multiset.mem_cons.mpr (Or.inl ?_)
        dsimp only [fillPair]
        set h2ex := Finset.card_eq_two.mp hcard2
        set p := h2ex.choose
        set q := h2ex.choose_spec.choose
        have hpq := h2ex.choose_spec.choose_spec
        rw [hpq.2] at ha hb
        simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
        rcases ha with ha_p | ha_q <;> rcases hb with hb_p | hb_q
        · exact absurd (Subtype.ext (ha_p.trans hb_p.symm)) hab
        · congr 1 <;> exact Subtype.ext (by assumption)
        · rw [Sym2.eq_swap]; congr 1 <;> exact Subtype.ext (by assumption)
        · exact absurd (Subtype.ext (ha_q.trans hb_q.symm)) hab
      have hE'_card : E'.card ≤ n + 1 := by
        dsimp only [E']
        split_ifs with h2
        · rw [Multiset.card_cons, hE_base_card]
          omega
        · rw [hE_base_card]
          have hpos : 1 ≤ (distinctNeighbors E u).card := Finset.Nonempty.card_pos hu_nonempty
          omega
      -- Connectivity of multisetGraph E' by strong induction on walk length
      have hconn' : (multisetGraph E').Connected := by
        have : Nonempty V' := hV'_nonempty
        refine SimpleGraph.Connected.mk fun a b => ?_
        obtain ⟨p⟩ := hconn a.1 b.1
        suffices hwalk : ∀ (L : ℕ) {x y : V} (hx : x ≠ u) (hy : y ≠ u)
            (w : (multisetGraph E).Walk x y), w.length ≤ L →
            (multisetGraph E').Reachable ⟨x, hx⟩ ⟨y, hy⟩ from
          hwalk p.length a.2 b.2 p le_rfl
        intro L
        induction L with
        | zero =>
          intro x y hx hy w hlen
          cases w with
          | nil => exact SimpleGraph.Reachable.refl _
          | cons _ _ => simp at hlen
        | succ L ihL =>
          intro x y hx hy w hlen
          cases w with
          | nil => exact SimpleGraph.Reachable.refl _
          | @cons _ x₂ _ hadj rest =>
            by_cases hx2 : x₂ = u
            · cases hx2
              cases rest with
              | nil => exact absurd rfl hy
              | @cons _ x₄ _ hadj2 rest2 =>
                have hx4 : x₄ ≠ u := hadj2.1.symm
                have hlen2 : rest2.length ≤ L := by simp at hlen; omega
                have hreach_tail := ihL hx4 hy rest2 hlen2
                by_cases h14 : x = x₄
                · subst h14; exact hreach_tail
                · have hstep : (multisetGraph E').Adj ⟨x, hx⟩ ⟨x₄, hx4⟩ := by
                    refine ⟨fun h => h14 (congr_arg Subtype.val h), ?_⟩
                    exact hE'_fill ⟨x, hx⟩ ⟨x₄, hx4⟩ (fun h => h14 (congr_arg Subtype.val h))
                      (mem_distinctNeighbors.mpr ⟨hx, by rw [Sym2.eq_swap]; exact hadj.2⟩)
                      (mem_distinctNeighbors.mpr ⟨hx4, hadj2.2⟩)
                  exact (SimpleGraph.Adj.reachable hstep).trans hreach_tail
            · have hlen1 : rest.length ≤ L := by simp at hlen; omega
              have hstep : (multisetGraph E').Adj ⟨x, hx⟩ ⟨x₂, hx2⟩ :=
                ⟨fun h => hadj.1 (congr_arg Subtype.val h),
                  hE'_base_sub _ (hmem_E_base ⟨x, hx⟩ ⟨x₂, hx2⟩ hadj.2)⟩
              exact (SimpleGraph.Adj.reachable hstep).trans (ihL hx2 hy rest hlen1)
      -- Helper to pad a width-3 factorization on V' with 0 at u
      have pad_fact : ∀ {T : Matrix V V 𝕜} {m : ℕ},
          (∀ j, T u j = 0) → (∀ i, T i u = 0) →
          HasWidthKFactorization 3 m (T.submatrix Subtype.val Subtype.val : Matrix V' V' 𝕜) →
          HasWidthKFactorization 3 m T := by
        intro T m hrow hcol ⟨v, hv, hsum⟩
        let vpad : Fin m → (V → 𝕜) := fun j i => if hi : i = u then 0 else v j ⟨i, hi⟩
        refine ⟨vpad, fun j => ?_, ?_⟩
        · have hsub : vecSupport (vpad j) ⊆ (vecSupport (v j)).map ⟨Subtype.val, Subtype.val_injective⟩ := by
            intro x hx
            rw [mem_vecSupport] at hx
            by_cases hxu : x = u
            · simp [vpad, hxu] at hx
            · refine Finset.mem_map.mpr ⟨⟨x, hxu⟩, ?_, rfl⟩
              simpa [vpad, hxu] using hx
          exact (Finset.card_le_card hsub).trans (by simpa using hv j)
        · ext i j
          by_cases hi : i = u
          · subst hi
            rw [hrow j]
            simp [Matrix.sum_apply, rankOne, vpad]
          · by_cases hj : j = u
            · subst hj
              rw [hcol i]
              simp [Matrix.sum_apply, rankOne, vpad]
            · have := congr_fun (congr_fun hsum ⟨i, hi⟩) ⟨j, hj⟩
              simpa [Matrix.submatrix_apply, Matrix.sum_apply, rankOne, vpad, hi, hj] using this
      -- Now split on whether pivot M u u = 0 or M u u ≠ 0
      by_cases hdu : M u u = 0
      · -- Zero pivot branch: row u and col u vanish
        have hrow : ∀ j, M u j = 0 := fun j => (hPSD.entry_eq_zero_of_diag_eq_zero u j hdu).1
        have hcol : ∀ i, M i u = 0 := fun i => (hPSD.entry_eq_zero_of_diag_eq_zero u i hdu).2
        let M' : Matrix V' V' 𝕜 := M.submatrix Subtype.val Subtype.val
        have hPSD' : IsPSD M' := by
          refine ⟨?_, fun x => ?_⟩
          · ext a b
            have := congr_fun (congr_fun hPSD.1 a.1) b.1
            simpa [M', Matrix.conjTranspose_apply, Matrix.submatrix_apply] using this
          · let xpad : V → 𝕜 := fun i => if hi : i = u then 0 else x ⟨i, hi⟩
            have hval : star x ⬝ᵥ M'.mulVec x = star xpad ⬝ᵥ M.mulVec xpad := by
              simp only [dotProduct, Matrix.mulVec, M', Matrix.submatrix_apply, Pi.star_apply]
              symm
              rw [← Finset.add_sum_erase _ _ (Finset.mem_univ u)]
              simp only [xpad, ↓reduceDIte, star_zero, zero_mul, zero_add]
              refine Finset.sum_bij (fun i hi => (⟨i, (Finset.mem_erase.mp hi).1⟩ : V'))
                (fun _ _ => Finset.mem_univ _)
                (fun _ _ _ _ h => congr_arg Subtype.val h)
                (fun z _ => ⟨z.1, Finset.mem_erase.mpr ⟨z.2, Finset.mem_univ _⟩, rfl⟩)
                (fun i hi => ?_)
              have hiu : i ≠ u := (Finset.mem_erase.mp hi).1
              simp only [hiu, ↓reduceDIte]
              congr 1
              rw [← Finset.add_sum_erase _ _ (Finset.mem_univ u)]
              simp only [↓reduceDIte, mul_zero, zero_add]
              refine Finset.sum_bij (fun j hj => (⟨j, (Finset.mem_erase.mp hj).1⟩ : V'))
                (fun _ _ => Finset.mem_univ _)
                (fun _ _ _ _ h => congr_arg Subtype.val h)
                (fun z _ => ⟨z.1, Finset.mem_erase.mpr ⟨z.2, Finset.mem_univ _⟩, rfl⟩)
                (fun j hj => by simp [(Finset.mem_erase.mp hj).1])
            rw [hval]
            exact hPSD.2 xpad
        have hsupp' : ∀ a b : V', a ≠ b → M' a b ≠ 0 → s(a, b) ∈ E' := by
          intro a b hab hne
          exact hE'_base_sub _ (hmem_E_base a b (hsupp a.1 b.1 (Subtype.coe_ne_coe.mpr hab) hne))
        have hih := ih M' E' hcard' hPSD' hconn' hE'_card hsupp'
        rw [rank_submatrix_ne_of_row_col_zero u hrow hcol] at hih
        exact pad_fact hrow hcol hih
      · -- Positive pivot branch: subtract rank-one Schur pivot z z*
        let d : ℝ := RCLike.re (M u u)
        let z : V → 𝕜 := fun i => ((Real.sqrt d)⁻¹ : 𝕜) * M i u
        let S : Matrix V V 𝕜 := M - rankOne z
        have hd_eq : M u u = (d : 𝕜) := hPSD.diag_eq_ofReal_re u
        have hd_pos : 0 < d := lt_of_le_of_ne (hPSD.diag_re_nonneg u) fun h0 =>
          hdu (by rw [hd_eq, ← h0, RCLike.ofReal_zero])
        have hsqrt_ne : (Real.sqrt d : 𝕜) ≠ 0 := by exact_mod_cast ne_of_gt (Real.sqrt_pos.mpr hd_pos)
        have hsq : (Real.sqrt d : 𝕜) * (Real.sqrt d : 𝕜) = (d : 𝕜) := by
          exact_mod_cast Real.mul_self_sqrt (le_of_lt hd_pos)
        have hinv_star : star (((Real.sqrt d)⁻¹ : 𝕜)) = ((Real.sqrt d)⁻¹ : 𝕜) :=
          star_inv_ofReal (Real.sqrt d)
        have hS_PSD : IsPSD S := hPSD.sub_schur_isPSD u hdu
        have hS_row : ∀ j, S u j = 0 := by
          intro j
          have hstar : star (M j u) = M u j := by
            have := congr_fun (congr_fun hPSD.1 u) j
            simpa [Matrix.conjTranspose_apply] using this
          simp only [S, Matrix.sub_apply, rankOne_apply, z, star_mul, hinv_star, hstar, hd_eq]
          rw [← hsq]
          field_simp [hsqrt_ne]
          ring
        have hS_col : ∀ i, S i u = 0 := by
          intro i
          have := congr_fun (congr_fun hS_PSD.1 i) u
          simp only [Matrix.conjTranspose_apply] at this
          rw [← this, hS_row i, star_zero]
        let S' : Matrix V' V' 𝕜 := S.submatrix Subtype.val Subtype.val
        have hS'_PSD : IsPSD S' := by
          refine ⟨?_, fun x => ?_⟩
          · ext a b
            have := congr_fun (congr_fun hS_PSD.1 a.1) b.1
            simpa [S', Matrix.conjTranspose_apply, Matrix.submatrix_apply] using this
          · let xpad : V → 𝕜 := fun i => if hi : i = u then 0 else x ⟨i, hi⟩
            have hval : star x ⬝ᵥ S'.mulVec x = star xpad ⬝ᵥ S.mulVec xpad := by
              simp only [dotProduct, Matrix.mulVec, S', Matrix.submatrix_apply, Pi.star_apply]
              symm
              rw [← Finset.add_sum_erase _ _ (Finset.mem_univ u)]
              simp only [xpad, ↓reduceDIte, star_zero, zero_mul, zero_add]
              refine Finset.sum_bij (fun i hi => (⟨i, (Finset.mem_erase.mp hi).1⟩ : V'))
                (fun _ _ => Finset.mem_univ _)
                (fun _ _ _ _ h => congr_arg Subtype.val h)
                (fun z _ => ⟨z.1, Finset.mem_erase.mpr ⟨z.2, Finset.mem_univ _⟩, rfl⟩)
                (fun i hi => ?_)
              have hiu : i ≠ u := (Finset.mem_erase.mp hi).1
              simp only [hiu, ↓reduceDIte]
              congr 1
              rw [← Finset.add_sum_erase _ _ (Finset.mem_univ u)]
              simp only [↓reduceDIte, mul_zero, zero_add]
              refine Finset.sum_bij (fun j hj => (⟨j, (Finset.mem_erase.mp hj).1⟩ : V'))
                (fun _ _ => Finset.mem_univ _)
                (fun _ _ _ _ h => congr_arg Subtype.val h)
                (fun z _ => ⟨z.1, Finset.mem_erase.mpr ⟨z.2, Finset.mem_univ _⟩, rfl⟩)
                (fun j hj => by simp [(Finset.mem_erase.mp hj).1])
            rw [hval]
            exact hS_PSD.2 xpad
        have hS'_supp : ∀ a b : V', a ≠ b → S' a b ≠ 0 → s(a, b) ∈ E' := by
          intro a b hab hne
          by_cases hMab : M a.1 b.1 ≠ 0
          · exact hE'_base_sub _ (hmem_E_base a b (hsupp a.1 b.1 (Subtype.coe_ne_coe.mpr hab) hMab))
          · push Not at hMab
            have hrank_ne : rankOne z a.1 b.1 ≠ 0 := by
              intro h0
              apply hne
              change M a.1 b.1 - rankOne z a.1 b.1 = 0
              rw [hMab, h0, sub_zero]
            simp only [rankOne_apply, z, ne_eq, mul_eq_zero, not_or] at hrank_ne
            have ha_ne : M a.1 u ≠ 0 := hrank_ne.1.2
            have hb_ne : M b.1 u ≠ 0 := by
              intro hb0
              exact hrank_ne.2 (by simp [hb0])
            have ha_nbr : a.1 ∈ distinctNeighbors E u :=
              mem_distinctNeighbors.mpr ⟨a.2, by rw [Sym2.eq_swap]; exact hsupp a.1 u a.2 ha_ne⟩
            have hb_nbr : b.1 ∈ distinctNeighbors E u :=
              mem_distinctNeighbors.mpr ⟨b.2, by rw [Sym2.eq_swap]; exact hsupp b.1 u b.2 hb_ne⟩
            exact hE'_fill a b hab ha_nbr hb_nbr
        have hih := ih S' E' hcard' hS'_PSD hconn' hE'_card hS'_supp
        rw [rank_submatrix_ne_of_row_col_zero u hS_row hS_col] at hih
        have hS_fact : HasWidthKFactorization 3 S.rank S := pad_fact hS_row hS_col hih
        have hz_supp : (vecSupport z).card ≤ 3 := by
          have hsub : vecSupport z ⊆ insert u (distinctNeighbors E u) := by
            intro i hi
            rw [mem_vecSupport] at hi
            by_cases hiu : i = u
            · exact Finset.mem_insert.mpr (Or.inl hiu)
            · refine Finset.mem_insert.mpr (Or.inr (mem_distinctNeighbors.mpr ⟨hiu, ?_⟩))
              have hMiu : M i u ≠ 0 := by
                intro h0; exact hi (by simp [z, h0])
              rw [Sym2.eq_swap]
              exact hsupp i u hiu hMiu
          have hc := Finset.card_le_card hsub
          have hcard_ins := Finset.card_insert_le u (distinctNeighbors E u)
          omega
        have hz_fact : HasWidthKFactorization 3 1 (rankOne z) :=
          ⟨fun _ => z, fun _ => hz_supp, by simp⟩
        have hM_eq : M = S + rankOne z := by simp [S]
        have hrank_eq : S.rank + 1 = M.rank := rank_sub_schur_add_one hPSD u hdu
        rw [← hrank_eq, hM_eq]
        exact hasWidthKFactorization_add hS_fact hz_fact

end FactorWidth3
