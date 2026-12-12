import FactorWidth3.Defs

open scoped Matrix BigOperators ComplexOrder

namespace FactorWidth3

variable {𝕜 : Type*} [RCLike 𝕜]

/-! ### Minimal Order-7 (`6 × 6 ⊕ 1 × 1`), 4-Column Counterexample at Width 4 -/

/-- The integer vector `y = (1, 2, 3, 5)`. -/
def yVec : Fin 4 → 𝕜 := ![1, 2, 3, 5]

/-- The `6 × 4` integer matrix `X` whose rows correspond to pairs `0 ≤ i < j < 4`,
    with `(X u)_{ij} = y_j u_i - y_i u_j`. -/
def XMat : Matrix (Fin 6) (Fin 4) 𝕜 :=
  !![2, -1,  0,  0;
     3,  0, -1,  0;
     5,  0,  0, -1;
     0,  3, -2,  0;
     0,  5,  0, -2;
     0,  0,  5, -3]

/-- The `6 × 6` PSD block `A_k4 = X Xᴴ` (rank 3). -/
def A_k4 : Matrix (Fin 6) (Fin 6) 𝕜 := XMat * XMatᴴ

/-- The `1 × 1` PSD block `B_k4 = [39]` (rank 1). -/
def B_k4 : Matrix (Fin 1) (Fin 1) 𝕜 := !![39]

lemma XMat_mul_yVec : XMat.mulVec (yVec : Fin 4 → 𝕜) = 0 := by
  ext i
  fin_cases i <;>
    simp [XMat, yVec, Matrix.mulVec, dotProduct, Fin.sum_univ_four] <;>
    ring

lemma XMat_conjTranspose_mul_XMat :
    (XMat : Matrix (Fin 6) (Fin 4) 𝕜)ᴴ * XMat =
      (39 : 𝕜) • (1 : Matrix (Fin 4) (Fin 4) 𝕜) - rankOne (yVec : Fin 4 → 𝕜) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [XMat, yVec, Matrix.mul_apply, Matrix.conjTranspose_apply, rankOne,
      Fin.sum_univ_six, map_ofNat] <;>
    norm_num

lemma XMat_mul_XMat_conjTranspose_sq :
    (A_k4 : Matrix (Fin 6) (Fin 6) 𝕜) * A_k4 = (39 : 𝕜) • A_k4 := by
  have h1 : (A_k4 : Matrix (Fin 6) (Fin 6) 𝕜) * A_k4 =
      (XMat : Matrix (Fin 6) (Fin 4) 𝕜) * ((XMat : Matrix (Fin 6) (Fin 4) 𝕜)ᴴ * XMat) * XMatᴴ := by
    simp only [A_k4, Matrix.mul_assoc]
  rw [h1, XMat_conjTranspose_mul_XMat]
  have hXy : (XMat : Matrix (Fin 6) (Fin 4) 𝕜) * rankOne (yVec : Fin 4 → 𝕜) = 0 := by
    ext i j
    have hi := congr_fun (XMat_mul_yVec (𝕜 := 𝕜)) i
    simp only [Matrix.mul_apply, rankOne_apply, Matrix.zero_apply]
    simp only [Matrix.mulVec, dotProduct, Pi.zero_apply] at hi
    calc
      ∑ k : Fin 4, (XMat i k : 𝕜) * ((yVec k : 𝕜) * star (yVec j : 𝕜))
          = (∑ k : Fin 4, (XMat i k : 𝕜) * (yVec k : 𝕜)) * star (yVec j : 𝕜) := by
            rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun k _ => by ring
      _ = 0 * star (yVec j : 𝕜) := by rw [hi]
      _ = 0 := zero_mul _
  rw [Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_one, hXy, sub_zero, Matrix.smul_mul]
  rfl

/-- Upper bound: `A_k4 ⊕ B_k4` admits a width-4 factorization of length 4. -/
theorem hasWidth4_directSum_k4 :
    HasWidthKFactorization 4 4 (Matrix.fromBlocks (A_k4 : Matrix (Fin 6) (Fin 6) 𝕜) 0 0 B_k4) := by
  let Z : Fin 4 → (Fin 6 ⊕ Fin 1 → 𝕜) :=
    fun j => Sum.elim (fun i => XMat i j) (fun _ => yVec j)
  refine ⟨Z, fun j => ?_, ?_⟩
  · -- Each column of Z has 3 nonzeros in XMat and 1 in yVec, so support card ≤ 4
    fin_cases j
    · have hsub : vecSupport (Z 0) ⊆ {Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr 0} := by
        intro x hx; rw [mem_vecSupport] at hx
        cases x with
        | inl i => fin_cases i <;> simp [Z, XMat] at hx ⊢
        | inr i => fin_cases i; simp
      exact (Finset.card_le_card hsub).trans (by decide)
    · have hsub : vecSupport (Z 1) ⊆ {Sum.inl 0, Sum.inl 3, Sum.inl 4, Sum.inr 0} := by
        intro x hx; rw [mem_vecSupport] at hx
        cases x with
        | inl i => fin_cases i <;> simp [Z, XMat] at hx ⊢
        | inr i => fin_cases i; simp
      exact (Finset.card_le_card hsub).trans (by decide)
    · have hsub : vecSupport (Z 2) ⊆ {Sum.inl 1, Sum.inl 3, Sum.inl 5, Sum.inr 0} := by
        intro x hx; rw [mem_vecSupport] at hx
        cases x with
        | inl i => fin_cases i <;> simp [Z, XMat] at hx ⊢
        | inr i => fin_cases i; simp
      exact (Finset.card_le_card hsub).trans (by decide)
    · have hsub : vecSupport (Z 3) ⊆ {Sum.inl 2, Sum.inl 4, Sum.inl 5, Sum.inr 0} := by
        intro x hx; rw [mem_vecSupport] at hx
        cases x with
        | inl i => fin_cases i <;> simp [Z, XMat] at hx ⊢
        | inr i => fin_cases i; simp
      exact (Finset.card_le_card hsub).trans (by decide)
  · ext a b
    cases a with
    | inl i =>
      cases b with
      | inl i' =>
        simp [A_k4, Z, Matrix.fromBlocks, Matrix.mul_apply, Matrix.conjTranspose_apply,
          Matrix.sum_apply, rankOne]
      | inr j' =>
        fin_cases j'
        have hi := congr_fun (XMat_mul_yVec (𝕜 := 𝕜)) i
        simp only [Matrix.mulVec, dotProduct, Pi.zero_apply] at hi
        have hst : ∀ k : Fin 4, star (yVec k : 𝕜) = yVec k := by
          intro k; fin_cases k <;> simp [yVec]
        simp only [Matrix.fromBlocks_apply₁₂, Matrix.zero_apply, Matrix.sum_apply,
          rankOne_apply, Z, Sum.elim_inl, Sum.elim_inr]
        simp_rw [hst]
        exact hi.symm
    | inr i =>
      cases b with
      | inl i' =>
        fin_cases i
        have hi := congr_fun (XMat_mul_yVec (𝕜 := 𝕜)) i'
        simp only [Matrix.mulVec, dotProduct, Pi.zero_apply] at hi
        have hstX : ∀ k : Fin 4, star (XMat i' k : 𝕜) = XMat i' k := by
          intro k; fin_cases i' <;> fin_cases k <;> simp [XMat]
        simp only [Matrix.fromBlocks_apply₂₁, Matrix.zero_apply, Matrix.sum_apply,
          rankOne_apply, Z, Sum.elim_inl, Sum.elim_inr]
        simp_rw [hstX, mul_comm (yVec _)]
        exact hi.symm
      | inr j' =>
        fin_cases i; fin_cases j'
        simp [B_k4, Z, yVec, Matrix.sum_apply, rankOne, Fin.sum_univ_four, map_ofNat]
        norm_num

lemma hasWidth4_A_k4_4 : HasWidthKFactorization 4 4 (A_k4 : Matrix (Fin 6) (Fin 6) 𝕜) :=
  hasWidthKFactorization_fromBlocks_left hasWidth4_directSum_k4

lemma hasWidth4_B_k4_1 : HasWidthKFactorization 4 1 (B_k4 : Matrix (Fin 1) (Fin 1) 𝕜) := by
  refine ⟨fun _ _ => (Real.sqrt 39 : 𝕜), fun _ => ?_, ?_⟩
  · exact (Finset.card_le_univ _).trans (by simp)
  · ext i j; fin_cases i; fin_cases j
    simp only [B_k4, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_fin_one,
      Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, rankOne_apply,
      RCLike.star_def, RCLike.conj_ofReal]
    exact_mod_cast (Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 39)).symm

lemma not_hasWidth4_B_k4_0 : ¬ HasWidthKFactorization 4 0 (B_k4 : Matrix (Fin 1) (Fin 1) 𝕜) := by
  rintro ⟨_, _, hsum⟩
  have h := congr_fun (congr_fun hsum 0) 0
  simp [B_k4] at h

/-- Helper: if `Tr(W * Wᴴ) = 0`, then `W = 0`. -/
lemma eq_zero_of_trace_mul_conjTranspose_eq_zero {m n : Type*} [Fintype m] [Fintype n]
    {W : Matrix m n 𝕜} (htr : (W * Wᴴ).trace = 0) : W = 0 := by
  have hsum : ∑ i : m, ∑ j : n, ‖W i j‖ ^ 2 = 0 := by
    have hre := congr_arg RCLike.re htr
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
      map_sum, map_zero] at hre
    rw [← hre]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [mul_comm, RCLike.star_def, RCLike.conj_mul]
    rw [show (‖W i j‖ : 𝕜) ^ 2 = ((‖W i j‖ ^ 2 : ℝ) : 𝕜) by push_cast; rfl, RCLike.ofReal_re]
  ext i j
  have hi : ∑ j' : n, ‖W i j'‖ ^ 2 = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg fun i' _ =>
      Finset.sum_nonneg fun j' _ => sq_nonneg ‖W i' j'‖).mp hsum i (Finset.mem_univ i)
  have hij : ‖W i j‖ ^ 2 = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg fun j' _ => sq_nonneg ‖W i j'‖).mp hi j (Finset.mem_univ j)
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp hij)

/-- The 7 canonical cut directions `w_S` for nonempty `S ⊆ {0, 1, 2}` (indexed by `Fin 7`),
    scaled by 39 so all entries are integers:
    `w_S(i) = y_i * (39 * 1_S(i) - p_S)` where `p = (1, 4, 9, 25)`. -/
def cutDir : Fin 7 → Fin 4 → 𝕜
  | 0 => ![ 38,  -2,  -3,   -5]  -- S = {0}, p_S = 1
  | 1 => ![ -4,  70, -12,  -20]  -- S = {1}, p_S = 4
  | 2 => ![ -9, -18,  90,  -45]  -- S = {2}, p_S = 9
  | 3 => ![ 34,  68, -15,  -25]  -- S = {0,1}, p_S = 5
  | 4 => ![ 29, -20,  87,  -50]  -- S = {0,2}, p_S = 10
  | 5 => ![-13,  52,  78,  -65]  -- S = {1,2}, p_S = 13
  | 6 => ![ 25,  50,  75,  -70]  -- S = {0,1,2}, p_S = 14

/-- None of the 7 × 7 pairs of cut directions are orthogonal (over ℝ or ℂ)! -/
lemma cutDir_dot_ne_zero (a b : Fin 7) :
    star (cutDir a : Fin 4 → 𝕜) ⬝ᵥ (cutDir b : Fin 4 → 𝕜) ≠ 0 := by
  fin_cases a <;> fin_cases b <;>
    simp [cutDir, dotProduct, Fin.sum_univ_four, map_ofNat] <;>
    norm_num

/-- Every nonzero `u ∈ y⊥` with `|supp(X u)| ≤ 4` is a nonzero scalar multiple of one of the 7 `cutDir`s. -/
lemma sparse_in_y_perp_is_cutDir {u : Fin 4 → 𝕜}
    (hu_ne : u ≠ 0)
    (hu_perp : (yVec : Fin 4 → 𝕜) ⬝ᵥ u = 0)
    (hsupp : (vecSupport (XMat.mulVec u)).card ≤ 4) :
    ∃ (idx : Fin 7) (c : 𝕜), c ≠ 0 ∧ u = c • cutDir idx := by
  -- Define normalized ratios q i = u i / y_i
  let q : Fin 4 → 𝕜 := ![u 0, u 1 / 2, u 2 / 3, u 3 / 5]
  have hu0 : u 0 = q 0 := rfl
  have hu1 : u 1 = 2 * q 1 := by simp [q]; ring
  have hu2 : u 2 = 3 * q 2 := by simp [q]; ring
  have hu3 : u 3 = 5 * q 3 := by simp [q]; ring
  have hperp_q : q 0 + 4 * q 1 + 9 * q 2 + 25 * q 3 = 0 := by
    simp only [yVec, dotProduct, Fin.sum_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val] at hu_perp
    rw [hu0, hu1, hu2, hu3] at hu_perp
    linear_combination hu_perp
  -- Since |supp(X u)| ≤ 4 out of 6 rows, there exist two distinct zero rows a ≠ b
  have hzeros_card : 2 ≤ (Finset.univ.filter (fun i : Fin 6 => XMat.mulVec u i = 0)).card := by
    have hcomp : (vecSupport (XMat.mulVec u)).card +
        (Finset.univ.filter (fun i : Fin 6 => XMat.mulVec u i = 0)).card = 6 := by
      have hdisj : Disjoint (vecSupport (XMat.mulVec u))
          (Finset.univ.filter (fun i : Fin 6 => XMat.mulVec u i = 0)) := by
        rw [Finset.disjoint_left]
        intro i h1 h2
        rw [mem_vecSupport] at h1
        exact h1 (Finset.mem_filter.mp h2).2
      have hunion : vecSupport (XMat.mulVec u) ∪
          Finset.univ.filter (fun i : Fin 6 => XMat.mulVec u i = 0) = Finset.univ := by
        ext i; simp [mem_vecSupport, em']
      rw [← Finset.card_union_of_disjoint hdisj, hunion]
      simp
    omega
  obtain ⟨r₁, hr₁, r₂, hr₂, hrne⟩ :=
    Finset.one_lt_card.mp (by omega : 1 < (Finset.univ.filter (fun i : Fin 6 => XMat.mulVec u i = 0)).card)
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr₁ hr₂
  -- Helper: each zero row of X u forces a pair of q's to be equal
  have hrow_eq : ∀ r : Fin 6, XMat.mulVec u r = 0 →
      match r with
      | 0 => q 0 = q 1
      | 1 => q 0 = q 2
      | 2 => q 0 = q 3
      | 3 => q 1 = q 2
      | 4 => q 1 = q 3
      | 5 => q 2 = q 3 := by
    intro r hr
    fin_cases r
    · simp [XMat, Matrix.mulVec, dotProduct, Fin.sum_univ_four, hu0, hu1, hu2, hu3] at hr
      linear_combination (1 / 2 : 𝕜) * hr
    · simp [XMat, Matrix.mulVec, dotProduct, Fin.sum_univ_four, hu0, hu1, hu2, hu3] at hr
      linear_combination (1 / 3 : 𝕜) * hr
    · simp [XMat, Matrix.mulVec, dotProduct, Fin.sum_univ_four, hu0, hu1, hu2, hu3] at hr
      linear_combination (1 / 5 : 𝕜) * hr
    · simp [XMat, Matrix.mulVec, dotProduct, Fin.sum_univ_four, hu0, hu1, hu2, hu3] at hr
      linear_combination (1 / 6 : 𝕜) * hr
    · simp [XMat, Matrix.mulVec, dotProduct, Fin.sum_univ_four, hu0, hu1, hu2, hu3] at hr
      linear_combination (1 / 10 : 𝕜) * hr
    · simp [XMat, Matrix.mulVec, dotProduct, Fin.sum_univ_four, hu0, hu1, hu2, hu3] at hr
      linear_combination (1 / 15 : 𝕜) * hr
  -- Helper to close each of the 7 bipartition cases!
  have hnot_all_eq : ¬ (q 0 = q 3 ∧ q 1 = q 3 ∧ q 2 = q 3) := by
    rintro ⟨h03, h13, h23⟩
    have hq3 : q 3 = 0 := by
      have : (39 : 𝕜) * q 3 = 0 := by linear_combination hperp_q - h03 - 4 * h13 - 9 * h23
      exact (mul_eq_zero.mp this).resolve_left (by norm_num)
    apply hu_ne
    ext i
    fin_cases i
    · change u 0 = 0; rw [hu0, h03, hq3]
    · change u 1 = 0; rw [hu1, h13, hq3, mul_zero]
    · change u 2 = 0; rw [hu2, h23, hq3, mul_zero]
    · change u 3 = 0; rw [hu3, hq3, mul_zero]
  -- Two distinct equalities among 4 elements q 0, q 1, q 2, q 3 force at most 2 distinct values!
  have h0 := hrow_eq r₁ hr₁
  have h1 := hrow_eq r₂ hr₂
  -- Helper for each of the 7 cuts:
  have hcut0 : q 1 = q 3 → q 2 = q 3 → ∃ c : 𝕜, c ≠ 0 ∧ u = c • cutDir 0 := by
    intro h13 h23
    have hne03 : q 0 ≠ q 3 := fun h03 => hnot_all_eq ⟨h03, h13, h23⟩
    have hbal : q 0 + 38 * q 3 = 0 := by linear_combination hperp_q - 4 * h13 - 9 * h23
    refine ⟨(q 0 - q 3) / 39, div_ne_zero (sub_ne_zero.mpr hne03) (by norm_num), ?_⟩
    ext i; fin_cases i <;> simp [cutDir, hu0, hu1, hu2, hu3]
    · linear_combination (1 / 39 : 𝕜) * hbal
    · linear_combination 2 * h13 + (2 / 39 : 𝕜) * hbal
    · linear_combination 3 * h23 + (3 / 39 : 𝕜) * hbal
    · linear_combination (5 / 39 : 𝕜) * hbal
  have hcut1 : q 0 = q 3 → q 2 = q 3 → ∃ c : 𝕜, c ≠ 0 ∧ u = c • cutDir 1 := by
    intro h03 h23
    have hne13 : q 1 ≠ q 3 := fun h13 => hnot_all_eq ⟨h03, h13, h23⟩
    have hbal : 4 * q 1 + 35 * q 3 = 0 := by linear_combination hperp_q - h03 - 9 * h23
    refine ⟨(q 1 - q 3) / 39, div_ne_zero (sub_ne_zero.mpr hne13) (by norm_num), ?_⟩
    ext i; fin_cases i <;> simp [cutDir, hu0, hu1, hu2, hu3]
    · linear_combination h03 + (1 / 39 : 𝕜) * hbal
    · linear_combination (1 / 2 : 𝕜) * ((1 / 39 : 𝕜) * hbal * 4)
    · linear_combination 3 * h23 + (3 / 39 : 𝕜) * hbal
    · linear_combination (5 / 39 : 𝕜) * hbal
  have hcut2 : q 0 = q 3 → q 1 = q 3 → ∃ c : 𝕜, c ≠ 0 ∧ u = c • cutDir 2 := by
    intro h03 h13
    have hne23 : q 2 ≠ q 3 := fun h23 => hnot_all_eq ⟨h03, h13, h23⟩
    have hbal : 9 * q 2 + 30 * q 3 = 0 := by linear_combination hperp_q - h03 - 4 * h13
    refine ⟨(q 2 - q 3) / 39, div_ne_zero (sub_ne_zero.mpr hne23) (by norm_num), ?_⟩
    ext i; fin_cases i <;> simp [cutDir, hu0, hu1, hu2, hu3]
    · linear_combination h03 + (1 / 39 : 𝕜) * hbal
    · linear_combination 2 * h13 + (2 / 39 : 𝕜) * hbal
    · linear_combination (3 / 39 : 𝕜) * hbal
    · linear_combination (5 / 39 : 𝕜) * hbal
  have hcut3 : q 0 = q 1 → q 2 = q 3 → ∃ c : 𝕜, c ≠ 0 ∧ u = c • cutDir 3 := by
    intro h01 h23
    have hne13 : q 1 ≠ q 3 := fun h13 => hnot_all_eq ⟨h01.trans h13, h13, h23⟩
    have hbal : 5 * q 1 + 34 * q 3 = 0 := by linear_combination hperp_q - h01 - 9 * h23
    refine ⟨(q 1 - q 3) / 39, div_ne_zero (sub_ne_zero.mpr hne13) (by norm_num), ?_⟩
    ext i; fin_cases i <;> simp [cutDir, hu0, hu1, hu2, hu3]
    · linear_combination h01 + (1 / 39 : 𝕜) * hbal
    · linear_combination (2 / 39 : 𝕜) * hbal
    · linear_combination 3 * h23 + (3 / 39 : 𝕜) * hbal
    · linear_combination (5 / 39 : 𝕜) * hbal
  have hcut4 : q 0 = q 2 → q 1 = q 3 → ∃ c : 𝕜, c ≠ 0 ∧ u = c • cutDir 4 := by
    intro h02 h13
    have hne23 : q 2 ≠ q 3 := fun h23 => hnot_all_eq ⟨h02.trans h23, h13, h23⟩
    have hbal : 10 * q 2 + 29 * q 3 = 0 := by linear_combination hperp_q - h02 - 4 * h13
    refine ⟨(q 2 - q 3) / 39, div_ne_zero (sub_ne_zero.mpr hne23) (by norm_num), ?_⟩
    ext i; fin_cases i <;> simp [cutDir, hu0, hu1, hu2, hu3]
    · linear_combination h02 + (1 / 39 : 𝕜) * hbal
    · linear_combination 2 * h13 + (2 / 39 : 𝕜) * hbal
    · linear_combination (3 / 39 : 𝕜) * hbal
    · linear_combination (5 / 39 : 𝕜) * hbal
  have hcut5 : q 1 = q 2 → q 0 = q 3 → ∃ c : 𝕜, c ≠ 0 ∧ u = c • cutDir 5 := by
    intro h12 h03
    have hne23 : q 2 ≠ q 3 := fun h23 => hnot_all_eq ⟨h03, h12.trans h23, h23⟩
    have hbal : 13 * q 2 + 26 * q 3 = 0 := by linear_combination hperp_q - h03 - 4 * h12
    refine ⟨(q 2 - q 3) / 39, div_ne_zero (sub_ne_zero.mpr hne23) (by norm_num), ?_⟩
    ext i; fin_cases i <;> simp [cutDir, hu0, hu1, hu2, hu3]
    · linear_combination h03 + (1 / 39 : 𝕜) * hbal
    · linear_combination 2 * h12 + (2 / 39 : 𝕜) * hbal
    · linear_combination (3 / 39 : 𝕜) * hbal
    · linear_combination (5 / 39 : 𝕜) * hbal
  have hcut6 : q 0 = q 1 → q 1 = q 2 → ∃ c : 𝕜, c ≠ 0 ∧ u = c • cutDir 6 := by
    intro h01 h12
    have hne23 : q 2 ≠ q 3 := fun h23 => hnot_all_eq ⟨h01.trans (h12.trans h23), h12.trans h23, h23⟩
    have hbal : 14 * q 2 + 25 * q 3 = 0 := by linear_combination hperp_q - h01 - 5 * h12
    refine ⟨(q 2 - q 3) / 39, div_ne_zero (sub_ne_zero.mpr hne23) (by norm_num), ?_⟩
    ext i; fin_cases i <;> simp [cutDir, hu0, hu1, hu2, hu3]
    · linear_combination h01 + h12 + (1 / 39 : 𝕜) * hbal
    · linear_combination 2 * h12 + (2 / 39 : 𝕜) * hbal
    · linear_combination (3 / 39 : 𝕜) * hbal
    · linear_combination (5 / 39 : 𝕜) * hbal
  fin_cases r₁ <;> fin_cases r₂ <;> simp only [] at hrne h0 h1
  · exact absurd rfl hrne
  · rcases hcut6 h0 (h0.symm.trans h1) with ⟨c, hc, hu⟩; exact ⟨6, c, hc, hu⟩
  · rcases hcut2 h1 (h0.symm.trans h1) with ⟨c, hc, hu⟩; exact ⟨2, c, hc, hu⟩
  · rcases hcut6 h0 h1 with ⟨c, hc, hu⟩; exact ⟨6, c, hc, hu⟩
  · rcases hcut2 (h0.trans h1) h1 with ⟨c, hc, hu⟩; exact ⟨2, c, hc, hu⟩
  · rcases hcut3 h0 h1 with ⟨c, hc, hu⟩; exact ⟨3, c, hc, hu⟩
  · rcases hcut6 h1 (h1.symm.trans h0) with ⟨c, hc, hu⟩; exact ⟨6, c, hc, hu⟩
  · exact absurd rfl hrne
  · rcases hcut1 h1 (h0.symm.trans h1) with ⟨c, hc, hu⟩; exact ⟨1, c, hc, hu⟩
  · rcases hcut6 (h0.trans h1.symm) h1 with ⟨c, hc, hu⟩; exact ⟨6, c, hc, hu⟩
  · rcases hcut4 h0 h1 with ⟨c, hc, hu⟩; exact ⟨4, c, hc, hu⟩
  · rcases hcut1 (h0.trans h1) h1 with ⟨c, hc, hu⟩; exact ⟨1, c, hc, hu⟩
  · rcases hcut2 h0 (h1.symm.trans h0) with ⟨c, hc, hu⟩; exact ⟨2, c, hc, hu⟩
  · rcases hcut1 h0 (h1.symm.trans h0) with ⟨c, hc, hu⟩; exact ⟨1, c, hc, hu⟩
  · exact absurd rfl hrne
  · rcases hcut5 h1 h0 with ⟨c, hc, hu⟩; exact ⟨5, c, hc, hu⟩
  · rcases hcut2 h0 h1 with ⟨c, hc, hu⟩; exact ⟨2, c, hc, hu⟩
  · rcases hcut1 h0 h1 with ⟨c, hc, hu⟩; exact ⟨1, c, hc, hu⟩
  · rcases hcut6 h1 h0 with ⟨c, hc, hu⟩; exact ⟨6, c, hc, hu⟩
  · rcases hcut6 (h1.trans h0.symm) h0 with ⟨c, hc, hu⟩; exact ⟨6, c, hc, hu⟩
  · rcases hcut5 h0 h1 with ⟨c, hc, hu⟩; exact ⟨5, c, hc, hu⟩
  · exact absurd rfl hrne
  · rcases hcut0 h1 (h0.symm.trans h1) with ⟨c, hc, hu⟩; exact ⟨0, c, hc, hu⟩
  · rcases hcut0 (h0.trans h1) h1 with ⟨c, hc, hu⟩; exact ⟨0, c, hc, hu⟩
  · rcases hcut2 (h1.trans h0) h0 with ⟨c, hc, hu⟩; exact ⟨2, c, hc, hu⟩
  · rcases hcut4 h1 h0 with ⟨c, hc, hu⟩; exact ⟨4, c, hc, hu⟩
  · rcases hcut2 h1 h0 with ⟨c, hc, hu⟩; exact ⟨2, c, hc, hu⟩
  · rcases hcut0 h0 (h1.symm.trans h0) with ⟨c, hc, hu⟩; exact ⟨0, c, hc, hu⟩
  · exact absurd rfl hrne
  · rcases hcut0 h0 h1 with ⟨c, hc, hu⟩; exact ⟨0, c, hc, hu⟩
  · rcases hcut3 h1 h0 with ⟨c, hc, hu⟩; exact ⟨3, c, hc, hu⟩
  · rcases hcut1 (h1.trans h0) h0 with ⟨c, hc, hu⟩; exact ⟨1, c, hc, hu⟩
  · rcases hcut1 h1 h0 with ⟨c, hc, hu⟩; exact ⟨1, c, hc, hu⟩
  · rcases hcut0 (h1.trans h0) h0 with ⟨c, hc, hu⟩; exact ⟨0, c, hc, hu⟩
  · rcases hcut0 h1 h0 with ⟨c, hc, hu⟩; exact ⟨0, c, hc, hu⟩
  · exact absurd rfl hrne

/-- **Lower bound:** `A_k4` has NO width-4 factorization of length `≤ 3` over `ℝ` or `ℂ`. -/
theorem not_hasWidth4_A_k4_le_3 {m : ℕ} (hm : m ≤ 3) :
    ¬ HasWidthKFactorization 4 m (A_k4 : Matrix (Fin 6) (Fin 6) 𝕜) := by
  intro h
  have h3 : HasWidthKFactorization 4 3 (A_k4 : Matrix (Fin 6) (Fin 6) 𝕜) :=
    hasWidthKFactorization_le_length hm h
  rcases h3 with ⟨v, hv_supp, hsum⟩
  let V : Matrix (Fin 6) (Fin 3) 𝕜 := Matrix.of fun i j => v j i
  have hVV : V * Vᴴ = (A_k4 : Matrix (Fin 6) (Fin 6) 𝕜) := by
    rw [hsum]
    ext i j
    simp [V, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.sum_apply, rankOne]
  let U : Matrix (Fin 4) (Fin 3) 𝕜 := (39 : 𝕜)⁻¹ • ((XMat : Matrix (Fin 6) (Fin 4) 𝕜)ᴴ * V)
  -- 1. Prove XMat * U = V using (I - (1/39) A_k4) * V = 0
  have hXU : (XMat : Matrix (Fin 6) (Fin 4) 𝕜) * U = V := by
    let P : Matrix (Fin 6) (Fin 6) 𝕜 := 1 - (39 : 𝕜)⁻¹ • A_k4
    have hPA : P * A_k4 = 0 := by
      simp only [P, Matrix.sub_mul, Matrix.one_mul, Matrix.smul_mul, XMat_mul_XMat_conjTranspose_sq]
      have h39 : (39 : 𝕜)⁻¹ * (39 : 𝕜) = 1 := inv_mul_cancel₀ (by norm_num)
      rw [smul_smul, h39, one_smul, sub_self]
    have hPV_tr : ((P * V) * (P * V)ᴴ).trace = 0 := by
      have h1 : (P * V) * (P * V)ᴴ = P * (V * Vᴴ) * Pᴴ := by
        simp [Matrix.conjTranspose_mul, Matrix.mul_assoc]
      rw [h1, hVV, hPA, Matrix.zero_mul, Matrix.trace_zero]
    have hPV : P * V = 0 := eq_zero_of_trace_mul_conjTranspose_eq_zero hPV_tr
    have hXU_eq : (XMat : Matrix (Fin 6) (Fin 4) 𝕜) * U = (39 : 𝕜)⁻¹ • (A_k4 * V) := by
      simp only [U, A_k4, Matrix.mul_smul, Matrix.mul_assoc]
    rw [hXU_eq]
    have hsub : V - (39 : 𝕜)⁻¹ • (A_k4 * V) = 0 := by
      simpa [P, Matrix.sub_mul, Matrix.one_mul, Matrix.smul_mul] using hPV
    exact (sub_eq_zero.mp hsub).symm
  -- 2. Prove U * Uᴴ = I_4 - (1/39) y yᴴ
  have hUUh : U * Uᴴ = (1 : Matrix (Fin 4) (Fin 4) 𝕜) - (39 : 𝕜)⁻¹ • rankOne (yVec : Fin 4 → 𝕜) := by
    have hinv_star : star ((39 : 𝕜)⁻¹) = (39 : 𝕜)⁻¹ := by
      rw [star_inv₀, RCLike.star_def, map_ofNat]
    have h1 : U * Uᴴ = ((39 : 𝕜)⁻¹ * (39 : 𝕜)⁻¹) • (XMatᴴ * (V * Vᴴ) * XMat) := by
      simp only [U, Matrix.conjTranspose_smul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
        Matrix.smul_mul, Matrix.mul_smul, hinv_star, smul_smul, Matrix.mul_assoc]
    rw [h1, hVV, show (XMat : Matrix (Fin 6) (Fin 4) 𝕜)ᴴ * A_k4 * XMat =
        (XMatᴴ * XMat) * (XMatᴴ * XMat) by
      simp only [A_k4, Matrix.mul_assoc]]
    rw [XMat_conjTranspose_mul_XMat]
    have hyy_sq : rankOne (yVec : Fin 4 → 𝕜) * rankOne (yVec : Fin 4 → 𝕜) =
        (39 : 𝕜) • rankOne (yVec : Fin 4 → 𝕜) := by
      ext i j
      simp only [Matrix.mul_apply, rankOne_apply, Matrix.smul_apply, smul_eq_mul,
        Fin.sum_univ_four, yVec]
      fin_cases i <;> fin_cases j <;> simp <;> norm_num
    simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.one_mul, Matrix.mul_one, hyy_sq]
    ext i j
    simp only [Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul]
    have h39 : (39 : 𝕜) ≠ 0 := by norm_num
    field_simp [h39]
    ring
  -- 3. Prove Uᴴ * U = I_3 via Tr((Uᴴ U - I_3)(Uᴴ U - I_3)ᴴ) = 0
  have hUhU : Uᴴ * U = 1 := by
    let W : Matrix (Fin 3) (Fin 3) 𝕜 := Uᴴ * U - 1
    have hUUh_sq : (U * Uᴴ) * (U * Uᴴ) = U * Uᴴ := by
      rw [hUUh]
      have hyy_sq : rankOne (yVec : Fin 4 → 𝕜) * rankOne (yVec : Fin 4 → 𝕜) =
          (39 : 𝕜) • rankOne (yVec : Fin 4 → 𝕜) := by
        ext i j
        simp only [Matrix.mul_apply, rankOne_apply, Matrix.smul_apply, smul_eq_mul,
          Fin.sum_univ_four, yVec]
        fin_cases i <;> fin_cases j <;> simp <;> norm_num
      simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one,
        Matrix.smul_mul, Matrix.mul_smul, hyy_sq]
      ext i j
      simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
      have h39 : (39 : 𝕜) ≠ 0 := by norm_num
      field_simp [h39]
      ring
    have htr_UUh : (U * Uᴴ).trace = 3 := by
      rw [hUUh]
      simp [Matrix.trace, Matrix.diag_apply, rankOne, yVec, Fin.sum_univ_four, map_ofNat]
      norm_num
    have hW_herm : Wᴴ = W := by
      simp [W, Matrix.conjTranspose_sub, Matrix.conjTranspose_mul, Matrix.conjTranspose_one]
    have htr_W : (W * Wᴴ).trace = 0 := by
      rw [hW_herm]
      have hWsq : W * W = Uᴴ * (U * Uᴴ) * U - (2 : 𝕜) • (Uᴴ * U) + 1 := by
        simp only [W, Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one,
          Matrix.mul_assoc, two_smul]
        abel
      rw [hWsq, Matrix.trace_add, Matrix.trace_sub, Matrix.trace_smul]
      have htr1 : (Uᴴ * (U * Uᴴ) * U).trace = 3 := by
        calc
          (Uᴴ * (U * Uᴴ) * U).trace = ((U * Uᴴ) * (U * Uᴴ)).trace := by
            rw [Matrix.mul_assoc, Matrix.trace_mul_comm]
            simp only [Matrix.mul_assoc]
          _ = (U * Uᴴ).trace := by rw [hUUh_sq]
          _ = 3 := htr_UUh
      have htr2 : (Uᴴ * U).trace = 3 := by
        rw [Matrix.trace_mul_comm, htr_UUh]
      have htr3 : (1 : Matrix (Fin 3) (Fin 3) 𝕜).trace = 3 := by
        simp [Matrix.trace]
      rw [htr1, htr2, htr3]
      simp only [smul_eq_mul]
      norm_num
    exact sub_eq_zero.mp (eq_zero_of_trace_mul_conjTranspose_eq_zero htr_W)
  -- 4. Extract columns u₀, u₁ of U: both are nonzero, in y⊥, satisfy |supp(X u_j)| ≤ 4, and orthogonal!
  let u₀ : Fin 4 → 𝕜 := fun i => U i 0
  let u₁ : Fin 4 → 𝕜 := fun i => U i 1
  have hu_perp : ∀ j : Fin 3, (yVec : Fin 4 → 𝕜) ⬝ᵥ (fun i => U i j) = 0 := by
    intro j
    have hcol : ∀ k : Fin 6, (∑ i : Fin 4, (yVec i : 𝕜) * (XMat : Matrix (Fin 6) (Fin 4) 𝕜)ᴴ i k) = 0 := by
      intro k
      have hk := congr_fun (XMat_mul_yVec (𝕜 := 𝕜)) k
      simp only [Matrix.mulVec, dotProduct, Pi.zero_apply] at hk
      have hstX : ∀ i : Fin 4, star (XMat k i : 𝕜) = XMat k i := by
        intro i; fin_cases k <;> fin_cases i <;> simp [XMat]
      simp only [Matrix.conjTranspose_apply]
      simp_rw [hstX, mul_comm (yVec _)]
      exact hk
    simp only [U, Matrix.smul_apply, Matrix.mul_apply, smul_eq_mul, dotProduct]
    have hswap : ∑ i : Fin 4, (yVec i : 𝕜) * ((39 : 𝕜)⁻¹ * ∑ k : Fin 6, (XMat : Matrix (Fin 6) (Fin 4) 𝕜)ᴴ i k * V k j) =
        (39 : 𝕜)⁻¹ * ∑ k : Fin 6, (∑ i : Fin 4, (yVec i : 𝕜) * (XMat : Matrix (Fin 6) (Fin 4) 𝕜)ᴴ i k) * V k j := by
      calc
        ∑ i : Fin 4, (yVec i : 𝕜) * ((39 : 𝕜)⁻¹ * ∑ k : Fin 6, (XMat : Matrix (Fin 6) (Fin 4) 𝕜)ᴴ i k * V k j)
            = ∑ i : Fin 4, ∑ k : Fin 6, (39 : 𝕜)⁻¹ * ((yVec i : 𝕜) * (XMat : Matrix (Fin 6) (Fin 4) 𝕜)ᴴ i k * V k j) := by
              refine Finset.sum_congr rfl fun i _ => ?_
              rw [Finset.mul_sum, Finset.mul_sum]
              refine Finset.sum_congr rfl fun k _ => by ring
        _ = ∑ k : Fin 6, ∑ i : Fin 4, (39 : 𝕜)⁻¹ * ((yVec i : 𝕜) * (XMat : Matrix (Fin 6) (Fin 4) 𝕜)ᴴ i k * V k j) :=
              Finset.sum_comm
        _ = (39 : 𝕜)⁻¹ * ∑ k : Fin 6, (∑ i : Fin 4, (yVec i : 𝕜) * (XMat : Matrix (Fin 6) (Fin 4) 𝕜)ᴴ i k) * V k j := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun k _ => ?_
              rw [Finset.sum_mul, Finset.mul_sum]
    rw [hswap]
    have h0 : ∑ k : Fin 6, (∑ i : Fin 4, (yVec i : 𝕜) * (XMat : Matrix (Fin 6) (Fin 4) 𝕜)ᴴ i k) * V k j = 0 :=
      Finset.sum_eq_zero fun k _ => by rw [hcol k, zero_mul]
    rw [h0, mul_zero]
  have hXu : ∀ j : Fin 3, XMat.mulVec (fun i => U i j) = v j := by
    intro j; ext i
    have := congr_fun (congr_fun hXU i) j
    simpa [V, Matrix.mul_apply, Matrix.mulVec, dotProduct] using this
  have hu0_ne : u₀ ≠ 0 := by
    intro h0
    have h1 := congr_fun (congr_fun hUhU 0) 0
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply_eq] at h1
    have hzero : ∑ k : Fin 4, star (U k 0) * U k 0 = 0 :=
      Finset.sum_eq_zero fun k _ => by have := congr_fun h0 k; simp [u₀] at this; simp [this]
    rw [hzero] at h1
    exact zero_ne_one h1
  have hu1_ne : u₁ ≠ 0 := by
    intro h0
    have h1 := congr_fun (congr_fun hUhU 1) 1
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply_eq] at h1
    have hzero : ∑ k : Fin 4, star (U k 1) * U k 1 = 0 :=
      Finset.sum_eq_zero fun k _ => by have := congr_fun h0 k; simp [u₁] at this; simp [this]
    rw [hzero] at h1
    exact zero_ne_one h1
  have hu01_orth : star u₀ ⬝ᵥ u₁ = 0 := by
    have h01 := congr_fun (congr_fun hUhU 0) 1
    simpa [u₀, u₁, dotProduct, Matrix.mul_apply, Matrix.conjTranspose_apply] using h01
  obtain ⟨idx₀, c₀, hc₀, hu0_eq⟩ :=
    sparse_in_y_perp_is_cutDir hu0_ne (hu_perp 0) (by rw [hXu 0]; exact hv_supp 0)
  obtain ⟨idx₁, c₁, hc₁, hu1_eq⟩ :=
    sparse_in_y_perp_is_cutDir hu1_ne (hu_perp 1) (by rw [hXu 1]; exact hv_supp 1)
  have hprod0 : star c₀ * c₁ * (star (cutDir idx₀ : Fin 4 → 𝕜) ⬝ᵥ cutDir idx₁) = 0 := by
    have hdot : star u₀ ⬝ᵥ u₁ = star c₀ * c₁ * (star (cutDir idx₀ : Fin 4 → 𝕜) ⬝ᵥ cutDir idx₁) := by
      rw [hu0_eq, hu1_eq]
      simp only [dotProduct, Pi.star_apply, Pi.smul_apply, smul_eq_mul, star_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => by ring
    rw [← hdot, hu01_orth]
  have hsc_ne : star c₀ * c₁ ≠ 0 := mul_ne_zero (star_ne_zero.mpr hc₀) hc₁
  exact cutDir_dot_ne_zero idx₀ idx₁ ((mul_eq_zero.mp hprod0).resolve_left hsc_ne)

/-- **Theorem 2 (Sharp Threshold at `k = 4`, Order 7 = `6 + 1`, Over Both `ℝ` and `ℂ`).**
    Direct-sum additivity fails at `k = 4` already for a `6 × 6` block paired with a `1 × 1` scalar:
    `frank_4(A_k4 ⊕ B_k4) = 4 < 5 = frank_4(A_k4) + frank_4(B_k4)`. -/
theorem frank4_directSum_counterexample :
    frank 4 (Matrix.fromBlocks (A_k4 : Matrix (Fin 6) (Fin 6) 𝕜) 0 0 B_k4) <
      frank 4 (A_k4 : Matrix (Fin 6) (Fin 6) 𝕜) + frank 4 (B_k4 : Matrix (Fin 1) (Fin 1) 𝕜) := by
  have hAB_le : frank 4 (Matrix.fromBlocks (A_k4 : Matrix (Fin 6) (Fin 6) 𝕜) 0 0 B_k4) ≤ 4 :=
    sInf_le ⟨4, rfl, hasWidth4_directSum_k4⟩
  have hA_ge : (4 : ℕ∞) ≤ frank 4 (A_k4 : Matrix (Fin 6) (Fin 6) 𝕜) := by
    refine le_sInf fun n hn => ?_
    rcases hn with ⟨m, rfl, hm⟩
    by_contra hlt
    have hm3 : m ≤ 3 := by
      have : m < 4 := by exact_mod_cast not_le.mp hlt
      omega
    exact not_hasWidth4_A_k4_le_3 hm3 hm
  have hB_ge : (1 : ℕ∞) ≤ frank 4 (B_k4 : Matrix (Fin 1) (Fin 1) 𝕜) := by
    refine le_sInf fun n hn => ?_
    rcases hn with ⟨m, rfl, hm⟩
    by_contra hlt
    have hm0 : m = 0 := by
      have : m < 1 := by exact_mod_cast not_le.mp hlt
      omega
    subst hm0
    exact not_hasWidth4_B_k4_0 hm
  have hsum_ge : (5 : ℕ∞) ≤ frank 4 (A_k4 : Matrix (Fin 6) (Fin 6) 𝕜) +
      frank 4 (B_k4 : Matrix (Fin 1) (Fin 1) 𝕜) := by
    calc
      (5 : ℕ∞) = (4 : ℕ∞) + 1 := by norm_num
      _ ≤ frank 4 A_k4 + frank 4 B_k4 := add_le_add hA_ge hB_ge
  have h45 : (4 : ℕ∞) < 5 := by norm_num
  exact lt_of_le_of_lt hAB_le (lt_of_lt_of_le h45 hsum_ge)

/-- Exact values for the minimal width-4 counterexample: `4` vs `4 + 1 = 5`. -/
theorem frank4_directSum_counterexample_exact :
    frank 4 (Matrix.fromBlocks (A_k4 : Matrix (Fin 6) (Fin 6) 𝕜) 0 0 B_k4) = 4 ∧
    frank 4 (A_k4 : Matrix (Fin 6) (Fin 6) 𝕜) = 4 ∧
    frank 4 (B_k4 : Matrix (Fin 1) (Fin 1) 𝕜) = 1 := by
  have hA_eq : frank 4 (A_k4 : Matrix (Fin 6) (Fin 6) 𝕜) = 4 := by
    apply le_antisymm
    · exact sInf_le ⟨4, rfl, hasWidth4_A_k4_4⟩
    refine le_sInf fun n hn => ?_
    rcases hn with ⟨m, rfl, hm⟩
    by_contra hlt
    have hm3 : m ≤ 3 := by
      have : m < 4 := by exact_mod_cast not_le.mp hlt
      omega
    exact not_hasWidth4_A_k4_le_3 hm3 hm
  have hB_eq : frank 4 (B_k4 : Matrix (Fin 1) (Fin 1) 𝕜) = 1 := by
    apply le_antisymm
    · exact sInf_le ⟨1, rfl, hasWidth4_B_k4_1⟩
    refine le_sInf fun n hn => ?_
    rcases hn with ⟨m, rfl, hm⟩
    by_contra hlt
    have hm0 : m = 0 := by
      have : m < 1 := by exact_mod_cast not_le.mp hlt
      omega
    subst hm0
    exact not_hasWidth4_B_k4_0 hm
  have hAB_eq : frank 4 (Matrix.fromBlocks (A_k4 : Matrix (Fin 6) (Fin 6) 𝕜) 0 0 B_k4) = 4 := by
    apply le_antisymm
    · exact sInf_le ⟨4, rfl, hasWidth4_directSum_k4⟩
    refine le_sInf fun n hn => ?_
    rcases hn with ⟨m, rfl, hm⟩
    by_contra hlt
    have hm3 : m ≤ 3 := by
      have : m < 4 := by exact_mod_cast not_le.mp hlt
      omega
    exact not_hasWidth4_A_k4_le_3 hm3 (hasWidthKFactorization_fromBlocks_left hm)
  exact ⟨hAB_eq, hA_eq, hB_eq⟩

/-- `A_k4` is genuinely positive semidefinite in Mathlib's `Matrix.PosSemidef` over `ℝ`. -/
theorem A_k4_posSemidef_real : (A_k4 : Matrix (Fin 6) (Fin 6) ℝ).PosSemidef :=
  (isPSD_iff_posSemidef_real _).mp (hasWidthKFactorization_isPSD hasWidth4_A_k4_4)

/-- `A_k4` is genuinely positive semidefinite in Mathlib's `Matrix.PosSemidef` over `ℂ`. -/
theorem A_k4_posSemidef_complex : (A_k4 : Matrix (Fin 6) (Fin 6) ℂ).PosSemidef :=
  (isPSD_iff_posSemidef_complex _).mp (hasWidthKFactorization_isPSD hasWidth4_A_k4_4)

/-- `B_k4 = !![39]` is genuinely positive semidefinite in Mathlib's `Matrix.PosSemidef` over `ℝ`. -/
theorem B_k4_posSemidef_real : (B_k4 : Matrix (Fin 1) (Fin 1) ℝ).PosSemidef :=
  (isPSD_iff_posSemidef_real _).mp (hasWidthKFactorization_isPSD hasWidth4_B_k4_1)

/-- `B_k4 = !![39]` is genuinely positive semidefinite in Mathlib's `Matrix.PosSemidef` over `ℂ`. -/
theorem B_k4_posSemidef_complex : (B_k4 : Matrix (Fin 1) (Fin 1) ℂ).PosSemidef :=
  (isPSD_iff_posSemidef_complex _).mp (hasWidthKFactorization_isPSD hasWidth4_B_k4_1)

/-- Explicit real instantiation of the minimal order-7 (`6 + 1`) width-4 counterexample. -/
theorem frank4_directSum_counterexample_exact_real :
    frank 4 (Matrix.fromBlocks (A_k4 : Matrix (Fin 6) (Fin 6) ℝ) 0 0 B_k4) = 4 ∧
    frank 4 (A_k4 : Matrix (Fin 6) (Fin 6) ℝ) = 4 ∧
    frank 4 (B_k4 : Matrix (Fin 1) (Fin 1) ℝ) = 1 :=
  frank4_directSum_counterexample_exact

/-- Explicit complex instantiation of the minimal order-7 (`6 + 1`) width-4 counterexample. -/
theorem frank4_directSum_counterexample_exact_complex :
    frank 4 (Matrix.fromBlocks (A_k4 : Matrix (Fin 6) (Fin 6) ℂ) 0 0 B_k4) = 4 ∧
    frank 4 (A_k4 : Matrix (Fin 6) (Fin 6) ℂ) = 4 ∧
    frank 4 (B_k4 : Matrix (Fin 1) (Fin 1) ℂ) = 1 :=
  frank4_directSum_counterexample_exact

/-- Explicit rank of `A_k4`: `rank(A_k4) = 3` over both `ℝ` and `ℂ`. -/
theorem A_k4_rank : (A_k4 : Matrix (Fin 6) (Fin 6) 𝕜).rank = 3 := by
  have hle : (A_k4 : Matrix (Fin 6) (Fin 6) 𝕜).rank ≤ 3 := by
    -- XMat annihilates yVec ≠ 0, so its kernel has dimension ≥ 1, hence rank XMat ≤ 3
    have hX_le : (XMat : Matrix (Fin 6) (Fin 4) 𝕜).rank ≤ 3 := by
      have hrn := LinearMap.finrank_range_add_finrank_ker
        (Matrix.toLin' (XMat : Matrix (Fin 6) (Fin 4) 𝕜))
      have hker_pos : 1 ≤ Module.finrank 𝕜 (LinearMap.ker (Matrix.toLin' (XMat : Matrix (Fin 6) (Fin 4) 𝕜))) := by
        have hy_mem : (yVec : Fin 4 → 𝕜) ∈ LinearMap.ker (Matrix.toLin' (XMat : Matrix (Fin 6) (Fin 4) 𝕜)) := by
          rw [LinearMap.mem_ker, Matrix.toLin'_apply]
          exact XMat_mul_yVec
        have hy_ne : (yVec : Fin 4 → 𝕜) ≠ 0 := fun h0 => by
          have := congr_fun h0 0; simp [yVec] at this
        have hspan : Submodule.span 𝕜 ({(yVec : Fin 4 → 𝕜)} : Set (Fin 4 → 𝕜)) ≤
            LinearMap.ker (Matrix.toLin' (XMat : Matrix (Fin 6) (Fin 4) 𝕜)) :=
          Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hy_mem)
        have h1 : Module.finrank 𝕜 (Submodule.span 𝕜 ({(yVec : Fin 4 → 𝕜)} : Set (Fin 4 → 𝕜))) = 1 :=
          finrank_span_singleton hy_ne
        have hle' := Submodule.finrank_mono hspan
        omega
      have hdom : Module.finrank 𝕜 (Fin 4 → 𝕜) = 4 := by simp
      rw [hdom] at hrn
      change Module.finrank 𝕜 (LinearMap.range (Matrix.toLin' (XMat : Matrix (Fin 6) (Fin 4) 𝕜))) ≤ 3
      omega
    exact (Matrix.rank_mul_le_left (XMat : Matrix (Fin 6) (Fin 4) 𝕜) XMatᴴ).trans hX_le
  have hge : 3 ≤ (A_k4 : Matrix (Fin 6) (Fin 6) 𝕜).rank := by
    -- The leading 3×3 principal submatrix of A_k4 has determinant 39 ≠ 0
    let emb : Fin 3 → Fin 6 := fun i => ⟨i.1, by omega⟩
    let S : Matrix (Fin 3) (Fin 3) 𝕜 := (A_k4 : Matrix (Fin 6) (Fin 6) 𝕜).submatrix emb emb
    have hdet : S.det = 39 := by
      rw [Matrix.det_fin_three]
      simp only [S, Matrix.submatrix_apply, emb, A_k4, Matrix.mul_apply, Matrix.conjTranspose_apply,
        Fin.sum_univ_four, XMat, Matrix.of_apply]
      norm_num
    have hS_rank : S.rank = 3 := by
      have hdet_ne : S.det ≠ 0 := by rw [hdet]; norm_num
      have hunit : IsUnit S.det := isUnit_iff_ne_zero.mpr hdet_ne
      have hfull : S.rank = Fintype.card (Fin 3) :=
        Matrix.rank_of_isUnit S ((Matrix.isUnit_iff_isUnit_det S).mpr hunit)
      simpa using hfull
    have hsub_le : S.rank ≤ (A_k4 : Matrix (Fin 6) (Fin 6) 𝕜).rank := by
      let P : Matrix (Fin 3) (Fin 6) 𝕜 := Matrix.of fun i j => if j = emb i then 1 else 0
      have hSP : S = P * (A_k4 : Matrix (Fin 6) (Fin 6) 𝕜) * Pᵀ := by
        ext i j
        simp [S, P, Matrix.mul_apply]
      rw [hSP]
      calc
        (P * (A_k4 : Matrix (Fin 6) (Fin 6) 𝕜) * Pᵀ).rank
            ≤ (P * (A_k4 : Matrix (Fin 6) (Fin 6) 𝕜)).rank := Matrix.rank_mul_le_left _ _
        _ ≤ (A_k4 : Matrix (Fin 6) (Fin 6) 𝕜).rank := Matrix.rank_mul_le_right _ _
    omega
  omega

/-- Direct elementary certificate that `A_k4` has factor width strictly greater than `2`:
    every width-2 PSD matrix `M` satisfies `∑_i M_{ii} x_i^2 - ∑_{i≠j} |M_{ij}| x_i x_j ≥ 0`
    for nonnegative `x`, whereas at `x = (2, 1, 1, 0, 0, 0)` this quantity equals `-38 < 0`. -/
lemma comparison_quad_nonneg_of_width2 {ι : Type*} [Fintype ι] [DecidableEq ι]
    {m : ℕ} {M : Matrix ι ι 𝕜} (hfact : HasWidthKFactorization 2 m M)
    (x : ι → ℝ) (hx : ∀ i, 0 ≤ x i) :
    0 ≤ ∑ i : ι, RCLike.re (M i i) * (x i) ^ 2 -
        ∑ i : ι, ∑ j ∈ Finset.univ.erase i, ‖M i j‖ * x i * x j := by
  rcases hfact with ⟨v, hv, rfl⟩
  -- For a single vector w with |supp w| ≤ 2, ∑ |w_i|^2 x_i^2 - ∑_{i≠j} |w_i||w_j| x_i x_j ≥ 0
  have hsingle : ∀ (w : ι → 𝕜), (vecSupport w).card ≤ 2 →
      0 ≤ ∑ i : ι, ‖w i‖ ^ 2 * (x i) ^ 2 -
          ∑ i : ι, ∑ j ∈ Finset.univ.erase i, ‖w i‖ * ‖w j‖ * x i * x j := by
    intro w hw
    have hcard : (vecSupport w).card = 0 ∨ (vecSupport w).card = 1 ∨ (vecSupport w).card = 2 := by
      omega
    rcases hcard with h0 | h1 | h2
    · have hw0 : ∀ i, w i = 0 := fun i => by
        by_contra hne
        have := Finset.card_pos.mpr ⟨i, mem_vecSupport.mpr hne⟩
        omega
      simp [hw0]
    · rcases Finset.card_eq_one.mp h1 with ⟨a, ha⟩
      have hw0 : ∀ i, i ≠ a → w i = 0 := fun i hia => by
        by_contra hne
        have hm : i ∈ ({a} : Finset ι) := ha ▸ mem_vecSupport.mpr hne
        exact hia (Finset.mem_singleton.mp hm)
      have hdiag : ∑ i : ι, ‖w i‖ ^ 2 * (x i) ^ 2 = ‖w a‖ ^ 2 * (x a) ^ 2 := by
        rw [Finset.sum_eq_single a]
        · intro i _ hia; simp [hw0 i hia]
        · intro h; exact absurd (Finset.mem_univ a) h
      have hoff : ∑ i : ι, ∑ j ∈ Finset.univ.erase i, ‖w i‖ * ‖w j‖ * x i * x j = 0 := by
        refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j hj => ?_
        have hij : j ≠ i := (Finset.mem_erase.mp hj).1
        by_cases hia : i = a
        · subst hia; simp [hw0 j hij]
        · simp [hw0 i hia]
      rw [hdiag, hoff, sub_zero]
      positivity
    · rcases Finset.card_eq_two.mp h2 with ⟨a, b, hab, hset⟩
      have hw0 : ∀ i, i ≠ a → i ≠ b → w i = 0 := fun i hia hib => by
        by_contra hne
        have hm : i ∈ ({a, b} : Finset ι) := hset ▸ mem_vecSupport.mpr hne
        simp only [Finset.mem_insert, Finset.mem_singleton] at hm
        rcases hm with rfl | rfl
        · exact hia rfl
        · exact hib rfl
      have hdiag : ∑ i : ι, ‖w i‖ ^ 2 * (x i) ^ 2 =
          ‖w a‖ ^ 2 * (x a) ^ 2 + ‖w b‖ ^ 2 * (x b) ^ 2 := by
        rw [← Finset.sum_subset (Finset.subset_univ ({a, b} : Finset ι))]
        · exact Finset.sum_pair hab
        · intro i _ hi
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi
          simp [hw0 i hi.1 hi.2]
      have hoff : ∑ i : ι, ∑ j ∈ Finset.univ.erase i, ‖w i‖ * ‖w j‖ * x i * x j =
          2 * (‖w a‖ * x a * (‖w b‖ * x b)) := by
        rw [← Finset.sum_subset (Finset.subset_univ ({a, b} : Finset ι))]
        · rw [Finset.sum_pair hab]
          have ha_term : ∑ j ∈ Finset.univ.erase a, ‖w a‖ * ‖w j‖ * x a * x j =
              ‖w a‖ * ‖w b‖ * x a * x b := by
            rw [Finset.sum_eq_single b]
            · intro j hj hjb
              have hja : j ≠ a := (Finset.mem_erase.mp hj).1
              simp [hw0 j hja hjb]
            · intro h; exact absurd (Finset.mem_erase.mpr ⟨hab.symm, Finset.mem_univ b⟩) h
          have hb_term : ∑ j ∈ Finset.univ.erase b, ‖w b‖ * ‖w j‖ * x b * x j =
              ‖w b‖ * ‖w a‖ * x b * x a := by
            rw [Finset.sum_eq_single a]
            · intro j hj hja
              have hjb : j ≠ b := (Finset.mem_erase.mp hj).1
              simp [hw0 j hja hjb]
            · intro h; exact absurd (Finset.mem_erase.mpr ⟨hab, Finset.mem_univ a⟩) h
          rw [ha_term, hb_term]
          ring
        · intro i _ hi
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi
          refine Finset.sum_eq_zero fun j _ => ?_
          simp [hw0 i hi.1 hi.2]
      rw [hdiag, hoff]
      nlinarith [sq_nonneg (‖w a‖ * x a - ‖w b‖ * x b)]
  -- Sum over k ∈ Fin m and apply triangle inequality to off-diagonal entries
  have hdiag_eq : ∀ i : ι,
      RCLike.re ((∑ k : Fin m, rankOne (v k)) i i) = ∑ k : Fin m, ‖v k i‖ ^ 2 := by
    intro i
    rw [Matrix.sum_apply, map_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [rankOne_apply, RCLike.star_def, RCLike.mul_conj,
      show (‖v k i‖ : 𝕜) ^ 2 = ((‖v k i‖ ^ 2 : ℝ) : 𝕜) by push_cast; rfl, RCLike.ofReal_re]
  have hoff_le : ∀ i j : ι,
      ‖(∑ k : Fin m, rankOne (v k)) i j‖ ≤ ∑ k : Fin m, ‖v k i‖ * ‖v k j‖ := by
    intro i j
    rw [Matrix.sum_apply]
    calc
      ‖∑ k : Fin m, rankOne (v k) i j‖ ≤ ∑ k : Fin m, ‖rankOne (v k) i j‖ := norm_sum_le _ _
      _ = ∑ k : Fin m, ‖v k i‖ * ‖v k j‖ := by
            refine Finset.sum_congr rfl fun k _ => ?_
            simp [rankOne_apply]
  have hsum_single : 0 ≤ ∑ k : Fin m,
      (∑ i : ι, ‖v k i‖ ^ 2 * (x i) ^ 2 -
        ∑ i : ι, ∑ j ∈ Finset.univ.erase i, ‖v k i‖ * ‖v k j‖ * x i * x j) :=
    Finset.sum_nonneg fun k _ => hsingle (v k) (hv k)
  have hrearrange :
      ∑ k : Fin m, (∑ i : ι, ‖v k i‖ ^ 2 * (x i) ^ 2 -
        ∑ i : ι, ∑ j ∈ Finset.univ.erase i, ‖v k i‖ * ‖v k j‖ * x i * x j) =
      ∑ i : ι, (∑ k : Fin m, ‖v k i‖ ^ 2) * (x i) ^ 2 -
        ∑ i : ι, ∑ j ∈ Finset.univ.erase i, (∑ k : Fin m, ‖v k i‖ * ‖v k j‖) * x i * x j := by
    rw [Finset.sum_sub_distrib]
    congr 1
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_mul]
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [Finset.sum_mul]
  rw [hrearrange] at hsum_single
  have hdiff :
      ∑ i : ι, ∑ j ∈ Finset.univ.erase i, ‖(∑ k : Fin m, rankOne (v k)) i j‖ * x i * x j ≤
      ∑ i : ι, ∑ j ∈ Finset.univ.erase i, (∑ k : Fin m, ‖v k i‖ * ‖v k j‖) * x i * x j := by
    refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
    have hnn : 0 ≤ x i * x j := mul_nonneg (hx i) (hx j)
    have h1 := mul_le_mul_of_nonneg_right (hoff_le i j) hnn
    linarith
  simp_rw [hdiag_eq]
  linarith

/-- `A_k4` does NOT have factor width at most `2` (witnessed by `x = (2, 1, 1, 0, 0, 0)` giving `-38 < 0`). -/
theorem A_k4_not_hasFactorWidthAtMost2 :
    ¬ HasFactorWidthAtMost 2 (A_k4 : Matrix (Fin 6) (Fin 6) 𝕜) := by
  rintro ⟨m, hm⟩
  let x : Fin 6 → ℝ := ![2, 1, 1, 0, 0, 0]
  have hx : ∀ i : Fin 6, 0 ≤ x i := fun i => by fin_cases i <;> simp [x]
  have hge := comparison_quad_nonneg_of_width2 hm x hx
  have hA_val :
      ∑ i : Fin 6, RCLike.re ((A_k4 : Matrix (Fin 6) (Fin 6) 𝕜) i i) * (x i) ^ 2 -
      ∑ i : Fin 6, ∑ j ∈ Finset.univ.erase i, ‖(A_k4 : Matrix (Fin 6) (Fin 6) 𝕜) i j‖ * x i * x j = -38 := by
    have h00 : (A_k4 : Matrix (Fin 6) (Fin 6) 𝕜) 0 0 = 5 := by
      simp [A_k4, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_four, XMat, map_ofNat]; norm_num
    have h11 : (A_k4 : Matrix (Fin 6) (Fin 6) 𝕜) 1 1 = 10 := by
      simp [A_k4, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_four, XMat, map_ofNat]; norm_num
    have h22 : (A_k4 : Matrix (Fin 6) (Fin 6) 𝕜) 2 2 = 26 := by
      simp [A_k4, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_four, XMat, map_ofNat]; norm_num
    have h01 : (A_k4 : Matrix (Fin 6) (Fin 6) 𝕜) 0 1 = 6 := by
      simp [A_k4, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_four, XMat, map_ofNat]; norm_num
    have h10 : (A_k4 : Matrix (Fin 6) (Fin 6) 𝕜) 1 0 = 6 := by
      simp [A_k4, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_four, XMat, map_ofNat]; norm_num
    have h02 : (A_k4 : Matrix (Fin 6) (Fin 6) 𝕜) 0 2 = 10 := by
      simp [A_k4, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_four, XMat, map_ofNat]; norm_num
    have h20 : (A_k4 : Matrix (Fin 6) (Fin 6) 𝕜) 2 0 = 10 := by
      simp [A_k4, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_four, XMat, map_ofNat]; norm_num
    have h12 : (A_k4 : Matrix (Fin 6) (Fin 6) 𝕜) 1 2 = 15 := by
      simp [A_k4, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_four, XMat, map_ofNat]; norm_num
    have h21 : (A_k4 : Matrix (Fin 6) (Fin 6) 𝕜) 2 1 = 15 := by
      simp [A_k4, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_four, XMat, map_ofNat]; norm_num
    have hexp_diag :
        ∑ i : Fin 6, RCLike.re ((A_k4 : Matrix (Fin 6) (Fin 6) 𝕜) i i) * (x i) ^ 2 = 56 := by
      rw [Fin.sum_univ_six]
      simp [x, h00, h11, h22]
      norm_num
    have hexp_off :
        ∑ i : Fin 6, ∑ j ∈ Finset.univ.erase i,
          ‖(A_k4 : Matrix (Fin 6) (Fin 6) 𝕜) i j‖ * x i * x j = 94 := by
      have hterm : ∀ i : Fin 6,
          ∑ j ∈ Finset.univ.erase i,
            ‖(A_k4 : Matrix (Fin 6) (Fin 6) 𝕜) i j‖ * x i * x j =
          (∑ j : Fin 6, ‖(A_k4 : Matrix (Fin 6) (Fin 6) 𝕜) i j‖ * x i * x j) -
          ‖(A_k4 : Matrix (Fin 6) (Fin 6) 𝕜) i i‖ * x i * x i := fun i => by
        rw [Finset.sum_erase_eq_sub (Finset.mem_univ i)]
      simp_rw [hterm]
      rw [Fin.sum_univ_six]
      simp only [Fin.sum_univ_six, x, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
        h00, h11, h22, h01, h10, h02, h20, h12, h21, mul_zero, zero_mul, add_zero, sub_self]
      have h5 : ‖(5 : 𝕜)‖ = 5 := by simp
      have h6 : ‖(6 : 𝕜)‖ = 6 := by simp
      have h10' : ‖(10 : 𝕜)‖ = 10 := by simp
      have h15 : ‖(15 : 𝕜)‖ = 15 := by simp
      have h26 : ‖(26 : 𝕜)‖ = 26 := by simp
      rw [h5, h6, h10', h15, h26]
      norm_num
    linarith
  linarith

/-- `A_k4 ⊕ B_k4` has exact factor width `3` (factor width `≤ 3` and NOT `≤ 2`). -/
theorem directSum_k4_exact_factorWidth3 :
    HasFactorWidthAtMost 3 (Matrix.fromBlocks (A_k4 : Matrix (Fin 6) (Fin 6) 𝕜) 0 0 B_k4) ∧
    ¬ HasFactorWidthAtMost 2 (Matrix.fromBlocks (A_k4 : Matrix (Fin 6) (Fin 6) 𝕜) 0 0 B_k4) := by
  refine ⟨?_, ?_⟩
  · have hA3 : HasWidthKFactorization 3 4 (A_k4 : Matrix (Fin 6) (Fin 6) 𝕜) := by
      refine ⟨fun c i => XMat i c, fun c => ?_, ?_⟩
      · fin_cases c
        · have hsub : vecSupport (fun i : Fin 6 => (XMat : Matrix (Fin 6) (Fin 4) 𝕜) i 0) ⊆ {0, 1, 2} := by
            intro i hi; rw [mem_vecSupport] at hi; fin_cases i <;> simp [XMat] at hi ⊢
          exact (Finset.card_le_card hsub).trans (by decide)
        · have hsub : vecSupport (fun i : Fin 6 => (XMat : Matrix (Fin 6) (Fin 4) 𝕜) i 1) ⊆ {0, 3, 4} := by
            intro i hi; rw [mem_vecSupport] at hi; fin_cases i <;> simp [XMat] at hi ⊢
          exact (Finset.card_le_card hsub).trans (by decide)
        · have hsub : vecSupport (fun i : Fin 6 => (XMat : Matrix (Fin 6) (Fin 4) 𝕜) i 2) ⊆ {1, 3, 5} := by
            intro i hi; rw [mem_vecSupport] at hi; fin_cases i <;> simp [XMat] at hi ⊢
          exact (Finset.card_le_card hsub).trans (by decide)
        · have hsub : vecSupport (fun i : Fin 6 => (XMat : Matrix (Fin 6) (Fin 4) 𝕜) i 3) ⊆ {2, 4, 5} := by
            intro i hi; rw [mem_vecSupport] at hi; fin_cases i <;> simp [XMat] at hi ⊢
          exact (Finset.card_le_card hsub).trans (by decide)
      · ext i j; simp [A_k4, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.sum_apply, rankOne]
    have hB3 : HasWidthKFactorization 3 1 (B_k4 : Matrix (Fin 1) (Fin 1) 𝕜) := by
      refine ⟨fun _ _ => (Real.sqrt 39 : 𝕜), fun _ => (Finset.card_le_univ _).trans (by simp), ?_⟩
      ext i j; fin_cases i; fin_cases j
      simp only [B_k4, Matrix.of_apply, Matrix.cons_val',
        Matrix.sum_apply, Finset.univ_unique, Finset.sum_singleton, rankOne_apply]
      rw [RCLike.star_def, RCLike.conj_ofReal,
        show ((Real.sqrt 39 : ℝ) : 𝕜) * ((Real.sqrt 39 : ℝ) : 𝕜) =
          (((Real.sqrt 39 * Real.sqrt 39 : ℝ)) : 𝕜) by push_cast; rfl,
        Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 39)]
      norm_cast
    exact ⟨4 + 1, hasWidthKFactorization_fromBlocks hA3 hB3⟩
  · rintro ⟨m, hm⟩
    exact A_k4_not_hasFactorWidthAtMost2 ⟨m, hasWidthKFactorization_fromBlocks_left hm⟩

end FactorWidth3
