import FactorWidth3.Defs
import FactorWidth3.SparseElim
import FactorWidth3.MainTheorem

open scoped Matrix BigOperators ComplexOrder

namespace FactorWidth3

variable {𝕜 : Type*} [RCLike 𝕜]

/-! ### Sharp Minimal Counterexamples for Every `k ≥ 5` (Order `k + 2`, 3 Columns)
    and Universal Minimality Bounds (`n₁ + n₂ ≤ k + 1` or `m ≤ 2`) -/

/-- Row generator for the `(k + 1) × 3` integer matrix `X_k` (`k = s + 5 ≥ 5`):
    - rows `0, 1`: `(1, -1, 0)`
    - rows `2, 3`: `(1, 0, -1)`
    - rows `4 .. s + 5`: `(0, 1, -1)` (`s + 2 = k - 3` copies). -/
def XMatK5 (s : ℕ) : Matrix (Fin (s + 6)) (Fin 3) 𝕜 :=
  Matrix.of fun i j =>
    if i.1 < 2 then
      match j with | 0 => 1 | 1 => -1 | 2 => 0
    else if i.1 < 4 then
      match j with | 0 => 1 | 1 => 0 | 2 => -1
    else
      match j with | 0 => 0 | 1 => 1 | 2 => -1

/-- The all-ones vector `y = (1, 1, 1)` in `𝕜^3`. -/
def yVecK5 : Fin 3 → 𝕜 := fun _ => 1

/-- The `(s + 6) × (s + 6)` Gram matrix `A_k5 s = XMatK5 s * (XMatK5 s)ᴴ` (`k = s + 5 ≥ 5`). -/
def A_k5 (s : ℕ) : Matrix (Fin (s + 6)) (Fin (s + 6)) 𝕜 :=
  (XMatK5 s : Matrix (Fin (s + 6)) (Fin 3) 𝕜) * (XMatK5 s)ᴴ

/-- The `1 × 1` scalar block `B_k5 = [3]`. -/
def B_k5 : Matrix (Fin 1) (Fin 1) 𝕜 := !![(3 : 𝕜)]

/-- Every entry of `A_k5 s` is nonzero (specifically in `{2, 1, -1}`). -/
lemma A_k5_entry_ne_zero (s : ℕ) (i j : Fin (s + 6)) :
    (A_k5 s : Matrix (Fin (s + 6)) (Fin (s + 6)) 𝕜) i j ≠ 0 := by
  simp only [A_k5, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_three, XMatK5,
    Matrix.of_apply]
  by_cases hi2 : i.1 < 2 <;> by_cases hj2 : j.1 < 2
  · simp [hi2, hj2]
  · by_cases hj4 : j.1 < 4 <;> simp [hi2, hj2, hj4]
  · by_cases hi4 : i.1 < 4 <;> simp [hi2, hi4, hj2]
  · by_cases hi4 : i.1 < 4 <;> by_cases hj4 : j.1 < 4
    · simp [hi2, hi4, hj2, hj4]
    · simp [hi2, hi4, hj2, hj4]
    · simp [hi2, hi4, hj2, hj4]
    · simp [hi2, hi4, hj2, hj4]

/-- `XMatK5 s * yVecK5 = 0`. -/
lemma XMatK5_mul_yVecK5 (s : ℕ) (i : Fin (s + 6)) :
    ∑ c : Fin 3, (XMatK5 s : Matrix (Fin (s + 6)) (Fin 3) 𝕜) i c * star (yVecK5 c) = 0 := by
  simp only [Fin.sum_univ_three, XMatK5, Matrix.of_apply, yVecK5, star_one, mul_one]
  by_cases hi2 : i.1 < 2
  · simp [hi2]
  · by_cases hi4 : i.1 < 4 <;> simp [hi2, hi4]

/-- The combined matrix `A_k5 s ⊕ [3]` admits a width-`(s + 5)` factorization of length `3`
    (column support sizes `5`, `s + 5`, `s + 5`). -/
lemma hasWidthK_directSum_k5 (s : ℕ) :
    HasWidthKFactorization (s + 5) 3
      (Matrix.fromBlocks (A_k5 s : Matrix (Fin (s + 6)) (Fin (s + 6)) 𝕜) 0 0 B_k5) := by
  let z : Fin 3 → (Fin (s + 6) ⊕ Fin 1 → 𝕜) :=
    fun c => Sum.elim (fun i => XMatK5 s i c) (fun _ => yVecK5 c)
  refine ⟨z, fun c => ?_, ?_⟩
  · have hsplit : (vecSupport (z c)).card =
        (vecSupport (fun i : Fin (s + 6) => (XMatK5 s : Matrix (Fin (s + 6)) (Fin 3) 𝕜) i c)).card +
        (vecSupport (fun _ : Fin 1 => (yVecK5 c : 𝕜))).card := by
      have hdisj : Disjoint
          ((vecSupport (fun i : Fin (s + 6) => (XMatK5 s : Matrix (Fin (s + 6)) (Fin 3) 𝕜) i c)).map
            ⟨Sum.inl, Sum.inl_injective⟩)
          ((vecSupport (fun _ : Fin 1 => (yVecK5 c : 𝕜))).map
            ⟨Sum.inr, Sum.inr_injective⟩) := by
        rw [Finset.disjoint_left]
        intro a ha hb
        rcases Finset.mem_map.mp ha with ⟨_, _, rfl⟩
        rcases Finset.mem_map.mp hb with ⟨_, _, h⟩
        cases h
      have hunion : vecSupport (z c) =
          (vecSupport (fun i : Fin (s + 6) => (XMatK5 s : Matrix (Fin (s + 6)) (Fin 3) 𝕜) i c)).map
            ⟨Sum.inl, Sum.inl_injective⟩ ∪
          (vecSupport (fun _ : Fin 1 => (yVecK5 c : 𝕜))).map
            ⟨Sum.inr, Sum.inr_injective⟩ := by
        ext a
        cases a with
        | inl i => simp [z, mem_vecSupport]
        | inr j => simp [z, mem_vecSupport]
      rw [hunion, Finset.card_union_of_disjoint hdisj, Finset.card_map, Finset.card_map]
    rw [hsplit]
    have hy1 : (vecSupport (fun _ : Fin 1 => (yVecK5 c : 𝕜))).card ≤ 1 :=
      (Finset.card_le_univ _).trans (by simp)
    fin_cases c
    · -- Column 0: only rows i.1 < 4 are nonzero (4 rows + 1 = 5 ≤ s + 5)
      have hsub : vecSupport (fun i : Fin (s + 6) => (XMatK5 s : Matrix (Fin (s + 6)) (Fin 3) 𝕜) i 0) ⊆
          Finset.univ.filter (fun i : Fin (s + 6) => i.1 < 4) := by
        intro i hi
        rw [mem_vecSupport] at hi
        rw [Finset.mem_filter]
        refine ⟨Finset.mem_univ _, ?_⟩
        by_contra hge
        simp [XMatK5, hge] at hi
        omega
      have hcard4 : (Finset.univ.filter (fun i : Fin (s + 6) => i.1 < 4)).card ≤ 4 := by
        calc
          (Finset.univ.filter (fun i : Fin (s + 6) => i.1 < 4)).card
              ≤ (Finset.univ : Finset (Fin 4)).card :=
                Finset.card_le_card_of_injOn
                  (fun a => ⟨a.1 % 4, Nat.mod_lt _ (by omega)⟩)
                  (fun _ _ => Finset.mem_univ _)
                  (fun a ha b hb hab => by
                    have ha4 := (Finset.mem_filter.mp ha).2
                    have hb4 := (Finset.mem_filter.mp hb).2
                    have hval := congr_arg Fin.val hab
                    dsimp at hval
                    rw [Nat.mod_eq_of_lt ha4, Nat.mod_eq_of_lt hb4] at hval
                    exact Fin.ext hval)
          _ = 4 := by simp
      have hx4 : (vecSupport (fun i : Fin (s + 6) => (XMatK5 s : Matrix (Fin (s + 6)) (Fin 3) 𝕜) i 0)).card ≤ 4 :=
        (Finset.card_le_card hsub).trans hcard4
      dsimp only at hy1 ⊢
      have h0 : (⟨0, by decide⟩ : Fin 3) = 0 := rfl
      rw [h0] at hy1 ⊢
      omega
    · -- Column 1: rows 2 and 3 are zero -> at most (s + 6) - 2 = s + 4 nonzeros (+ 1 = s + 5)
      let zeroRows : Finset (Fin (s + 6)) := {⟨2, by omega⟩, ⟨3, by omega⟩}
      have hdisj_z : Disjoint
          (vecSupport (fun i : Fin (s + 6) => (XMatK5 s : Matrix (Fin (s + 6)) (Fin 3) 𝕜) i 1))
          zeroRows := by
        rw [Finset.disjoint_right]
        intro i hi hsupp
        rw [mem_vecSupport] at hsupp
        simp only [zeroRows, Finset.mem_insert, Finset.mem_singleton] at hi
        rcases hi with rfl | rfl <;> simp [XMatK5] at hsupp
      have hcard_z : zeroRows.card = 2 := by
        rw [Finset.card_pair]; intro h; have := congr_arg Fin.val h; norm_num at this
      have hle_univ : (vecSupport (fun i : Fin (s + 6) => (XMatK5 s : Matrix (Fin (s + 6)) (Fin 3) 𝕜) i 1) ∪
          zeroRows).card ≤ s + 6 := by
        have h := Finset.card_le_univ
          (vecSupport (fun i : Fin (s + 6) => (XMatK5 s : Matrix (Fin (s + 6)) (Fin 3) 𝕜) i 1) ∪ zeroRows)
        rwa [Fintype.card_fin] at h
      rw [Finset.card_union_of_disjoint hdisj_z, hcard_z] at hle_univ
      dsimp only at hy1 ⊢
      have h1 : (⟨1, by decide⟩ : Fin 3) = 1 := rfl
      rw [h1] at hy1 ⊢
      omega
    · -- Column 2: rows 0 and 1 are zero -> at most (s + 6) - 2 = s + 4 nonzeros (+ 1 = s + 5)
      let zeroRows : Finset (Fin (s + 6)) := {⟨0, by omega⟩, ⟨1, by omega⟩}
      have hdisj_z : Disjoint
          (vecSupport (fun i : Fin (s + 6) => (XMatK5 s : Matrix (Fin (s + 6)) (Fin 3) 𝕜) i 2))
          zeroRows := by
        rw [Finset.disjoint_right]
        intro i hi hsupp
        rw [mem_vecSupport] at hsupp
        simp only [zeroRows, Finset.mem_insert, Finset.mem_singleton] at hi
        rcases hi with rfl | rfl <;> simp [XMatK5] at hsupp
      have hcard_z : zeroRows.card = 2 := by
        rw [Finset.card_pair]; intro h; have := congr_arg Fin.val h; norm_num at this
      have hle_univ : (vecSupport (fun i : Fin (s + 6) => (XMatK5 s : Matrix (Fin (s + 6)) (Fin 3) 𝕜) i 2) ∪
          zeroRows).card ≤ s + 6 := by
        have h := Finset.card_le_univ
          (vecSupport (fun i : Fin (s + 6) => (XMatK5 s : Matrix (Fin (s + 6)) (Fin 3) 𝕜) i 2) ∪ zeroRows)
        rwa [Fintype.card_fin] at h
      rw [Finset.card_union_of_disjoint hdisj_z, hcard_z] at hle_univ
      dsimp only at hy1 ⊢
      have h2 : (⟨2, by decide⟩ : Fin 3) = 2 := rfl
      rw [h2] at hy1 ⊢
      omega
  · ext a b
    cases a with
    | inl i =>
      cases b with
      | inl j =>
        simp [A_k5, z, Matrix.fromBlocks, Matrix.mul_apply, Matrix.conjTranspose_apply,
          Matrix.sum_apply, rankOne]
      | inr _ =>
        simp only [Matrix.fromBlocks_apply₁₂, Matrix.zero_apply, Matrix.sum_apply, rankOne_apply,
          z, Sum.elim_inl, Sum.elim_inr]
        exact (XMatK5_mul_yVecK5 s i).symm
    | inr _ =>
      cases b with
      | inl j =>
        simp only [Matrix.fromBlocks_apply₂₁, Matrix.zero_apply, Matrix.sum_apply, rankOne_apply,
          z, Sum.elim_inl, Sum.elim_inr]
        have hst := congr_arg star (XMatK5_mul_yVecK5 (𝕜 := 𝕜) s j)
        simp only [star_sum, star_mul, star_star, star_zero] at hst
        exact hst.symm
      | inr _ =>
        simp [B_k5, z, yVecK5, Matrix.fromBlocks, Matrix.sum_apply, rankOne]

lemma hasWidthK_A_k5_3 (s : ℕ) :
    HasWidthKFactorization (s + 5) 3 (A_k5 s : Matrix (Fin (s + 6)) (Fin (s + 6)) 𝕜) :=
  hasWidthKFactorization_fromBlocks_left (hasWidthK_directSum_k5 s)

lemma hasWidthK_B_k5_1 (k : ℕ) (hk : 1 ≤ k) :
    HasWidthKFactorization k 1 (B_k5 : Matrix (Fin 1) (Fin 1) 𝕜) := by
  refine ⟨fun _ _ => (Real.sqrt 3 : 𝕜), fun _ => ?_, ?_⟩
  · exact (Finset.card_le_univ _).trans (by simpa using hk)
  · ext i j
    fin_cases i; fin_cases j
    simp only [B_k5, Matrix.of_apply, Matrix.cons_val',
      Matrix.sum_apply, Finset.univ_unique, Finset.sum_singleton, rankOne_apply]
    rw [RCLike.star_def, RCLike.conj_ofReal]
    have hsq : ((Real.sqrt 3 : ℝ) : 𝕜) * ((Real.sqrt 3 : ℝ) : 𝕜) =
        (((Real.sqrt 3 * Real.sqrt 3 : ℝ)) : 𝕜) := by push_cast; rfl
    rw [hsq, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
    norm_cast

lemma not_hasWidthK_B_k5_0 (k : ℕ) :
    ¬ HasWidthKFactorization k 0 (B_k5 : Matrix (Fin 1) (Fin 1) 𝕜) := by
  rintro ⟨_, _, hsum⟩
  have h00 := congr_fun (congr_fun hsum 0) 0
  simp [B_k5] at h00

/-- Every `(s + 6) × (s + 6)` matrix with no zero entries fails to admit a width-`(s + 5)`
    factorization of length `≤ 2`. -/
lemma not_hasWidthK_A_k5_le_2 (s : ℕ) {m : ℕ} (hm : m ≤ 2) :
    ¬ HasWidthKFactorization (s + 5) m (A_k5 s : Matrix (Fin (s + 6)) (Fin (s + 6)) 𝕜) := by
  intro hfact
  obtain ⟨v, hv, hsum⟩ := hasWidthKFactorization_le_length hm hfact
  have hex_zero : ∀ c : Fin 2, ∃ i : Fin (s + 6), v c i = 0 := by
    intro c
    by_contra hall
    push Not at hall
    have huniv : vecSupport (v c) = Finset.univ := by
      ext i; simp [mem_vecSupport, hall i]
    have hcard := hv c
    rw [huniv, Finset.card_univ, Fintype.card_fin] at hcard
    omega
  obtain ⟨i, hi⟩ := hex_zero 0
  obtain ⟨j, hj⟩ := hex_zero 1
  have hij := congr_fun (congr_fun hsum i) j
  simp only [Matrix.sum_apply, Fin.sum_univ_two, rankOne_apply, hi, hj, zero_mul, star_zero,
    mul_zero, add_zero] at hij
  exact A_k5_entry_ne_zero (𝕜 := 𝕜) s i j hij

/-- **Theorem (Sharp Minimal Counterexamples for Every `k ≥ 5` over `ℝ` and `ℂ`).**
    For every `k = s + 5 ≥ 5`, `A_k5 s ∈ 𝕜^{(k+1)×(k+1)}` and `B_k5 = [3] ∈ 𝕜^{1×1}` satisfy
    `frank_k(A_k5 s ⊕ [3]) = 3 < 4 = 3 + 1 = frank_k(A_k5 s) + frank_k([3])`
    with total order `k + 2` and length `3`. -/
theorem frank_ge5_directSum_counterexample_exact (s : ℕ) :
    frank (s + 5) (Matrix.fromBlocks (A_k5 s : Matrix (Fin (s + 6)) (Fin (s + 6)) 𝕜) 0 0 B_k5) = 3 ∧
    frank (s + 5) (A_k5 s : Matrix (Fin (s + 6)) (Fin (s + 6)) 𝕜) = 3 ∧
    frank (s + 5) (B_k5 : Matrix (Fin 1) (Fin 1) 𝕜) = 1 := by
  have hA_eq : frank (s + 5) (A_k5 s : Matrix (Fin (s + 6)) (Fin (s + 6)) 𝕜) = 3 := by
    apply le_antisymm
    · exact sInf_le ⟨3, rfl, hasWidthK_A_k5_3 s⟩
    refine le_sInf fun n hn => ?_
    rcases hn with ⟨m, rfl, hm⟩
    by_contra hlt
    have hm2 : m ≤ 2 := by
      have : m < 3 := by exact_mod_cast not_le.mp hlt
      omega
    exact not_hasWidthK_A_k5_le_2 s hm2 hm
  have hB_eq : frank (s + 5) (B_k5 : Matrix (Fin 1) (Fin 1) 𝕜) = 1 := by
    apply le_antisymm
    · exact sInf_le ⟨1, rfl, hasWidthK_B_k5_1 (s + 5) (by omega)⟩
    refine le_sInf fun n hn => ?_
    rcases hn with ⟨m, rfl, hm⟩
    by_contra hlt
    have hm0 : m = 0 := by
      have : m < 1 := by exact_mod_cast not_le.mp hlt
      omega
    subst hm0
    exact not_hasWidthK_B_k5_0 (s + 5) hm
  have hAB_eq :
      frank (s + 5) (Matrix.fromBlocks (A_k5 s : Matrix (Fin (s + 6)) (Fin (s + 6)) 𝕜) 0 0 B_k5) = 3 := by
    apply le_antisymm
    · exact sInf_le ⟨3, rfl, hasWidthK_directSum_k5 s⟩
    refine le_sInf fun n hn => ?_
    rcases hn with ⟨m, rfl, hm⟩
    by_contra hlt
    have hm2 : m ≤ 2 := by
      have : m < 3 := by exact_mod_cast not_le.mp hlt
      omega
    exact not_hasWidthK_A_k5_le_2 s hm2 (hasWidthKFactorization_fromBlocks_left hm)
  exact ⟨hAB_eq, hA_eq, hB_eq⟩

theorem frank_ge5_directSum_counterexample_exact_real (s : ℕ) :
    frank (s + 5) (Matrix.fromBlocks (A_k5 s : Matrix (Fin (s + 6)) (Fin (s + 6)) ℝ) 0 0 B_k5) = 3 ∧
    frank (s + 5) (A_k5 s : Matrix (Fin (s + 6)) (Fin (s + 6)) ℝ) = 3 ∧
    frank (s + 5) (B_k5 : Matrix (Fin 1) (Fin 1) ℝ) = 1 :=
  frank_ge5_directSum_counterexample_exact s

theorem frank_ge5_directSum_counterexample_exact_complex (s : ℕ) :
    frank (s + 5) (Matrix.fromBlocks (A_k5 s : Matrix (Fin (s + 6)) (Fin (s + 6)) ℂ) 0 0 B_k5) = 3 ∧
    frank (s + 5) (A_k5 s : Matrix (Fin (s + 6)) (Fin (s + 6)) ℂ) = 3 ∧
    frank (s + 5) (B_k5 : Matrix (Fin 1) (Fin 1) ℂ) = 1 :=
  frank_ge5_directSum_counterexample_exact s

theorem A_k5_posSemidef_real (s : ℕ) :
    (A_k5 s : Matrix (Fin (s + 6)) (Fin (s + 6)) ℝ).PosSemidef :=
  (isPSD_iff_posSemidef_real _).mp (hasWidthKFactorization_isPSD (hasWidthK_A_k5_3 s))

theorem A_k5_posSemidef_complex (s : ℕ) :
    (A_k5 s : Matrix (Fin (s + 6)) (Fin (s + 6)) ℂ).PosSemidef :=
  (isPSD_iff_posSemidef_complex _).mp (hasWidthKFactorization_isPSD (hasWidthK_A_k5_3 s))

theorem B_k5_posSemidef_real : (B_k5 : Matrix (Fin 1) (Fin 1) ℝ).PosSemidef :=
  (isPSD_iff_posSemidef_real _).mp (hasWidthKFactorization_isPSD (hasWidthK_B_k5_1 1 le_rfl))

theorem B_k5_posSemidef_complex : (B_k5 : Matrix (Fin 1) (Fin 1) ℂ).PosSemidef :=
  (isPSD_iff_posSemidef_complex _).mp (hasWidthKFactorization_isPSD (hasWidthK_B_k5_1 1 le_rfl))

/-! ### Universal Minimality Bounds for All `k ≥ 1`:
    Additivity Always Holds when Total Order `≤ k + 1` or Length `≤ 2` -/

lemma matrix_eq_zero_of_rank_eq_zero {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : Matrix ι ι 𝕜} (h : M.rank = 0) : M = 0 := by
  have hbot : LinearMap.range M.mulVecLin = ⊥ :=
    Submodule.finrank_eq_zero.mp h
  ext i j
  have hv : M.mulVecLin (Pi.single j 1) = 0 := by
    have hmem : M.mulVecLin (Pi.single j 1) ∈ (⊥ : Submodule 𝕜 (ι → 𝕜)) :=
      hbot ▸ LinearMap.mem_range_self _ _
    simpa using hmem
  have := congr_fun hv i
  simpa [Matrix.mulVec, dotProduct, Pi.single_apply] using this

/-- Cholesky decomposition on any `n × n` PSD matrix yields a width-`n` factorization of length
    `rank M` (hence width-`k` whenever `n ≤ k`). -/
lemma hasWidthK_of_card_le :
    ∀ (n : ℕ) {V : Type*} [Fintype V] [DecidableEq V]
      (M : Matrix V V 𝕜) (k : ℕ),
      Fintype.card V = n → n ≤ k → IsPSD M →
      HasWidthKFactorization k M.rank M := by
  intro n
  induction n with
  | zero =>
    intro V _ _ M k hcard _ _
    have : IsEmpty V := Fintype.card_eq_zero_iff.mp hcard
    have hM0 : M = 0 := by ext i; exact isEmptyElim i
    subst hM0
    simpa [Matrix.rank_zero] using hasWidthKFactorization_zero k
  | succ n ih =>
    intro V _ _ M k hcard hnk hPSD
    classical
    have hne : Nonempty V := Fintype.card_pos_iff.mp (by omega)
    obtain ⟨u⟩ := hne
    let V' := { x : V // x ≠ u }
    have hV'_card : Fintype.card V' = n := by
      have h1 := Fintype.card_subtype_compl (fun x : V => x = u)
      have h2 : Fintype.card { x : V // x = u } = 1 := Fintype.card_unique
      rw [h2, hcard] at h1
      exact h1
    by_cases hdu : M u u = 0
    · have hrow : ∀ j : V, M u j = 0 := fun j => (hPSD.entry_eq_zero_of_diag_eq_zero u j hdu).1
      have hcol : ∀ i : V, M i u = 0 := fun i => (hPSD.entry_eq_zero_of_diag_eq_zero u i hdu).2
      let M' : Matrix V' V' 𝕜 := M.submatrix Subtype.val Subtype.val
      have hM'_PSD : IsPSD M' := by
        refine ⟨?_, fun x => ?_⟩
        · ext a b; exact congr_fun (congr_fun hPSD.1 a.1) b.1
        · let xext : V → 𝕜 := fun i => if hi : i ≠ u then x ⟨i, hi⟩ else 0
          have hq : star x ⬝ᵥ M'.mulVec x = star xext ⬝ᵥ M.mulVec xext := by
            simp only [dotProduct, Matrix.mulVec, M', Matrix.submatrix_apply, Pi.star_apply, xext]
            have hsum_eq : ∀ f : V → 𝕜, f u = 0 → ∑ i : V, f i = ∑ a : V', f a.1 := by
              intro f hf
              rw [← Fintype.sum_subtype_add_sum_subtype (fun x : V => x ≠ u) f]
              have hrest : ∑ a : { x : V // ¬ x ≠ u }, f a.1 = 0 :=
                Finset.sum_eq_zero fun a _ => by
                  have ha : a.1 = u := not_not.mp a.2
                  rw [ha, hf]
              rw [hrest, add_zero]
            symm
            rw [hsum_eq _ (by simp)]
            refine Finset.sum_congr rfl fun a _ => ?_
            rw [dite_eq_left a.2]
            congr 1
            rw [hsum_eq _ (by simp)]
            refine Finset.sum_congr rfl fun b _ => ?_
            rw [dite_eq_left b.2]
          rw [hq]; exact hPSD.2 xext
      have hrank_eq : M'.rank = M.rank :=
        rank_submatrix_ne_of_row_col_zero u hrow hcol
      obtain ⟨v', _, hsum'⟩ := ih M' k hV'_card (by omega) hM'_PSD
      let vext : Fin M'.rank → (V → 𝕜) := fun j i => if hi : i ≠ u then v' j ⟨i, hi⟩ else 0
      rw [← hrank_eq]
      refine ⟨vext, fun j => (Finset.card_le_univ _).trans (by omega), ?_⟩
      ext i j
      by_cases hi : i = u
      · subst hi; rw [hrow j]; simp [Matrix.sum_apply, rankOne, vext]
      · by_cases hj : j = u
        · subst hj; rw [hcol i]; simp [Matrix.sum_apply, rankOne, vext]
        · have := congr_fun (congr_fun hsum' ⟨i, hi⟩) ⟨j, hj⟩
          simpa [M', Matrix.submatrix_apply, Matrix.sum_apply, rankOne, vext, hi, hj] using this
    · set d : ℝ := RCLike.re (M u u)
      let v : V → 𝕜 := fun i => ((Real.sqrt d)⁻¹ : 𝕜) * M i u
      let Mtilde : Matrix V V 𝕜 := M - rankOne v
      have hMt_PSD : IsPSD Mtilde := hPSD.sub_schur_isPSD u hdu
      have hd_eq : M u u = (d : 𝕜) := hPSD.diag_eq_ofReal_re u
      have hd_pos : 0 < d := lt_of_le_of_ne (hPSD.diag_re_nonneg u) fun h0 =>
        hdu (by rw [hd_eq, ← h0, RCLike.ofReal_zero])
      have hsq : ((Real.sqrt d : ℝ) : 𝕜) * ((Real.sqrt d : ℝ) : 𝕜) = (d : 𝕜) := by
        exact_mod_cast Real.mul_self_sqrt (le_of_lt hd_pos)
      have hinv_sq : ((Real.sqrt d)⁻¹ : 𝕜) * star ((Real.sqrt d)⁻¹ : 𝕜) = (d : 𝕜)⁻¹ := by
        rw [star_inv_ofReal, ← mul_inv, hsq]
      have hd_ne : (d : 𝕜) ≠ 0 := by exact_mod_cast ne_of_gt hd_pos
      have hMt_row : ∀ j, Mtilde u j = 0 := fun j => by
        simp only [Mtilde, Matrix.sub_apply, rankOne_apply, v]
        have hM_uj : star (M j u) = M u j := by
          have := congr_fun (congr_fun hPSD.1 u) j
          simpa [Matrix.conjTranspose_apply] using this
        rw [star_mul, hM_uj, hd_eq]
        have hr : ((Real.sqrt d)⁻¹ : 𝕜) * (d : 𝕜) * (M u j * star ((Real.sqrt d)⁻¹ : 𝕜)) =
            (((Real.sqrt d)⁻¹ : 𝕜) * star ((Real.sqrt d)⁻¹ : 𝕜)) * (d : 𝕜) * M u j := by ring
        rw [hr, hinv_sq, inv_mul_cancel₀ hd_ne, one_mul, sub_self]
      have hMt_col : ∀ i, Mtilde i u = 0 := fun i => by
        have hst := congr_fun (congr_fun hMt_PSD.1 i) u
        simp only [Matrix.conjTranspose_apply] at hst
        rw [← hst, hMt_row i, star_zero]
      have hMt_rank : Mtilde.rank + 1 = M.rank :=
        rank_sub_schur_add_one hPSD u hdu
      let M' : Matrix V' V' 𝕜 := Mtilde.submatrix Subtype.val Subtype.val
      have hM'_PSD : IsPSD M' := by
        refine ⟨?_, fun x => ?_⟩
        · ext a b; exact congr_fun (congr_fun hMt_PSD.1 a.1) b.1
        · let xext : V → 𝕜 := fun i => if hi : i ≠ u then x ⟨i, hi⟩ else 0
          have hq : star x ⬝ᵥ M'.mulVec x = star xext ⬝ᵥ Mtilde.mulVec xext := by
            simp only [dotProduct, Matrix.mulVec, M', Matrix.submatrix_apply, Pi.star_apply, xext]
            have hsum_eq : ∀ f : V → 𝕜, f u = 0 → ∑ i : V, f i = ∑ a : V', f a.1 := by
              intro f hf
              rw [← Fintype.sum_subtype_add_sum_subtype (fun x : V => x ≠ u) f]
              have hrest : ∑ a : { x : V // ¬ x ≠ u }, f a.1 = 0 :=
                Finset.sum_eq_zero fun a _ => by
                  have ha : a.1 = u := not_not.mp a.2
                  rw [ha, hf]
              rw [hrest, add_zero]
            symm
            rw [hsum_eq _ (by simp)]
            refine Finset.sum_congr rfl fun a _ => ?_
            rw [dite_eq_left a.2]
            congr 1
            rw [hsum_eq _ (by simp)]
            refine Finset.sum_congr rfl fun b _ => ?_
            rw [dite_eq_left b.2]
          rw [hq]; exact hMt_PSD.2 xext
      have hM'_rank : M'.rank = Mtilde.rank :=
        rank_submatrix_ne_of_row_col_zero u hMt_row hMt_col
      obtain ⟨v', _, hsum'⟩ := ih M' k hV'_card (by omega) hM'_PSD
      have hMt_fact : HasWidthKFactorization k M'.rank Mtilde := by
        let vext : Fin M'.rank → (V → 𝕜) := fun j i => if hi : i ≠ u then v' j ⟨i, hi⟩ else 0
        refine ⟨vext, fun j => (Finset.card_le_univ _).trans (by omega), ?_⟩
        ext i j
        by_cases hi : i = u
        · subst hi; rw [hMt_row j]; simp [Matrix.sum_apply, rankOne, vext]
        · by_cases hj : j = u
          · subst hj; rw [hMt_col i]; simp [Matrix.sum_apply, rankOne, vext]
          · have := congr_fun (congr_fun hsum' ⟨i, hi⟩) ⟨j, hj⟩
            simpa [M', Matrix.submatrix_apply, Matrix.sum_apply, rankOne, vext, hi, hj] using this
      have hv_fact : HasWidthKFactorization k 1 (rankOne v) :=
        ⟨fun _ => v, fun _ => (Finset.card_le_univ _).trans (by omega), by simp⟩
      have hM_eq : M = Mtilde + rankOne v := by simp [Mtilde]
      have hcomb := hasWidthKFactorization_add hMt_fact hv_fact
      rw [← hM_eq, hM'_rank, hMt_rank] at hcomb
      exact hcomb

lemma frank_eq_rank_of_card_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    {k : ℕ} {M : Matrix ι ι 𝕜} (hcard : Fintype.card ι ≤ k) (hPSD : IsPSD M) :
    frank k M = (M.rank : ℕ∞) := by
  apply le_antisymm
  · exact sInf_le ⟨M.rank, rfl, hasWidthK_of_card_le (Fintype.card ι) M k rfl hcard hPSD⟩
  · refine le_sInf fun n hn => ?_
    rcases hn with ⟨m, rfl, hm⟩
    exact_mod_cast rank_le_of_hasWidthKFactorization hm

/-- **Universal Order Minimality Bound (All `k ≥ 1`).**
    If `B` and `C` are square blocks of combined order `n₁ + n₂ ≤ k + 1`, then direct-sum
    additivity `frank_k(B ⊕ C) = frank_k(B) + frank_k(C)` always holds.
    Hence any counterexample for width `k` requires total order at least `k + 2`. -/
theorem frank_directSum_of_total_order_le {ι₁ ι₂ : Type*}
    [Fintype ι₁] [Fintype ι₂] [DecidableEq ι₁] [DecidableEq ι₂]
    (k : ℕ) (B : Matrix ι₁ ι₁ 𝕜) (C : Matrix ι₂ ι₂ 𝕜)
    (hord : Fintype.card ι₁ + Fintype.card ι₂ ≤ k + 1) :
    frank k (Matrix.fromBlocks B 0 0 C) = frank k B + frank k C := by
  apply le_antisymm (frank_fromBlocks_le k B C)
  by_cases h1 : Fintype.card ι₁ = 0
  · have : IsEmpty ι₁ := Fintype.card_eq_zero_iff.mp h1
    have hB0 : B = 0 := by ext i; exact isEmptyElim i
    rw [hB0, frank_zero, zero_add]
    refine le_sInf fun n hn => ?_
    rcases hn with ⟨m, rfl, hm⟩
    exact sInf_le ⟨m, rfl, hasWidthKFactorization_fromBlocks_right hm⟩
  · by_cases h2 : Fintype.card ι₂ = 0
    · have : IsEmpty ι₂ := Fintype.card_eq_zero_iff.mp h2
      have hC0 : C = 0 := by ext i; exact isEmptyElim i
      rw [hC0, frank_zero, add_zero]
      refine le_sInf fun n hn => ?_
      rcases hn with ⟨m, rfl, hm⟩
      exact sInf_le ⟨m, rfl, hasWidthKFactorization_fromBlocks_left hm⟩
    · have hle1 : Fintype.card ι₁ ≤ k := by omega
      have hle2 : Fintype.card ι₂ ≤ k := by omega
      refine le_sInf fun n hn => ?_
      rcases hn with ⟨m, rfl, hm⟩
      have hB_PSD : IsPSD B := hasWidthKFactorization_isPSD (hasWidthKFactorization_fromBlocks_left hm)
      have hC_PSD : IsPSD C := hasWidthKFactorization_isPSD (hasWidthKFactorization_fromBlocks_right hm)
      rw [frank_eq_rank_of_card_le hle1 hB_PSD, frank_eq_rank_of_card_le hle2 hC_PSD]
      have hrank_add : (Matrix.fromBlocks B 0 0 C).rank = B.rank + C.rank :=
        rank_fromBlocks_zero B C
      have hle_m : B.rank + C.rank ≤ m := by
        rw [← hrank_add]
        exact rank_le_of_hasWidthKFactorization hm
      exact_mod_cast hle_m

/-- Any rank-1 matrix admitting a width-`k` factorization admits a width-`k` factorization of length `1`. -/
lemma hasWidthK_one_of_rank_one {ι : Type*} [Fintype ι] [DecidableEq ι]
    {k m : ℕ} {M : Matrix ι ι 𝕜} (hrank : M.rank = 1) (hfact : HasWidthKFactorization k m M) :
    HasWidthKFactorization k 1 M := by
  classical
  have hPSD : IsPSD M := hasWidthKFactorization_isPSD hfact
  have hM_ne : M ≠ 0 := fun h0 => by rw [h0, Matrix.rank_zero] at hrank; omega
  have hex_u : ∃ u : ι, M u u ≠ 0 := by
    by_contra hall
    push Not at hall
    apply hM_ne
    ext i j
    exact (hPSD.entry_eq_zero_of_diag_eq_zero i j (hall i)).1
  obtain ⟨u, hdu⟩ := hex_u
  set d : ℝ := RCLike.re (M u u)
  let w : ι → 𝕜 := fun i => ((Real.sqrt d)⁻¹ : 𝕜) * M i u
  have hM_eq_w : M = rankOne w := by
    have hr : (M - rankOne w).rank + 1 = M.rank := rank_sub_schur_add_one hPSD u hdu
    have hsub0 : (M - rankOne w).rank = 0 := by omega
    exact sub_eq_zero.mp (matrix_eq_zero_of_rank_eq_zero hsub0)
  rcases hfact with ⟨v, hv, hsum⟩
  have hex_j : ∃ j : Fin m, v j u ≠ 0 := by
    by_contra hall
    push Not at hall
    apply hdu
    rw [hsum, Matrix.sum_apply]
    exact Finset.sum_eq_zero fun j _ => by simp [rankOne, hall j]
  obtain ⟨j₀, hj₀⟩ := hex_j
  have hsupp_sub : vecSupport w ⊆ vecSupport (v j₀) := by
    intro i hi
    rw [mem_vecSupport] at hi ⊢
    intro hvi0
    let x : ι → 𝕜 := Pi.single i (star (w u)) - Pi.single u (star (w i))
    have hwx : ∑ a : ι, star (w a) * x a = 0 := by
      by_cases hiu : i = u
      · subst hiu; simp [x]
      · simp [x, Pi.single_apply, Finset.sum_sub_distrib, mul_sub]
        ring
    have hMx0 : RCLike.re (star x ⬝ᵥ M.mulVec x) = 0 := by
      rw [hM_eq_w, star_dotProduct_rankOne_mulVec, hwx]; simp
    have hsum_nonneg : ∀ j : Fin m, 0 ≤ RCLike.re (star x ⬝ᵥ (rankOne (v j)).mulVec x) :=
      fun j => (isPSD_rankOne (v j)).2 x
    have hre_sum : ∑ j : Fin m, RCLike.re (star x ⬝ᵥ (rankOne (v j)).mulVec x) = 0 := by
      rw [← map_sum, ← dotProduct_sum]
      have hmv : ∑ j : Fin m, (rankOne (v j)).mulVec x = M.mulVec x := by
        rw [hsum, Matrix.sum_mulVec]
      rw [hmv, hMx0]
    have hj0_zero : RCLike.re (star x ⬝ᵥ (rankOne (v j₀)).mulVec x) = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun j _ => hsum_nonneg j).mp hre_sum j₀ (Finset.mem_univ j₀)
    rw [star_dotProduct_rankOne_mulVec, star_mul_self_eq_ofReal_norm_sq, RCLike.ofReal_re] at hj0_zero
    have hinner0 : ∑ a : ι, star (v j₀ a) * x a = 0 :=
      norm_eq_zero.mp (sq_eq_zero_iff.mp hj0_zero)
    by_cases hiu : i = u
    · subst hiu; exact hj₀ hvi0
    · have hcalc : ∑ a : ι, star (v j₀ a) * x a = -(star (v j₀ u) * star (w i)) := by
        simp [x, Pi.single_apply, Finset.sum_sub_distrib, mul_sub, hvi0]
      rw [hcalc, neg_eq_zero] at hinner0
      rcases mul_eq_zero.mp hinner0 with h1 | h2
      · exact hj₀ (star_eq_zero.mp h1)
      · exact hi (star_eq_zero.mp h2)
  refine ⟨fun _ => w, fun _ => (Finset.card_le_card hsupp_sub).trans (hv j₀), ?_⟩
  simpa using hM_eq_w

/-- **Universal Length Minimality Bound (All `k ≥ 1`).**
    Whenever `B ⊕ C` admits a width-`k` factorization of length `m ≤ 2`,
    `frank_k(B ⊕ C) = frank_k(B) + frank_k(C)` always holds.
    Hence any counterexample for width `k` requires length at least `3`. -/
theorem frank_directSum_of_length_le_two {ι₁ ι₂ : Type*}
    [Fintype ι₁] [Fintype ι₂] [DecidableEq ι₁] [DecidableEq ι₂]
    (k : ℕ) (B : Matrix ι₁ ι₁ 𝕜) (C : Matrix ι₂ ι₂ 𝕜)
    (hlen : frank k (Matrix.fromBlocks B 0 0 C) ≤ 2) :
    frank k (Matrix.fromBlocks B 0 0 C) = frank k B + frank k C := by
  classical
  apply le_antisymm (frank_fromBlocks_le k B C)
  refine le_sInf fun n hn => ?_
  rcases hn with ⟨m, rfl, hm⟩
  by_cases hB0 : B = 0
  · rw [hB0, frank_zero, zero_add]
    exact sInf_le ⟨m, rfl, hasWidthKFactorization_fromBlocks_right hm⟩
  · by_cases hC0 : C = 0
    · rw [hC0, frank_zero, add_zero]
      exact sInf_le ⟨m, rfl, hasWidthKFactorization_fromBlocks_left hm⟩
    · have hB_pos : 1 ≤ B.rank :=
        Nat.pos_of_ne_zero fun h0 => hB0 (matrix_eq_zero_of_rank_eq_zero h0)
      have hC_pos : 1 ≤ C.rank :=
        Nat.pos_of_ne_zero fun h0 => hC0 (matrix_eq_zero_of_rank_eq_zero h0)
      have hBC_rank : (Matrix.fromBlocks B 0 0 C).rank = B.rank + C.rank :=
        rank_fromBlocks_zero B C
      have hBC_ge2 : (2 : ℕ∞) ≤ frank k (Matrix.fromBlocks B 0 0 C) := by
        refine le_sInf fun r hr => ?_
        rcases hr with ⟨m', rfl, hm'⟩
        have hle := rank_le_of_hasWidthKFactorization hm'
        rw [hBC_rank] at hle
        exact_mod_cast (by omega : 2 ≤ m')
      have hBC_eq2 : frank k (Matrix.fromBlocks B 0 0 C) = 2 := le_antisymm hlen hBC_ge2
      have hhas2 : HasFactorWidthAtMost k (Matrix.fromBlocks B 0 0 C) := ⟨m, hm⟩
      have hnat2 : frankNat k (Matrix.fromBlocks B 0 0 C) hhas2 = 2 := by
        have h := frank_eq_coe_frankNat hhas2
        rw [hBC_eq2] at h
        exact_mod_cast h.symm
      have hw2 : HasWidthKFactorization k 2 (Matrix.fromBlocks B 0 0 C) :=
        hnat2 ▸ Nat.find_spec hhas2
      have hrank_le2 : B.rank + C.rank ≤ 2 := by
        rw [← hBC_rank]; exact rank_le_of_hasWidthKFactorization hw2
      have hBr1 : B.rank = 1 := by omega
      have hCr1 : C.rank = 1 := by omega
      have hB1 : HasWidthKFactorization k 1 B :=
        hasWidthK_one_of_rank_one hBr1 (hasWidthKFactorization_fromBlocks_left hw2)
      have hC1 : HasWidthKFactorization k 1 C :=
        hasWidthK_one_of_rank_one hCr1 (hasWidthKFactorization_fromBlocks_right hw2)
      have hle_m : 2 ≤ m := by
        have := rank_le_of_hasWidthKFactorization hm
        rw [hBC_rank] at this
        omega
      calc
        frank k B + frank k C ≤ (1 : ℕ∞) + 1 :=
          add_le_add (sInf_le ⟨1, rfl, hB1⟩) (sInf_le ⟨1, rfl, hC1⟩)
        _ = (2 : ℕ∞) := by norm_num
        _ ≤ (m : ℕ∞) := by exact_mod_cast hle_m

end FactorWidth3
