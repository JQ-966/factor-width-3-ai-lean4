import CubeFW3.BipartiteParity
import Mathlib.Topology.Order.IntermediateValue

open scoped Matrix BigOperators ComplexOrder

namespace CubeFW3

/-! ### Weighted Circular Ladders `C_m □ K_2` (`m ≥ 3`): Laplacian & Signless Gram Matrices -/

/-- Rank-one edge Laplacian `w * (e_x - e_y)(e_x - e_y)ᵀ`. -/
def edgeLap {ι : Type*} [DecidableEq ι] (w : ℝ) (x y : ι) : Matrix ι ι ℝ :=
  Matrix.of fun p q =>
    w * ((if p = x then (1 : ℝ) else 0) - (if p = y then 1 else 0)) *
        ((if q = x then (1 : ℝ) else 0) - (if q = y then 1 else 0))

/-- Rank-one signless edge Gram matrix `w * (e_x + e_y)(e_x + e_y)ᵀ`. -/
def edgeSignless {ι : Type*} [DecidableEq ι] (w : ℝ) (x y : ι) : Matrix ι ι ℝ :=
  Matrix.of fun p q =>
    w * ((if p = x then (1 : ℝ) else 0) + (if p = y then 1 else 0)) *
        ((if q = x then (1 : ℝ) else 0) + (if q = y then 1 else 0))

/-- Weighted combinatorial Laplacian `L_w(C_m □ K_2)` on vertex set `ZMod m ⊕ ZMod m`
    with top-cycle weights `α`, bottom-cycle weights `β`, and rung weights `γ`. -/
def ladderLaplacian {m : ℕ} [NeZero m] (α β γ : ZMod m → ℝ) :
    Matrix (ZMod m ⊕ ZMod m) (ZMod m ⊕ ZMod m) ℝ :=
  ∑ i : ZMod m,
    (edgeLap (α i) (Sum.inl i) (Sum.inl (i + 1)) +
     edgeLap (β i) (Sum.inr i) (Sum.inr (i + 1)) +
     edgeLap (γ i) (Sum.inl i) (Sum.inr i))

/-- Weighted unsigned incidence Gram matrix `W_w W_wᵀ` (signless Laplacian) of `C_m □ K_2`. -/
def ladderUnsignedGram {m : ℕ} [NeZero m] (α β γ : ZMod m → ℝ) :
    Matrix (ZMod m ⊕ ZMod m) (ZMod m ⊕ ZMod m) ℝ :=
  ∑ i : ZMod m,
    (edgeSignless (α i) (Sum.inl i) (Sum.inl (i + 1)) +
     edgeSignless (β i) (Sum.inr i) (Sum.inr (i + 1)) +
     edgeSignless (γ i) (Sum.inl i) (Sum.inr i))

/-- Elementary `ZMod m` arithmetic helpers for `3 ≤ m`. -/
lemma zmod_add_one_ne_self {m : ℕ} [NeZero m] (hm : 3 ≤ m) (i : ZMod m) : i + 1 ≠ i := by
  intro h
  have h1 : (1 : ZMod m) = 0 := by
    have := congr_arg (fun x => x - i) h
    simpa using this
  have : Fact (1 < m) := ⟨by omega⟩
  have hv := congr_arg ZMod.val h1
  rw [ZMod.val_one, ZMod.val_zero] at hv
  omega

lemma zmod_sub_one_ne_self {m : ℕ} [NeZero m] (hm : 3 ≤ m) (i : ZMod m) : i - 1 ≠ i := by
  intro h
  apply zmod_add_one_ne_self hm (i - 1)
  rw [sub_add_cancel]
  exact h.symm

lemma zmod_add_one_ne_sub_one {m : ℕ} [NeZero m] (hm : 3 ≤ m) (i : ZMod m) : i + 1 ≠ i - 1 := by
  intro h
  have h2 : (2 : ZMod m) = 0 := by
    have := congr_arg (fun x => x - (i - 1)) h
    have heq : (i + 1) - (i - 1) = (2 : ZMod m) := by ring
    rwa [heq, sub_self] at this
  have h2' : ((2 : ℕ) : ZMod m) = 0 := by simpa using h2
  have hdvd : m ∣ 2 := (ZMod.natCast_eq_zero_iff 2 m).mp h2'
  have hle : m ≤ 2 := Nat.le_of_dvd (by omega) hdvd
  omega

/-- Exact entry evaluation of `ladderLaplacian` for `3 ≤ m`. -/
lemma ladderLaplacian_inl_inl {m : ℕ} [NeZero m] (hm : 3 ≤ m)
    (α β γ : ZMod m → ℝ) (i j : ZMod m) :
    ladderLaplacian α β γ (Sum.inl i) (Sum.inl j) =
      if j = i then α i + α (i - 1) + γ i
      else if j = i + 1 then -α i
      else if j = i - 1 then -α (i - 1)
      else 0 := by
  have hne1 : i + 1 ≠ i := zmod_add_one_ne_self hm i
  have hne2 : i - 1 ≠ i := zmod_sub_one_ne_self hm i
  have hne3 : i + 1 ≠ i - 1 := zmod_add_one_ne_sub_one hm i
  simp only [ladderLaplacian, Matrix.sum_apply, Matrix.add_apply, edgeLap, Matrix.of_apply]
  -- Simplify each summand at (inl i, inl j)
  have hterm : ∀ k : ZMod m,
      α k * ((if (Sum.inl i : ZMod m ⊕ ZMod m) = Sum.inl k then (1 : ℝ) else 0) -
             (if (Sum.inl i : ZMod m ⊕ ZMod m) = Sum.inl (k + 1) then 1 else 0)) *
            ((if (Sum.inl j : ZMod m ⊕ ZMod m) = Sum.inl k then (1 : ℝ) else 0) -
             (if (Sum.inl j : ZMod m ⊕ ZMod m) = Sum.inl (k + 1) then 1 else 0)) +
      β k * ((if (Sum.inl i : ZMod m ⊕ ZMod m) = Sum.inr k then (1 : ℝ) else 0) -
             (if (Sum.inl i : ZMod m ⊕ ZMod m) = Sum.inr (k + 1) then 1 else 0)) *
            ((if (Sum.inl j : ZMod m ⊕ ZMod m) = Sum.inr k then (1 : ℝ) else 0) -
             (if (Sum.inl j : ZMod m ⊕ ZMod m) = Sum.inr (k + 1) then 1 else 0)) +
      γ k * ((if (Sum.inl i : ZMod m ⊕ ZMod m) = Sum.inl k then (1 : ℝ) else 0) -
             (if (Sum.inl i : ZMod m ⊕ ZMod m) = Sum.inr k then 1 else 0)) *
            ((if (Sum.inl j : ZMod m ⊕ ZMod m) = Sum.inl k then (1 : ℝ) else 0) -
             (if (Sum.inl j : ZMod m ⊕ ZMod m) = Sum.inr k then 1 else 0)) =
      (if k = i then α i * ((if j = i then (1 : ℝ) else 0) - (if j = i + 1 then 1 else 0)) +
                     γ i * (if j = i then 1 else 0) else 0) +
      (if k = i - 1 then α (i - 1) * ((if j = i then (1 : ℝ) else 0) - (if j = i - 1 then 1 else 0)) else 0) := by
    intro k
    simp only [Sum.inl.injEq, reduceCtorEq, ↓reduceIte, sub_zero, mul_zero, add_zero]
    by_cases hki : k = i
    · subst hki
      have hne_sub : ¬ (k = k - 1) := Ne.symm hne2
      have hne_add : ¬ (k = k + 1) := Ne.symm hne1
      simp only [↓reduceIte, hne_sub, hne_add, sub_zero, mul_one, add_zero]
    · by_cases hkm : k = i - 1
      · subst hkm
        have hk1 : i - 1 + 1 = i := sub_add_cancel i 1
        have hne_ik : ¬ (i = i - 1) := Ne.symm hne2
        simp only [hk1, ↓reduceIte, hne_ik, hki, zero_sub, zero_add]
        ring
      · have hik : ¬ (i = k) := Ne.symm hki
        have hik1 : ¬ (i = k + 1) := fun h => hkm (by rw [h]; ring)
        simp [hik, hik1, hki, hkm]
  rw [Finset.sum_congr rfl (fun k _ => hterm k), Finset.sum_add_distrib]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  by_cases hji : j = i
  · subst hji; simp [hne1.symm, hne2.symm]; ring
  · by_cases hjp : j = i + 1
    · subst hjp; simp [hne1, hne3]
    · by_cases hjm : j = i - 1
      · subst hjm; simp [hne2, hne3.symm]
      · simp [hji, hjp, hjm]

lemma ladderLaplacian_inr_inr {m : ℕ} [NeZero m] (hm : 3 ≤ m)
    (α β γ : ZMod m → ℝ) (i j : ZMod m) :
    ladderLaplacian α β γ (Sum.inr i) (Sum.inr j) =
      if j = i then β i + β (i - 1) + γ i
      else if j = i + 1 then -β i
      else if j = i - 1 then -β (i - 1)
      else 0 := by
  have hne1 : i + 1 ≠ i := zmod_add_one_ne_self hm i
  have hne2 : i - 1 ≠ i := zmod_sub_one_ne_self hm i
  have hne3 : i + 1 ≠ i - 1 := zmod_add_one_ne_sub_one hm i
  simp only [ladderLaplacian, Matrix.sum_apply, Matrix.add_apply, edgeLap, Matrix.of_apply]
  have hterm : ∀ k : ZMod m,
      α k * ((if (Sum.inr i : ZMod m ⊕ ZMod m) = Sum.inl k then (1 : ℝ) else 0) -
             (if (Sum.inr i : ZMod m ⊕ ZMod m) = Sum.inl (k + 1) then 1 else 0)) *
            ((if (Sum.inr j : ZMod m ⊕ ZMod m) = Sum.inl k then (1 : ℝ) else 0) -
             (if (Sum.inr j : ZMod m ⊕ ZMod m) = Sum.inl (k + 1) then 1 else 0)) +
      β k * ((if (Sum.inr i : ZMod m ⊕ ZMod m) = Sum.inr k then (1 : ℝ) else 0) -
             (if (Sum.inr i : ZMod m ⊕ ZMod m) = Sum.inr (k + 1) then 1 else 0)) *
            ((if (Sum.inr j : ZMod m ⊕ ZMod m) = Sum.inr k then (1 : ℝ) else 0) -
             (if (Sum.inr j : ZMod m ⊕ ZMod m) = Sum.inr (k + 1) then 1 else 0)) +
      γ k * ((if (Sum.inr i : ZMod m ⊕ ZMod m) = Sum.inl k then (1 : ℝ) else 0) -
             (if (Sum.inr i : ZMod m ⊕ ZMod m) = Sum.inr k then 1 else 0)) *
            ((if (Sum.inr j : ZMod m ⊕ ZMod m) = Sum.inl k then (1 : ℝ) else 0) -
             (if (Sum.inr j : ZMod m ⊕ ZMod m) = Sum.inr k then 1 else 0)) =
      (if k = i then β i * ((if j = i then (1 : ℝ) else 0) - (if j = i + 1 then 1 else 0)) +
                     γ i * (if j = i then 1 else 0) else 0) +
      (if k = i - 1 then β (i - 1) * ((if j = i then (1 : ℝ) else 0) - (if j = i - 1 then 1 else 0)) else 0) := by
    intro k
    simp only [Sum.inr.injEq, reduceCtorEq, ↓reduceIte, sub_zero, zero_sub, mul_zero, zero_add]
    by_cases hki : k = i
    · subst hki
      have hne_sub : ¬ (k = k - 1) := Ne.symm hne2
      have hne_add : ¬ (k = k + 1) := Ne.symm hne1
      simp only [↓reduceIte, hne_sub, hne_add, sub_zero, mul_one, add_zero]
      by_cases hjk : j = k
      · subst hjk; simp
      · simp [hjk]
    · by_cases hkm : k = i - 1
      · subst hkm
        have hk1 : i - 1 + 1 = i := sub_add_cancel i 1
        have hne_ik : ¬ (i = i - 1) := Ne.symm hne2
        simp only [hk1, ↓reduceIte, hne_ik, hki, zero_sub, zero_add]
        ring
      · have hik : ¬ (i = k) := Ne.symm hki
        have hik1 : ¬ (i = k + 1) := fun h => hkm (by rw [h]; ring)
        simp [hik, hik1, hki, hkm]
  rw [Finset.sum_congr rfl (fun k _ => hterm k), Finset.sum_add_distrib]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  by_cases hji : j = i
  · subst hji; simp [hne1.symm, hne2.symm]; ring
  · by_cases hjp : j = i + 1
    · subst hjp; simp [hne1, hne3]
    · by_cases hjm : j = i - 1
      · subst hjm; simp [hne2, hne3.symm]
      · simp [hji, hjp, hjm]

lemma ladderLaplacian_inl_inr {m : ℕ} [NeZero m]
    (α β γ : ZMod m → ℝ) (i j : ZMod m) :
    ladderLaplacian α β γ (Sum.inl i) (Sum.inr j) = if j = i then -γ i else 0 := by
  simp only [ladderLaplacian, Matrix.sum_apply, Matrix.add_apply, edgeLap, Matrix.of_apply]
  have hterm : ∀ k : ZMod m,
      α k * ((if (Sum.inl i : ZMod m ⊕ ZMod m) = Sum.inl k then (1 : ℝ) else 0) -
             (if (Sum.inl i : ZMod m ⊕ ZMod m) = Sum.inl (k + 1) then 1 else 0)) *
            ((if (Sum.inr j : ZMod m ⊕ ZMod m) = Sum.inl k then (1 : ℝ) else 0) -
             (if (Sum.inr j : ZMod m ⊕ ZMod m) = Sum.inl (k + 1) then 1 else 0)) +
      β k * ((if (Sum.inl i : ZMod m ⊕ ZMod m) = Sum.inr k then (1 : ℝ) else 0) -
             (if (Sum.inl i : ZMod m ⊕ ZMod m) = Sum.inr (k + 1) then 1 else 0)) *
            ((if (Sum.inr j : ZMod m ⊕ ZMod m) = Sum.inr k then (1 : ℝ) else 0) -
             (if (Sum.inr j : ZMod m ⊕ ZMod m) = Sum.inr (k + 1) then 1 else 0)) +
      γ k * ((if (Sum.inl i : ZMod m ⊕ ZMod m) = Sum.inl k then (1 : ℝ) else 0) -
             (if (Sum.inl i : ZMod m ⊕ ZMod m) = Sum.inr k then 1 else 0)) *
            ((if (Sum.inr j : ZMod m ⊕ ZMod m) = Sum.inl k then (1 : ℝ) else 0) -
             (if (Sum.inr j : ZMod m ⊕ ZMod m) = Sum.inr k then 1 else 0)) =
      if k = i then (if j = i then -γ i else 0) else 0 := by
    intro k
    simp only [Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq, ↓reduceIte, sub_zero, zero_sub,
      mul_zero, zero_mul, add_zero, zero_add]
    by_cases hki : k = i
    · subst hki
      by_cases hjk : j = k <;> simp [hjk]
    · have hik : ¬ (i = k) := Ne.symm hki
      simp [hki, hik]
  rw [Finset.sum_congr rfl (fun k _ => hterm k)]
  simp

lemma ladderLaplacian_inr_inl {m : ℕ} [NeZero m]
    (α β γ : ZMod m → ℝ) (i j : ZMod m) :
    ladderLaplacian α β γ (Sum.inr i) (Sum.inl j) = if j = i then -γ i else 0 := by
  simp only [ladderLaplacian, Matrix.sum_apply, Matrix.add_apply, edgeLap, Matrix.of_apply]
  have hterm : ∀ k : ZMod m,
      α k * ((if (Sum.inr i : ZMod m ⊕ ZMod m) = Sum.inl k then (1 : ℝ) else 0) -
             (if (Sum.inr i : ZMod m ⊕ ZMod m) = Sum.inl (k + 1) then 1 else 0)) *
            ((if (Sum.inl j : ZMod m ⊕ ZMod m) = Sum.inl k then (1 : ℝ) else 0) -
             (if (Sum.inl j : ZMod m ⊕ ZMod m) = Sum.inl (k + 1) then 1 else 0)) +
      β k * ((if (Sum.inr i : ZMod m ⊕ ZMod m) = Sum.inr k then (1 : ℝ) else 0) -
             (if (Sum.inr i : ZMod m ⊕ ZMod m) = Sum.inr (k + 1) then 1 else 0)) *
            ((if (Sum.inl j : ZMod m ⊕ ZMod m) = Sum.inr k then (1 : ℝ) else 0) -
             (if (Sum.inl j : ZMod m ⊕ ZMod m) = Sum.inr (k + 1) then 1 else 0)) +
      γ k * ((if (Sum.inr i : ZMod m ⊕ ZMod m) = Sum.inl k then (1 : ℝ) else 0) -
             (if (Sum.inr i : ZMod m ⊕ ZMod m) = Sum.inr k then 1 else 0)) *
            ((if (Sum.inl j : ZMod m ⊕ ZMod m) = Sum.inl k then (1 : ℝ) else 0) -
             (if (Sum.inl j : ZMod m ⊕ ZMod m) = Sum.inr k then 1 else 0)) =
      if k = i then (if j = i then -γ i else 0) else 0 := by
    intro k
    simp only [Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq, ↓reduceIte, sub_zero, zero_sub,
      mul_zero, zero_mul, add_zero, zero_add]
    by_cases hki : k = i
    · subst hki
      by_cases hjk : j = k <;> simp [hjk]
    · have hik : ¬ (i = k) := Ne.symm hki
      simp [hki, hik]
  rw [Finset.sum_congr rfl (fun k _ => hterm k)]
  simp

/-! ### Part 1: 1D Möbius Fixed Point & Arbitrary-Weight Circular Ladder Upper Bound (Theorem 1.3) -/

/-- One step of the 1D Möbius recursion on `[-1, 0]` for face `i`. -/
noncomputable def mobiusStep (α_i β_prev β_i γ_i b : ℝ) : ℝ :=
  let a := (γ_i - β_prev * b) / α_i;
  let x := α_i * a / (1 + a);
  -(x / (β_i + x))

lemma mobiusStep_mem_Ioo {α_i β_prev β_i γ_i b : ℝ}
    (hα : 0 < α_i) (hβp : 0 < β_prev) (hβ : 0 < β_i) (hγ : 0 < γ_i)
    (hb : b ∈ Set.Icc (-1 : ℝ) 0) :
    mobiusStep α_i β_prev β_i γ_i b ∈ Set.Ioo (-1 : ℝ) 0 := by
  dsimp only [mobiusStep]
  have hnum : 0 < γ_i - β_prev * b := by
    have : β_prev * b ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (le_of_lt hβp) hb.2
    linarith
  have ha : 0 < (γ_i - β_prev * b) / α_i := div_pos hnum hα
  have ha1 : 0 < 1 + (γ_i - β_prev * b) / α_i := by linarith
  have hx : 0 < α_i * ((γ_i - β_prev * b) / α_i) / (1 + (γ_i - β_prev * b) / α_i) :=
    div_pos (mul_pos hα ha) ha1
  have hden : 0 < β_i + α_i * ((γ_i - β_prev * b) / α_i) / (1 + (γ_i - β_prev * b) / α_i) := by
    linarith
  have hfrac_pos : 0 < (α_i * ((γ_i - β_prev * b) / α_i) / (1 + (γ_i - β_prev * b) / α_i)) /
      (β_i + α_i * ((γ_i - β_prev * b) / α_i) / (1 + (γ_i - β_prev * b) / α_i)) :=
    div_pos hx hden
  have hfrac_lt : (α_i * ((γ_i - β_prev * b) / α_i) / (1 + (γ_i - β_prev * b) / α_i)) /
      (β_i + α_i * ((γ_i - β_prev * b) / α_i) / (1 + (γ_i - β_prev * b) / α_i)) < 1 :=
    (div_lt_one hden).mpr (by linarith)
  constructor <;> linarith

lemma mobiusStep_continuousOn {α_i β_prev β_i γ_i : ℝ}
    (hα : 0 < α_i) (hβp : 0 < β_prev) (hβ : 0 < β_i) (hγ : 0 < γ_i) :
    ContinuousOn (mobiusStep α_i β_prev β_i γ_i) (Set.Icc (-1 : ℝ) 0) := by
  let aFn : ℝ → ℝ := fun b => (γ_i - β_prev * b) / α_i
  let xFn : ℝ → ℝ := fun b => α_i * aFn b / (1 + aFn b)
  have ha_cont : ContinuousOn aFn (Set.Icc (-1 : ℝ) 0) := by
    refine ContinuousOn.div_const ?_ α_i
    exact continuousOn_const.sub (continuousOn_const.mul continuousOn_id)
  have ha_pos : ∀ b ∈ Set.Icc (-1 : ℝ) 0, 0 < aFn b := fun b hb => by
    have : β_prev * b ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (le_of_lt hβp) hb.2
    exact div_pos (by linarith) hα
  have hx_cont : ContinuousOn xFn (Set.Icc (-1 : ℝ) 0) := by
    refine ContinuousOn.div (continuousOn_const.mul ha_cont) (continuousOn_const.add ha_cont) ?_
    intro b hb
    exact ne_of_gt (add_pos zero_lt_one (ha_pos b hb))
  have hx_pos : ∀ b ∈ Set.Icc (-1 : ℝ) 0, 0 < xFn b := fun b hb =>
    div_pos (mul_pos hα (ha_pos b hb)) (add_pos zero_lt_one (ha_pos b hb))
  change ContinuousOn (fun b => -(xFn b / (β_i + xFn b))) (Set.Icc (-1 : ℝ) 0)
  refine ContinuousOn.neg (ContinuousOn.div hx_cont (continuousOn_const.add hx_cont) ?_)
  intro b hb
  exact ne_of_gt (add_pos hβ (hx_pos b hb))

/-- Prefix composition `T_{k-1} ∘ ⋯ ∘ T_0` along the circular ladder. -/
noncomputable def mobiusPrefix {m : ℕ} [NeZero m] (α β γ : ZMod m → ℝ) : ℕ → ℝ → ℝ
  | 0, b => b
  | k + 1, b =>
      mobiusStep (α (k : ZMod m)) (β ((k : ZMod m) - 1)) (β (k : ZMod m)) (γ (k : ZMod m))
        (mobiusPrefix α β γ k b)

lemma mobiusPrefix_mapsTo_Icc {m : ℕ} [NeZero m] {α β γ : ZMod m → ℝ}
    (hα : ∀ i, 0 < α i) (hβ : ∀ i, 0 < β i) (hγ : ∀ i, 0 < γ i) :
    ∀ k : ℕ, Set.MapsTo (mobiusPrefix α β γ k) (Set.Icc (-1 : ℝ) 0) (Set.Icc (-1 : ℝ) 0)
  | 0 => fun _ hb => hb
  | k + 1 => fun b hb => by
      have hprev := mobiusPrefix_mapsTo_Icc hα hβ hγ k hb
      have hstep := mobiusStep_mem_Ioo (hα (k : ZMod m)) (hβ ((k : ZMod m) - 1))
        (hβ (k : ZMod m)) (hγ (k : ZMod m)) hprev
      exact ⟨le_of_lt hstep.1, le_of_lt hstep.2⟩

lemma mobiusPrefix_mem_Ioo_succ {m : ℕ} [NeZero m] {α β γ : ZMod m → ℝ}
    (hα : ∀ i, 0 < α i) (hβ : ∀ i, 0 < β i) (hγ : ∀ i, 0 < γ i)
    (k : ℕ) {b : ℝ} (hb : b ∈ Set.Icc (-1 : ℝ) 0) :
    mobiusPrefix α β γ (k + 1) b ∈ Set.Ioo (-1 : ℝ) 0 :=
  mobiusStep_mem_Ioo (hα _) (hβ _) (hβ _) (hγ _) (mobiusPrefix_mapsTo_Icc hα hβ hγ k hb)

lemma mobiusPrefix_continuousOn {m : ℕ} [NeZero m] {α β γ : ZMod m → ℝ}
    (hα : ∀ i, 0 < α i) (hβ : ∀ i, 0 < β i) (hγ : ∀ i, 0 < γ i) :
    ∀ k : ℕ, ContinuousOn (mobiusPrefix α β γ k) (Set.Icc (-1 : ℝ) 0)
  | 0 => continuousOn_id
  | k + 1 =>
      (mobiusStep_continuousOn (hα _) (hβ _) (hβ _) (hγ _)).comp
        (mobiusPrefix_continuousOn hα hβ hγ k)
        (mobiusPrefix_mapsTo_Icc hα hβ hγ k)

/-- Existence of a cyclic fixed-point sequence `a_i > 0`, `b_i ∈ (-1, 0)` satisfying both
    the rung equation `α_i a_i + β_{i-1} b_{i-1} = γ_i` and the face-diagonal cancellation
    `α_i a_i / (1 + a_i) + β_i b_i / (1 + b_i) = 0` for all `i : ZMod m`. -/
lemma exists_cyclic_mobius_params {m : ℕ} [NeZero m] (hm : 3 ≤ m)
    {α β γ : ZMod m → ℝ}
    (hα : ∀ i, 0 < α i) (hβ : ∀ i, 0 < β i) (hγ : ∀ i, 0 < γ i) :
    ∃ a b : ZMod m → ℝ,
      (∀ i, 0 < a i) ∧
      (∀ i, -1 < b i ∧ b i < 0) ∧
      (∀ i, α i * a i + β (i - 1) * b (i - 1) = γ i) ∧
      (∀ i, α i * a i / (1 + a i) + β i * b i / (1 + b i) = 0) := by
  let F : ℝ → ℝ := mobiusPrefix α β γ m
  let g : ℝ → ℝ := fun x => F x - x
  have hm_pos : 1 ≤ m := by omega
  have hF_Ioo : ∀ x ∈ Set.Icc (-1 : ℝ) 0, F x ∈ Set.Ioo (-1 : ℝ) 0 := by
    intro x hx
    have hstep := mobiusPrefix_mem_Ioo_succ hα hβ hγ (m - 1) hx
    have hmeq : m - 1 + 1 = m := by omega
    rwa [hmeq] at hstep
  have hg_cont : ContinuousOn g (Set.Icc (-1 : ℝ) 0) :=
    (mobiusPrefix_continuousOn hα hβ hγ m).sub continuousOn_id
  have hg_neg1 : 0 < g (-1) := by
    have h := hF_Ioo (-1) ⟨le_refl _, by norm_num⟩
    dsimp only [g]; linarith [h.1]
  have hg_0 : g 0 < 0 := by
    have h := hF_Ioo 0 ⟨by norm_num, le_refl _⟩
    dsimp only [g]; linarith [h.2]
  have hzero_mem : (0 : ℝ) ∈ Set.Icc (g 0) (g (-1)) := ⟨le_of_lt hg_0, le_of_lt hg_neg1⟩
  have hivt := intermediate_value_Icc' (a := (-1 : ℝ)) (b := 0) (by norm_num) hg_cont hzero_mem
  rcases hivt with ⟨b₀, hb₀_Icc, hg_b₀⟩
  have hfix : mobiusPrefix α β γ m b₀ = b₀ := by
    dsimp only [g, F] at hg_b₀; linarith
  -- Define cyclic sequence b(i) = mobiusPrefix (i.val + 1) b₀
  let b : ZMod m → ℝ := fun i => mobiusPrefix α β γ (i.val + 1) b₀
  let a : ZMod m → ℝ := fun i => (γ i - β (i - 1) * b (i - 1)) / α i
  have hb_Ioo : ∀ i : ZMod m, -1 < b i ∧ b i < 0 := fun i =>
    mobiusPrefix_mem_Ioo_succ hα hβ hγ i.val hb₀_Icc
  have hb_prev : ∀ i : ZMod m, b (i - 1) = mobiusPrefix α β γ i.val b₀ := by
    intro i
    dsimp only [b]
    by_cases hi0 : i.val = 0
    · have hi_eq : i = 0 := by
        rw [← ZMod.natCast_zmod_val i, hi0]; simp
      subst hi_eq
      have hneg1_val : ((-1 : ZMod m)).val = m - 1 := by
        have heq : (-1 : ZMod m) = ((m - 1 : ℕ) : ZMod m) := by
          rw [Nat.cast_sub (by omega), ZMod.natCast_self, zero_sub, Nat.cast_one]
        rw [heq, ZMod.val_natCast_of_lt (by omega)]
      have hsub0 : (0 : ZMod m) - 1 = -1 := by ring
      rw [hsub0, hneg1_val, ZMod.val_zero]
      have hmeq : m - 1 + 1 = m := by omega
      rw [hmeq, hfix]
      rfl
    · have hsub_val : (i - 1).val = i.val - 1 := by
        have hlt : i.val < m := ZMod.val_lt i
        have h1lt : 1 ≤ i.val := by omega
        have heq : (i - 1 : ZMod m) = ((i.val - 1 : ℕ) : ZMod m) := by
          rw [Nat.cast_sub h1lt, ZMod.natCast_zmod_val, Nat.cast_one]
        rw [heq, ZMod.val_natCast_of_lt (by omega)]
      rw [hsub_val]
      have : i.val - 1 + 1 = i.val := by omega
      rw [this]
  have hb_rec : ∀ i : ZMod m, b i = mobiusStep (α i) (β (i - 1)) (β i) (γ i) (b (i - 1)) := by
    intro i
    rw [hb_prev i]
    dsimp only [b, mobiusPrefix]
    rw [ZMod.natCast_zmod_val]
  have ha_pos : ∀ i : ZMod m, 0 < a i := fun i => by
    dsimp only [a]
    have hbi := (hb_Ioo (i - 1)).2
    have hmul : β (i - 1) * b (i - 1) < 0 := mul_neg_of_pos_of_neg (hβ (i - 1)) hbi
    exact div_pos (by linarith [hγ i]) (hα i)
  refine ⟨a, b, ha_pos, hb_Ioo, ?_, ?_⟩
  · intro i
    dsimp only [a]
    have hαne : α i ≠ 0 := ne_of_gt (hα i)
    field_simp [hαne]
    ring
  · intro i
    have hbi_eq := hb_rec i
    dsimp only [mobiusStep] at hbi_eq
    change b i = -(α i * a i / (1 + a i) / (β i + α i * a i / (1 + a i))) at hbi_eq
    set x := α i * a i / (1 + a i)
    have hx_pos : 0 < x := div_pos (mul_pos (hα i) (ha_pos i)) (by linarith [ha_pos i])
    have hden1 : β i + x ≠ 0 := ne_of_gt (by linarith [hβ i])
    have hden2 : 1 + b i ≠ 0 := ne_of_gt (by linarith [(hb_Ioo i).1])
    have hβne : β i ≠ 0 := ne_of_gt (hβ i)
    rw [hbi_eq]
    field_simp [hden1, hβne]
    ring

/-- **Theorem 1.3 (Upper Bound for Arbitrary Positive-Weighted Circular Ladders, `m ≥ 3`):**
    For every `m ≥ 3` and every positive edge-weight assignment `(α, β, γ > 0)` on `C_m □ K_2`,
    the weighted Laplacian `L_w(C_m □ K_2)` admits a real width-`3` factorization of length `2 * m`! -/
theorem weighted_circular_ladder_width3_factorization {m : ℕ} [NeZero m] (hm : 3 ≤ m)
    {α β γ : ZMod m → ℝ}
    (hα : ∀ i, 0 < α i) (hβ : ∀ i, 0 < β i) (hγ : ∀ i, 0 < γ i) :
    HasWidthKFactorization 3 (2 * m) (ladderLaplacian α β γ) := by
  obtain ⟨a, b, ha_pos, hb_Ioo, hrung, hcancel⟩ :=
    exists_cyclic_mobius_params hm hα hβ hγ
  -- Build 2*m vectors indexed by `ZMod m ⊕ ZMod m`, then reindex via `(ZMod m ⊕ ZMod m) ≃ Fin (2 * m)`.
  let r : ZMod m → ℝ := fun i => Real.sqrt (α i / (1 + a i))
  let s : ZMod m → ℝ := fun i => Real.sqrt (β i / (1 + b i))
  have hr_sq : ∀ i, r i * r i = α i / (1 + a i) := fun i =>
    Real.mul_self_sqrt (le_of_lt (div_pos (hα i) (by linarith [ha_pos i])))
  have hs_sq : ∀ i, s i * s i = β i / (1 + b i) := fun i =>
    Real.mul_self_sqrt (le_of_lt (div_pos (hβ i) (by linarith [(hb_Ioo i).1])))
  let pVec : ZMod m → (ZMod m ⊕ ZMod m → ℝ) := fun i z =>
    r i * ((if z = Sum.inl i then 1 + a i else 0) -
           (if z = Sum.inl (i + 1) then 1 else 0) -
           (if z = Sum.inr i then a i else 0))
  let qVec : ZMod m → (ZMod m ⊕ ZMod m → ℝ) := fun i z =>
    s i * (-(if z = Sum.inr i then (1 : ℝ) else 0) +
            (if z = Sum.inr (i + 1) then 1 + b i else 0) -
            (if z = Sum.inl (i + 1) then b i else 0))
  -- Support ≤ 3 for every pVec i and qVec i
  have hp_supp : ∀ i, (vecSupport (pVec i)).card ≤ 3 := fun i => by
    have hsub : vecSupport (pVec i) ⊆ {Sum.inl i, Sum.inl (i + 1), Sum.inr i} := by
      intro z hz
      rw [mem_vecSupport] at hz
      simp only [Finset.mem_insert, Finset.mem_singleton]
      by_contra hnot
      push Not at hnot
      exact hz (by simp [pVec, hnot.1, hnot.2.1, hnot.2.2])
    exact (Finset.card_le_card hsub).trans (by
      calc ({Sum.inl i, Sum.inl (i + 1), Sum.inr i} : Finset (ZMod m ⊕ ZMod m)).card
          ≤ ({Sum.inl (i + 1), Sum.inr i} : Finset _).card + 1 := Finset.card_insert_le _ _
        _ ≤ 2 + 1 := Nat.add_le_add_right Finset.card_le_two 1
        _ = 3 := rfl)
  have hq_supp : ∀ i, (vecSupport (qVec i)).card ≤ 3 := fun i => by
    have hsub : vecSupport (qVec i) ⊆ {Sum.inr i, Sum.inr (i + 1), Sum.inl (i + 1)} := by
      intro z hz
      rw [mem_vecSupport] at hz
      simp only [Finset.mem_insert, Finset.mem_singleton]
      by_contra hnot
      push Not at hnot
      exact hz (by simp [qVec, hnot.1, hnot.2.1, hnot.2.2])
    exact (Finset.card_le_card hsub).trans (by
      calc ({Sum.inr i, Sum.inr (i + 1), Sum.inl (i + 1)} : Finset (ZMod m ⊕ ZMod m)).card
          ≤ ({Sum.inr (i + 1), Sum.inl (i + 1)} : Finset _).card + 1 := Finset.card_insert_le _ _
        _ ≤ 2 + 1 := Nat.add_le_add_right Finset.card_le_two 1
        _ = 3 := rfl)
  -- Key matrix sum identity: ladderLaplacian = ∑ i, (rankOne (pVec i) + rankOne (qVec i))
  have hsum_eq : ladderLaplacian α β γ = ∑ i : ZMod m, (rankOne (pVec i) + rankOne (qVec i)) := by
    ext x y
    simp only [Matrix.sum_apply, Matrix.add_apply, rankOne_apply, star_trivial]
    -- Helper algebraic identities for diagonals and face cancellation
    have hdiag_u : ∀ i : ZMod m,
        α i / (1 + a i) * ((1 + a i) * (1 + a i)) +
        α (i - 1) / (1 + a (i - 1)) +
        β (i - 1) / (1 + b (i - 1)) * (b (i - 1) * b (i - 1)) =
        α i + α (i - 1) + γ i := fun i => by
      have ha1 : 1 + a i ≠ 0 := ne_of_gt (by linarith [ha_pos i])
      have ham1 : 1 + a (i - 1) ≠ 0 := ne_of_gt (by linarith [ha_pos (i - 1)])
      have hbm1 : 1 + b (i - 1) ≠ 0 := ne_of_gt (by linarith [(hb_Ioo (i - 1)).1])
      have hc := hcancel (i - 1)
      have hr := hrung i
      have h1 : α i / (1 + a i) * ((1 + a i) * (1 + a i)) = α i + α i * a i := by
        field_simp [ha1]
      have h2 : β (i - 1) / (1 + b (i - 1)) * (b (i - 1) * b (i - 1)) =
          β (i - 1) * b (i - 1) - β (i - 1) * b (i - 1) / (1 + b (i - 1)) := by
        field_simp [hbm1]; ring
      have h3 : α (i - 1) / (1 + a (i - 1)) + α (i - 1) * a (i - 1) / (1 + a (i - 1)) = α (i - 1) := by
        field_simp [ham1]
      linarith
    have hdiag_v : ∀ i : ZMod m,
        α i / (1 + a i) * (a i * a i) +
        β i / (1 + b i) +
        β (i - 1) / (1 + b (i - 1)) * ((1 + b (i - 1)) * (1 + b (i - 1))) =
        β i + β (i - 1) + γ i := fun i => by
      have ha1 : 1 + a i ≠ 0 := ne_of_gt (by linarith [ha_pos i])
      have hb1 : 1 + b i ≠ 0 := ne_of_gt (by linarith [(hb_Ioo i).1])
      have hbm1 : 1 + b (i - 1) ≠ 0 := ne_of_gt (by linarith [(hb_Ioo (i - 1)).1])
      have hc := hcancel i
      have hr := hrung i
      have h1 : α i / (1 + a i) * (a i * a i) = α i * a i - α i * a i / (1 + a i) := by
        field_simp [ha1]; ring
      have h2 : β (i - 1) / (1 + b (i - 1)) * ((1 + b (i - 1)) * (1 + b (i - 1))) =
          β (i - 1) + β (i - 1) * b (i - 1) := by
        field_simp [hbm1]
      have h3 : β i / (1 + b i) + β i * b i / (1 + b i) = β i := by
        field_simp [hb1]
      linarith
    cases x with
    | inl i =>
      cases y with
      | inl j =>
        rw [ladderLaplacian_inl_inl hm]
        have hne1 : i + 1 ≠ i := zmod_add_one_ne_self hm i
        have hne2 : i - 1 ≠ i := zmod_sub_one_ne_self hm i
        have hne3 : i + 1 ≠ i - 1 := zmod_add_one_ne_sub_one hm i
        have hterm : ∀ k : ZMod m, pVec k (Sum.inl i) * pVec k (Sum.inl j) +
            qVec k (Sum.inl i) * qVec k (Sum.inl j) =
            (if k = i then r i * r i * ((1 + a i) * ((if j = i then 1 + a i else 0) -
                (if j = i + 1 then 1 else 0))) else 0) +
            (if k = i - 1 then r (i - 1) * r (i - 1) * (-((if j = i - 1 then 1 + a (i - 1) else 0) -
                (if j = i then 1 else 0))) +
                s (i - 1) * s (i - 1) * (if j = i then b (i - 1) * b (i - 1) else 0) else 0) := by
          intro k
          simp only [pVec, qVec, Sum.inl.injEq, reduceCtorEq, ↓reduceIte, sub_zero]
          by_cases hki : k = i
          · subst hki
            have hne_sub : ¬ (k = k - 1) := Ne.symm hne2
            have hne_add : ¬ (k = k + 1) := Ne.symm hne1
            simp only [↓reduceIte, hne_sub, hne_add, sub_zero, add_zero]
            ring
          · by_cases hkm : k = i - 1
            · subst hkm
              have hk1 : i - 1 + 1 = i := sub_add_cancel i 1
              have hne_ik : ¬ (i = i - 1) := Ne.symm hne2
              simp only [hk1, ↓reduceIte, hne_ik, hki, zero_sub]
              by_cases hji : j = i
              · subst hji; simp [hne_ik]; ring
              · simp [hji]; split_ifs <;> ring
            · have hik : ¬ (i = k) := Ne.symm hki
              have hik1 : ¬ (i = k + 1) := fun h => hkm (by rw [h]; ring)
              simp [hik, hik1, hki, hkm]
        rw [Finset.sum_congr rfl (fun k _ => hterm k), Finset.sum_add_distrib]
        simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, hr_sq, hs_sq]
        by_cases hji : j = i
        · subst hji; simp only [↓reduceIte, hne1.symm, hne2.symm, sub_zero, zero_sub, neg_neg, mul_one]
          linarith [hdiag_u j]
        · by_cases hjp : j = i + 1
          · subst hjp
            have ha1 : 1 + a i ≠ 0 := ne_of_gt (by linarith [ha_pos i])
            simp only [hne1, hne3, ↓reduceIte, zero_sub, sub_zero, mul_neg, mul_one, neg_zero]
            field_simp [ha1]; ring
          · by_cases hjm : j = i - 1
            · subst hjm
              have ham1 : 1 + a (i - 1) ≠ 0 := ne_of_gt (by linarith [ha_pos (i - 1)])
              simp only [hne2, hne3.symm, ↓reduceIte, sub_zero, mul_zero, zero_add, add_zero]
              field_simp [ham1]
            · simp [hji, hjp, hjm]
      | inr j =>
        rw [ladderLaplacian_inl_inr]
        have hne1 : i + 1 ≠ i := zmod_add_one_ne_self hm i
        have hne2 : i - 1 ≠ i := zmod_sub_one_ne_self hm i
        have hterm : ∀ k : ZMod m, pVec k (Sum.inl i) * pVec k (Sum.inr j) +
            qVec k (Sum.inl i) * qVec k (Sum.inr j) =
            (if k = i then (if j = i then -(r i * r i * (1 + a i) * a i) else 0) else 0) +
            (if k = i - 1 then
              (if j = i - 1 then r (i - 1) * r (i - 1) * a (i - 1) + s (i - 1) * s (i - 1) * b (i - 1)
               else 0) +
              (if j = i then -(s (i - 1) * s (i - 1) * (1 + b (i - 1)) * b (i - 1)) else 0) else 0) := by
          intro k
          simp only [pVec, qVec, Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq, ↓reduceIte,
            sub_zero, zero_sub, add_zero]
          by_cases hki : k = i
          · subst hki
            have hne_sub : ¬ (k = k - 1) := Ne.symm hne2
            have hne_add : ¬ (k = k + 1) := Ne.symm hne1
            simp only [↓reduceIte, hne_sub, hne_add, sub_zero, add_zero, neg_zero, mul_zero]
            by_cases hjk : j = k <;> simp [hjk]; ring
          · by_cases hkm : k = i - 1
            · subst hkm
              have hk1 : i - 1 + 1 = i := sub_add_cancel i 1
              have hne_ik : ¬ (i = i - 1) := Ne.symm hne2
              simp only [hk1, ↓reduceIte, hne_ik, hki, zero_sub]
              by_cases hji : j = i
              · subst hji; simp [hne_ik]; ring
              · by_cases hjm : j = i - 1
                · subst hjm; simp [hne2]; ring
                · simp [hji, hjm]
            · have hik : ¬ (i = k) := Ne.symm hki
              have hik1 : ¬ (i = k + 1) := fun h => hkm (by rw [h]; ring)
              simp [hik, hik1, hki, hkm]
        rw [Finset.sum_congr rfl (fun k _ => hterm k), Finset.sum_add_distrib]
        simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, hr_sq, hs_sq]
        by_cases hji : j = i
        · subst hji
          have ha1 : 1 + a j ≠ 0 := ne_of_gt (by linarith [ha_pos j])
          have hbm1 : 1 + b (j - 1) ≠ 0 := ne_of_gt (by linarith [(hb_Ioo (j - 1)).1])
          simp only [↓reduceIte, hne2.symm, zero_add]
          have h1 : α j / (1 + a j) * (1 + a j) * a j = α j * a j := by field_simp [ha1]
          have h2 : β (j - 1) / (1 + b (j - 1)) * (1 + b (j - 1)) * b (j - 1) =
              β (j - 1) * b (j - 1) := by field_simp [hbm1]
          rw [h1, h2]
          linarith [hrung j]
        · by_cases hjm : j = i - 1
          · subst hjm
            simp only [hne2, ↓reduceIte, zero_add, add_zero]
            have hc := hcancel (i - 1)
            have h1 : α (i - 1) / (1 + a (i - 1)) * a (i - 1) = α (i - 1) * a (i - 1) / (1 + a (i - 1)) := by ring
            have h2 : β (i - 1) / (1 + b (i - 1)) * b (i - 1) = β (i - 1) * b (i - 1) / (1 + b (i - 1)) := by ring
            linarith
          · simp [hji, hjm]
    | inr i =>
      cases y with
      | inl j =>
        rw [ladderLaplacian_inr_inl]
        have hne1 : i + 1 ≠ i := zmod_add_one_ne_self hm i
        have hne2 : i - 1 ≠ i := zmod_sub_one_ne_self hm i
        have hterm : ∀ k : ZMod m, pVec k (Sum.inr i) * pVec k (Sum.inl j) +
            qVec k (Sum.inr i) * qVec k (Sum.inl j) =
            (if k = i then
              (if j = i then -(r i * r i * (1 + a i) * a i) else 0) +
              (if j = i + 1 then r i * r i * a i + s i * s i * b i else 0) else 0) +
            (if k = i - 1 then
              (if j = i then -(s (i - 1) * s (i - 1) * (1 + b (i - 1)) * b (i - 1)) else 0) else 0) := by
          intro k
          simp only [pVec, qVec, Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq, ↓reduceIte,
            sub_zero, zero_sub, add_zero]
          by_cases hki : k = i
          · subst hki
            have hne_sub : ¬ (k = k - 1) := Ne.symm hne2
            have hne_add : ¬ (k = k + 1) := Ne.symm hne1
            simp only [↓reduceIte, hne_sub, hne_add, add_zero]
            by_cases hjk : j = k
            · subst hjk; simp [hne1.symm]; ring
            · by_cases hjp : j = k + 1
              · subst hjp; simp [hne1]; ring
              · simp [hjk, hjp]
          · by_cases hkm : k = i - 1
            · subst hkm
              have hk1 : i - 1 + 1 = i := sub_add_cancel i 1
              have hne_ik : ¬ (i = i - 1) := Ne.symm hne2
              simp only [hk1, ↓reduceIte, hne_ik, hki, zero_add, neg_zero, mul_zero]
              by_cases hji : j = i <;> simp [hji]; ring
            · have hik : ¬ (i = k) := Ne.symm hki
              have hik1 : ¬ (i = k + 1) := fun h => hkm (by rw [h]; ring)
              simp [hik, hik1, hki, hkm]
        rw [Finset.sum_congr rfl (fun k _ => hterm k), Finset.sum_add_distrib]
        simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, hr_sq, hs_sq]
        by_cases hji : j = i
        · subst hji
          have ha1 : 1 + a j ≠ 0 := ne_of_gt (by linarith [ha_pos j])
          have hbm1 : 1 + b (j - 1) ≠ 0 := ne_of_gt (by linarith [(hb_Ioo (j - 1)).1])
          simp only [↓reduceIte, hne1.symm, add_zero]
          have h1 : α j / (1 + a j) * (1 + a j) * a j = α j * a j := by field_simp [ha1]
          have h2 : β (j - 1) / (1 + b (j - 1)) * (1 + b (j - 1)) * b (j - 1) =
              β (j - 1) * b (j - 1) := by field_simp [hbm1]
          rw [h1, h2]
          linarith [hrung j]
        · by_cases hjp : j = i + 1
          · subst hjp
            simp only [hne1, ↓reduceIte, zero_add, add_zero]
            have hc := hcancel i
            have h1 : α i / (1 + a i) * a i = α i * a i / (1 + a i) := by ring
            have h2 : β i / (1 + b i) * b i = β i * b i / (1 + b i) := by ring
            linarith
          · simp [hji, hjp]
      | inr j =>
        rw [ladderLaplacian_inr_inr hm]
        have hne1 : i + 1 ≠ i := zmod_add_one_ne_self hm i
        have hne2 : i - 1 ≠ i := zmod_sub_one_ne_self hm i
        have hne3 : i + 1 ≠ i - 1 := zmod_add_one_ne_sub_one hm i
        have hterm : ∀ k : ZMod m, pVec k (Sum.inr i) * pVec k (Sum.inr j) +
            qVec k (Sum.inr i) * qVec k (Sum.inr j) =
            (if k = i then
              r i * r i * (if j = i then a i * a i else 0) +
              s i * s i * ((if j = i then (1 : ℝ) else 0) - (if j = i + 1 then 1 + b i else 0)) else 0) +
            (if k = i - 1 then
              s (i - 1) * s (i - 1) * ((1 + b (i - 1)) * (-(if j = i - 1 then (1 : ℝ) else 0) +
                (if j = i then 1 + b (i - 1) else 0))) else 0) := by
          intro k
          simp only [pVec, qVec, Sum.inr.injEq, reduceCtorEq, ↓reduceIte, sub_zero, zero_sub]
          by_cases hki : k = i
          · subst hki
            have hne_sub : ¬ (k = k - 1) := Ne.symm hne2
            have hne_add : ¬ (k = k + 1) := Ne.symm hne1
            simp only [↓reduceIte, hne_sub, hne_add, add_zero]
            by_cases hjk : j = k
            · subst hjk; simp [hne1.symm]; ring
            · simp [hjk]; split_ifs <;> ring
          · by_cases hkm : k = i - 1
            · subst hkm
              have hk1 : i - 1 + 1 = i := sub_add_cancel i 1
              have hne_ik : ¬ (i = i - 1) := Ne.symm hne2
              simp only [hk1, ↓reduceIte, hne_ik, hki, zero_add, neg_zero, mul_zero]
              ring
            · have hik : ¬ (i = k) := Ne.symm hki
              have hik1 : ¬ (i = k + 1) := fun h => hkm (by rw [h]; ring)
              simp [hik, hik1, hki, hkm]
        rw [Finset.sum_congr rfl (fun k _ => hterm k), Finset.sum_add_distrib]
        simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, hr_sq, hs_sq]
        by_cases hji : j = i
        · subst hji; simp only [↓reduceIte, hne1.symm, hne2.symm, sub_zero, neg_zero, zero_add, mul_one]
          linarith [hdiag_v j]
        · by_cases hjp : j = i + 1
          · subst hjp
            have hb1 : 1 + b i ≠ 0 := ne_of_gt (by linarith [(hb_Ioo i).1])
            simp only [hne1, hne3, ↓reduceIte, mul_zero, zero_add, zero_sub, mul_neg, neg_zero, add_zero]
            field_simp [hb1]
          · by_cases hjm : j = i - 1
            · subst hjm
              have hbm1 : 1 + b (i - 1) ≠ 0 := ne_of_gt (by linarith [(hb_Ioo (i - 1)).1])
              simp only [hne2, hne3.symm, ↓reduceIte, mul_zero, sub_zero, add_zero, zero_add, mul_neg, mul_one]
              field_simp [hbm1]
            · simp [hji, hjp, hjm]
  -- Reindex `ZMod m ⊕ ZMod m` to `Fin (2 * m)` via `Fintype.equivFinOfCardEq`
  have hcard : Fintype.card (ZMod m ⊕ ZMod m) = 2 * m := by
    simp [Fintype.card_sum, ZMod.card, two_mul]
  let e : Fin (2 * m) ≃ (ZMod m ⊕ ZMod m) := (Fintype.equivFinOfCardEq hcard).symm
  refine ⟨fun c => Sum.elim pVec qVec (e c), fun c => ?_, ?_⟩
  · dsimp only
    cases h : e c with
    | inl i => exact hp_supp i
    | inr i => exact hq_supp i
  · rw [hsum_eq]
    symm
    rw [Equiv.sum_comp e (fun z => rankOne (Sum.elim pVec qVec z)), Fintype.sum_sum_type,
      ← Finset.sum_add_distrib]
    rfl

/-! ### Part 2: Even Circular Ladders `C_{2r} □ K_2` (`r ≥ 2`) — Exact `frank_3 = 4r` over `ℝ` and `ℂ` -/

/-- Bipartition of `C_{2r} □ K_2`: top vertex `inl i` has color `i.val % 2 == 1`,
    bottom vertex `inr i` has color `i.val % 2 == 0`. -/
def ladderColor {r : ℕ} [NeZero (2 * r)] : ZMod (2 * r) ⊕ ZMod (2 * r) → Bool
  | Sum.inl i => decide (i.val % 2 = 1)
  | Sum.inr i => decide (i.val % 2 = 0)

lemma zmod_even_add_one_parity {r : ℕ} [NeZero (2 * r)] (hr : 1 ≤ r) (i : ZMod (2 * r)) :
    (i + 1).val % 2 = (i.val + 1) % 2 := by
  have : Fact (1 < 2 * r) := ⟨by omega⟩
  rw [ZMod.val_add, ZMod.val_one]
  exact Nat.mod_mod_of_dvd (i.val + 1) ⟨r, by ring⟩

lemma ladderColor_inl_flip {r : ℕ} [NeZero (2 * r)] (hr : 1 ≤ r) (i : ZMod (2 * r)) :
    ladderColor (Sum.inl (i + 1)) ≠ ladderColor (Sum.inl i) := by
  simp only [ladderColor, zmod_even_add_one_parity hr]
  rcases Nat.mod_two_eq_zero_or_one i.val with h0 | h1
  · have h2 : (i.val + 1) % 2 = 1 := by omega
    simp [h0, h2]
  · have h2 : (i.val + 1) % 2 = 0 := by omega
    simp [h1, h2]

lemma ladderColor_inr_flip {r : ℕ} [NeZero (2 * r)] (hr : 1 ≤ r) (i : ZMod (2 * r)) :
    ladderColor (Sum.inr (i + 1)) ≠ ladderColor (Sum.inr i) := by
  simp only [ladderColor, zmod_even_add_one_parity hr]
  rcases Nat.mod_two_eq_zero_or_one i.val with h0 | h1
  · have h2 : (i.val + 1) % 2 = 1 := by omega
    simp [h0, h2]
  · have h2 : (i.val + 1) % 2 = 0 := by omega
    simp [h1, h2]

lemma ladderColor_rung_flip {r : ℕ} [NeZero (2 * r)] (i : ZMod (2 * r)) :
    ladderColor (Sum.inl i) ≠ ladderColor (Sum.inr i) := by
  simp only [ladderColor]
  rcases Nat.mod_two_eq_zero_or_one i.val with h | h <;> simp [h]

/-- Diagonal `±1` switching sign for `C_{2r} □ K_2`: `+1` on `false` vertices, `-1` on `true` vertices. -/
def ladderSign {r : ℕ} [NeZero (2 * r)] (x : ZMod (2 * r) ⊕ ZMod (2 * r)) : ℝ :=
  if ladderColor x then -1 else 1

lemma ladderSign_ne_zero {r : ℕ} [NeZero (2 * r)] (x : ZMod (2 * r) ⊕ ZMod (2 * r)) :
    ladderSign x ≠ 0 := by
  dsimp only [ladderSign]; split_ifs <;> norm_num

lemma edgeLap_diag_switch_eq_edgeSignless {ι : Type*} [DecidableEq ι]
    (s : ι → ℝ) (w : ℝ) {x y : ι} (hsx : s x * s x = 1) (hsy : s y * s y = 1)
    (hxy : s x * s y = -1) :
    (Matrix.of fun p q => s p * edgeLap w x y p q * s q) = edgeSignless w x y := by
  ext p q
  simp only [Matrix.of_apply, edgeLap, edgeSignless]
  by_cases hpx : p = x <;> by_cases hpy : p = y <;> by_cases hqx : q = x <;> by_cases hqy : q = y
  · subst hpx; subst hpy; linarith
  · subst hpx; subst hpy; linarith
  · subst hpx; subst hpy; linarith
  · subst hpx; subst hpy; linarith
  · subst hpx; subst hqx; subst hqy; linarith
  · subst hpx; subst hqx; simp [hpy]; linear_combination w * hsx
  · subst hpx; subst hqy; simp [hpy, hqx]; linear_combination -w * hxy
  · subst hpx; simp [hpy, hqx, hqy]
  · subst hpy; subst hqx; subst hqy; linarith
  · subst hpy; subst hqx; simp [hpx, hqy]; linear_combination -w * hxy
  · subst hpy; subst hqy; simp [hpx]; linear_combination w * hsy
  · subst hpy; simp [hpx, hqx, hqy]
  · subst hqx; subst hqy; linarith
  · simp [hpx, hpy, hqy]
  · simp [hpx, hpy, hqx]
  · simp [hpx, hpy, hqx, hqy]

/-- On `C_{2r} □ K_2`, diagonal `±1` switching transforms `ladderLaplacian` into `ladderUnsignedGram`
    (preserving `frank 3` and `Matrix.PosSemidef`). -/
lemma ladderLaplacian_diag_switch_eq_unsignedGram {r : ℕ} [NeZero (2 * r)] (hr : 1 ≤ r)
    (α β γ : ZMod (2 * r) → ℝ) :
    (Matrix.of fun p q => ladderSign p * ladderLaplacian α β γ p q * ladderSign q) =
      ladderUnsignedGram α β γ := by
  have hsq : ∀ x : ZMod (2 * r) ⊕ ZMod (2 * r), ladderSign x * ladderSign x = 1 := fun x => by
    dsimp only [ladderSign]; cases ladderColor x <;> norm_num
  have hopp : ∀ x y : ZMod (2 * r) ⊕ ZMod (2 * r), ladderColor x ≠ ladderColor y →
      ladderSign x * ladderSign y = -1 := fun x y hne => by
    dsimp only [ladderSign]
    cases hx : ladderColor x <;> cases hy : ladderColor y <;> simp_all
  ext p q
  simp only [Matrix.of_apply, ladderLaplacian, ladderUnsignedGram, Matrix.sum_apply, Matrix.add_apply]
  rw [Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h1 := congr_fun (congr_fun
    (edgeLap_diag_switch_eq_edgeSignless ladderSign (α i) (hsq _) (hsq _)
      (hopp _ _ (ladderColor_inl_flip hr i).symm)) p) q
  have h2 := congr_fun (congr_fun
    (edgeLap_diag_switch_eq_edgeSignless ladderSign (β i) (hsq _) (hsq _)
      (hopp _ _ (ladderColor_inr_flip hr i).symm)) p) q
  have h3 := congr_fun (congr_fun
    (edgeLap_diag_switch_eq_edgeSignless ladderSign (γ i) (hsq _) (hsq _)
      (hopp _ _ (ladderColor_rung_flip i))) p) q
  simp only [Matrix.of_apply] at h1 h2 h3
  linarith

/-- Any matrix `A` over `𝕜 ∈ {ℝ, ℂ}` whose off-diagonal sparsity pattern is `C_{2r} □ K_2` (`r ≥ 2`)
    satisfies `4 * r ≤ frank 3 A` (from Theorem 1.1)! -/
theorem even_ladder_graph_frank3_lower_bound {𝕜 : Type*} [RCLike 𝕜]
    {r : ℕ} [NeZero (2 * r)] (hr : 2 ≤ r)
    (A : Matrix (ZMod (2 * r) ⊕ ZMod (2 * r)) (ZMod (2 * r) ⊕ ZMod (2 * r)) 𝕜)
    (hG_inl_inl : ∀ i j : ZMod (2 * r), i ≠ j → (A (Sum.inl i) (Sum.inl j) ≠ 0 ↔ j = i + 1 ∨ j = i - 1))
    (hG_inr_inr : ∀ i j : ZMod (2 * r), i ≠ j → (A (Sum.inr i) (Sum.inr j) ≠ 0 ↔ j = i + 1 ∨ j = i - 1))
    (hG_inl_inr : ∀ i j : ZMod (2 * r), A (Sum.inl i) (Sum.inr j) ≠ 0 ↔ j = i)
    (hG_inr_inl : ∀ i j : ZMod (2 * r), A (Sum.inr i) (Sum.inl j) ≠ 0 ↔ j = i) :
    ((4 * r : ℕ) : ℕ∞) ≤ frank 3 A := by
  have hm : 3 ≤ 2 * r := by omega
  have hbip : IsBipartite ladderColor A := by
    intro x y hxy hnz
    cases x with
    | inl i =>
      cases y with
      | inl j =>
        have hij : i ≠ j := fun h => hxy (by rw [h])
        rcases (hG_inl_inl i j hij).mp hnz with rfl | rfl
        · exact (ladderColor_inl_flip (by omega) i).symm
        · have := ladderColor_inl_flip (by omega) (i - 1)
          rwa [sub_add_cancel] at this
      | inr j =>
        rcases (hG_inl_inr i j).mp hnz with rfl
        exact ladderColor_rung_flip j
    | inr i =>
      cases y with
      | inl j =>
        rcases (hG_inr_inl i j).mp hnz with rfl
        exact (ladderColor_rung_flip j).symm
      | inr j =>
        have hij : i ≠ j := fun h => hxy (by rw [h])
        rcases (hG_inr_inr i j hij).mp hnz with rfl | rfl
        · exact (ladderColor_inr_flip (by omega) i).symm
        · have := ladderColor_inr_flip (by omega) (i - 1)
          rwa [sub_add_cancel] at this
  -- K_{2,3}-freeness in 4 crisp cases!
  have hk23 : IsK23Free ladderColor A := by
    intro a b hab _
    cases a with
    | inl i =>
      cases b with
      | inl j =>
        have hij : i ≠ j := fun h => hab (by rw [h])
        have hsub : commonNeighbors ladderColor A (Sum.inl i) (Sum.inl j) ⊆
            {Sum.inl (i + 1), Sum.inl (i - 1)} := by
          intro c hc
          rw [mem_commonNeighbors] at hc
          cases c with
          | inl k =>
            have hik : i ≠ k := fun h => hc.1 (by rw [h])
            rcases (hG_inl_inl i k hik).mp hc.2.1 with rfl | rfl <;> simp
          | inr k =>
            have hki : k = i := (hG_inl_inr i k).mp hc.2.1
            have hkj : k = j := (hG_inl_inr j k).mp hc.2.2
            exact absurd (hki.symm.trans hkj) hij
        exact (Finset.card_le_card hsub).trans Finset.card_le_two
      | inr j =>
        have hsub : commonNeighbors ladderColor A (Sum.inl i) (Sum.inr j) ⊆
            {Sum.inl j, Sum.inr i} := by
          intro c hc
          rw [mem_commonNeighbors] at hc
          cases c with
          | inl k =>
            have hkj : k = j := (hG_inr_inl j k).mp hc.2.2
            subst hkj; simp
          | inr k =>
            have hki : k = i := (hG_inl_inr i k).mp hc.2.1
            subst hki; simp
        exact (Finset.card_le_card hsub).trans Finset.card_le_two
    | inr i =>
      cases b with
      | inl j =>
        have hsub : commonNeighbors ladderColor A (Sum.inr i) (Sum.inl j) ⊆
            {Sum.inl i, Sum.inr j} := by
          intro c hc
          rw [mem_commonNeighbors] at hc
          cases c with
          | inl k =>
            have hki : k = i := (hG_inr_inl i k).mp hc.2.1
            subst hki; simp
          | inr k =>
            have hkj : k = j := (hG_inl_inr j k).mp hc.2.2
            subst hkj; simp
        exact (Finset.card_le_card hsub).trans Finset.card_le_two
      | inr j =>
        have hij : i ≠ j := fun h => hab (by rw [h])
        have hsub : commonNeighbors ladderColor A (Sum.inr i) (Sum.inr j) ⊆
            {Sum.inr (i + 1), Sum.inr (i - 1)} := by
          intro c hc
          rw [mem_commonNeighbors] at hc
          cases c with
          | inl k =>
            have hki : k = i := (hG_inr_inl i k).mp hc.2.1
            have hkj : k = j := (hG_inr_inl j k).mp hc.2.2
            exact absurd (hki.symm.trans hkj) hij
          | inr k =>
            have hik : i ≠ k := fun h => hc.1 (by rw [h])
            rcases (hG_inr_inr i k hik).mp hc.2.1 with rfl | rfl <;> simp
        exact (Finset.card_le_card hsub).trans Finset.card_le_two
  -- Every vertex has degree 3
  have hdeg : ∀ x : ZMod (2 * r) ⊕ ZMod (2 * r), matDeg A x = 3 := by
    intro x
    cases x with
    | inl i =>
      have hfilt : neighbors A (Sum.inl i) = {Sum.inl (i + 1), Sum.inl (i - 1), Sum.inr i} := by
        ext y
        rw [mem_neighbors]
        simp only [Finset.mem_insert, Finset.mem_singleton]
        cases y with
        | inl j =>
          simp only [Sum.inl.injEq, reduceCtorEq, or_false]
          constructor
          · rintro ⟨hji, hnz⟩; exact (hG_inl_inl i j (fun h => hji (by rw [h]))).mp hnz
          · rintro (rfl | rfl)
            · exact ⟨fun h => zmod_add_one_ne_self hm i (Sum.inl.inj h),
                (hG_inl_inl i _ (zmod_add_one_ne_self hm i).symm).mpr (Or.inl rfl)⟩
            · exact ⟨fun h => zmod_sub_one_ne_self hm i (Sum.inl.inj h),
                (hG_inl_inl i _ (zmod_sub_one_ne_self hm i).symm).mpr (Or.inr rfl)⟩
        | inr j =>
          simp only [reduceCtorEq, false_or, Sum.inr.injEq, ne_eq, not_false_eq_true, true_and]
          exact hG_inl_inr i j
      rw [matDeg, hfilt]
      have hne1 : (Sum.inl (i + 1) : ZMod (2 * r) ⊕ ZMod (2 * r)) ∉
          ({Sum.inl (i - 1), Sum.inr i} : Finset _) := by
        simp [zmod_add_one_ne_sub_one hm i]
      have hne2 : (Sum.inl (i - 1) : ZMod (2 * r) ⊕ ZMod (2 * r)) ∉ ({Sum.inr i} : Finset _) := by
        simp
      rw [Finset.card_insert_of_notMem hne1, Finset.card_insert_of_notMem hne2, Finset.card_singleton]
    | inr i =>
      have hfilt : neighbors A (Sum.inr i) = {Sum.inr (i + 1), Sum.inr (i - 1), Sum.inl i} := by
        ext y
        rw [mem_neighbors]
        simp only [Finset.mem_insert, Finset.mem_singleton]
        cases y with
        | inl j =>
          simp only [reduceCtorEq, false_or, Sum.inl.injEq, ne_eq, not_false_eq_true, true_and]
          exact hG_inr_inl i j
        | inr j =>
          simp only [Sum.inr.injEq, reduceCtorEq, or_false]
          constructor
          · rintro ⟨hji, hnz⟩; exact (hG_inr_inr i j (fun h => hji (by rw [h]))).mp hnz
          · rintro (rfl | rfl)
            · exact ⟨fun h => zmod_add_one_ne_self hm i (Sum.inr.inj h),
                (hG_inr_inr i _ (zmod_add_one_ne_self hm i).symm).mpr (Or.inl rfl)⟩
            · exact ⟨fun h => zmod_sub_one_ne_self hm i (Sum.inr.inj h),
                (hG_inr_inr i _ (zmod_sub_one_ne_self hm i).symm).mpr (Or.inr rfl)⟩
      rw [matDeg, hfilt]
      have hne1 : (Sum.inr (i + 1) : ZMod (2 * r) ⊕ ZMod (2 * r)) ∉
          ({Sum.inr (i - 1), Sum.inl i} : Finset _) := by
        simp [zmod_add_one_ne_sub_one hm i]
      have hne2 : (Sum.inr (i - 1) : ZMod (2 * r) ⊕ ZMod (2 * r)) ∉ ({Sum.inl i} : Finset _) := by
        simp
      rw [Finset.card_insert_of_notMem hne1, Finset.card_insert_of_notMem hne2, Finset.card_singleton]
  -- Count false-colored vertices (`2 * r`), hence `|E| = 6 * r` and `o = 4 * r`
  let F : Finset (ZMod (2 * r) ⊕ ZMod (2 * r)) := Finset.univ.filter fun x => ladderColor x = false
  have hF_card : F.card = 2 * r := by
    let pick : ZMod (2 * r) → ZMod (2 * r) ⊕ ZMod (2 * r) := fun i =>
      if i.val % 2 = 0 then Sum.inl i else Sum.inr i
    have hEq : F = Finset.univ.image pick := by
      ext x
      simp only [F, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      cases x with
      | inl i =>
        constructor
        · intro h
          have hev : i.val % 2 = 0 := by
            simp only [ladderColor, decide_eq_false_iff_not] at h; omega
          exact ⟨i, by simp [pick, hev]⟩
        · rintro ⟨j, hj⟩
          by_cases hj0 : j.val % 2 = 0
          · simp only [pick, hj0, ↓reduceIte, Sum.inl.injEq] at hj
            subst hj; simp [ladderColor, hj0]
          · simp [pick, hj0] at hj
      | inr i =>
        constructor
        · intro h
          have hodd : i.val % 2 ≠ 0 := by
            simp only [ladderColor, decide_eq_false_iff_not] at h; exact h
          exact ⟨i, by simp [pick, hodd]⟩
        · rintro ⟨j, hj⟩
          by_cases hj0 : j.val % 2 = 0
          · simp [pick, hj0] at hj
          · simp only [pick, hj0, ↓reduceIte, Sum.inr.injEq] at hj
            subst hj; simp [ladderColor, hj0]
    rw [hEq, Finset.card_image_of_injective]
    · simp [ZMod.card]
    · intro i j hij
      dsimp only [pick] at hij
      by_cases hi : i.val % 2 = 0 <;> by_cases hj : j.val % 2 = 0 <;> simp [hi, hj] at hij
      · exact hij
      · exact hij
  have hedges : (bipEdges ladderColor A).card = 6 * r := by
    have hfib := Finset.card_eq_sum_card_fiberwise
      (s := bipEdges ladderColor A) (t := F) (f := Prod.fst)
      (fun p hp => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (mem_bipEdges.mp hp).1⟩)
    rw [hfib]
    have hrow : ∀ x ∈ F, ((bipEdges ladderColor A).filter fun p => p.1 = x).card = 3 := by
      intro x hx
      have hcx : ladderColor x = false := (Finset.mem_filter.mp hx).2
      rw [← hdeg x]
      symm
      refine Finset.card_bij (fun y _ => (x, y)) ?_ ?_ ?_
      · intro y hy
        rw [mem_neighbors] at hy
        have hcy : ladderColor y = true := by
          have := hbip x y hy.1.symm hy.2; rw [hcx] at this; cases ht : ladderColor y <;> simp_all
        rw [Finset.mem_filter, mem_bipEdges]
        exact ⟨⟨hcx, hcy, hy.2⟩, rfl⟩
      · intro y₁ _ y₂ _ h; exact (Prod.mk.inj h).2
      · intro p hp
        rw [Finset.mem_filter, mem_bipEdges] at hp
        rcases hp with ⟨⟨_, hcp2, hnz⟩, rfl⟩
        refine ⟨p.2, ?_, rfl⟩
        rw [mem_neighbors]
        exact ⟨fun h => by rw [h, hcx] at hcp2; exact Bool.noConfusion hcp2, hnz⟩
    rw [Finset.sum_congr rfl hrow, Finset.sum_const, smul_eq_mul, hF_card]
    omega
  have hoddV : oddVertCount A = 4 * r := by
    have hall : (Finset.univ.filter fun x : ZMod (2 * r) ⊕ ZMod (2 * r) => Odd (matDeg A x)) =
        Finset.univ := by
      ext x; simp [hdeg x]; exact ⟨1, rfl⟩
    simp [oddVertCount, hall, Fintype.card_sum, ZMod.card]
    omega
  refine le_frank_of_forall fun m hm_fact => ?_
  have hb := bipartite_k23free_width3_bound ladderColor A hbip hk23 hm_fact
  rw [hedges, hoddV] at hb
  omega

/-- **Theorem 1.3 (Exact Equality for Arbitrary-Weight Even Circular Ladders over `ℝ` and `ℂ`):**
    For every `r ≥ 2` and every positive edge weights `(α, β, γ > 0)` on `C_{2r} □ K_2`,
      `frank 3 (L_w(C_{2r} □ K_2)) = 4 * r`
    over BOTH `ℝ` and `ℂ`. -/
theorem even_ladder_weighted_laplacian_frank3_eq {𝕜 : Type*} [RCLike 𝕜]
    {r : ℕ} [NeZero (2 * r)] (hr : 2 ≤ r)
    {α β γ : ZMod (2 * r) → ℝ}
    (hα : ∀ i, 0 < α i) (hβ : ∀ i, 0 < β i) (hγ : ∀ i, 0 < γ i) :
    frank 3 ((ladderLaplacian α β γ).map (RCLike.ofReal : ℝ → 𝕜)) = ((4 * r : ℕ) : ℕ∞) := by
  have hm : 3 ≤ 2 * r := by omega
  have hupper_R : HasWidthKFactorization 3 (4 * r) (ladderLaplacian α β γ) := by
    have h := weighted_circular_ladder_width3_factorization hm hα hβ hγ
    have h4 : 2 * (2 * r) = 4 * r := by ring
    rwa [h4] at h
  have hupper : frank 3 ((ladderLaplacian α β γ).map (RCLike.ofReal : ℝ → 𝕜)) ≤ ((4 * r : ℕ) : ℕ∞) :=
    frank_le_of_hasWidthKFactorization (hasWidthKFactorization_ofReal hupper_R)
  have hofReal_ne : ∀ t : ℝ, ((t : 𝕜) ≠ 0) ↔ t ≠ 0 := fun t => by
    constructor
    · intro h ht; exact h (by simp [ht])
    · intro ht h; exact ht (RCLike.ofReal_injective (h.trans (map_zero _).symm))
  have hlower : ((4 * r : ℕ) : ℕ∞) ≤ frank 3 ((ladderLaplacian α β γ).map (RCLike.ofReal : ℝ → 𝕜)) := by
    refine even_ladder_graph_frank3_lower_bound hr _ ?_ ?_ ?_ ?_
    · intro i j hij
      rw [Matrix.map_apply, hofReal_ne, ladderLaplacian_inl_inl hm]
      simp only [hij.symm, ↓reduceIte]
      by_cases h1 : j = i + 1
      · simp [h1, ne_of_gt (hα i)]
      · by_cases h2 : j = i - 1
        · simp [h2, (zmod_add_one_ne_sub_one hm i).symm, ne_of_gt (hα (i - 1))]
        · simp [h1, h2]
    · intro i j hij
      rw [Matrix.map_apply, hofReal_ne, ladderLaplacian_inr_inr hm]
      simp only [hij.symm, ↓reduceIte]
      by_cases h1 : j = i + 1
      · simp [h1, ne_of_gt (hβ i)]
      · by_cases h2 : j = i - 1
        · simp [h2, (zmod_add_one_ne_sub_one hm i).symm, ne_of_gt (hβ (i - 1))]
        · simp [h1, h2]
    · intro i j
      rw [Matrix.map_apply, hofReal_ne, ladderLaplacian_inl_inr]
      by_cases h : j = i <;> simp [h, ne_of_gt (hγ i)]
    · intro i j
      rw [Matrix.map_apply, hofReal_ne, ladderLaplacian_inr_inl]
      by_cases h : j = i <;> simp [h, ne_of_gt (hγ i)]
  exact le_antisymm hupper hlower

/-- **Theorem 1.3 (Unsigned Incidence Gram Matrix `W_w W_wᵀ` on `C_{2r} □ K_2` over `ℝ` and `ℂ`):**
    For every `r ≥ 2` and positive weights `(α, β, γ > 0)`,
      `frank 3 (W_w W_wᵀ) = 4 * r`. -/
theorem even_ladder_unsigned_gram_frank3_eq {𝕜 : Type*} [RCLike 𝕜]
    {r : ℕ} [NeZero (2 * r)] (hr : 2 ≤ r)
    {α β γ : ZMod (2 * r) → ℝ}
    (hα : ∀ i, 0 < α i) (hβ : ∀ i, 0 < β i) (hγ : ∀ i, 0 < γ i) :
    frank 3 ((ladderUnsignedGram α β γ).map (RCLike.ofReal : ℝ → 𝕜)) = ((4 * r : ℕ) : ℕ∞) := by
  have hswitch : (ladderUnsignedGram α β γ).map (RCLike.ofReal : ℝ → 𝕜) =
      Matrix.of (fun p q => (ladderSign p : 𝕜) *
        ((ladderLaplacian α β γ).map (RCLike.ofReal : ℝ → 𝕜)) p q * star (ladderSign q : 𝕜)) := by
    ext p q
    have hR := congr_fun (congr_fun (ladderLaplacian_diag_switch_eq_unsignedGram (by omega) α β γ) p) q
    simp only [Matrix.of_apply] at hR
    simp only [Matrix.map_apply, Matrix.of_apply, RCLike.star_def, RCLike.conj_ofReal, ← hR,
      RCLike.ofReal_mul]
  rw [hswitch, frank_diag_scale 3 _ (fun x => (ladderSign x : 𝕜))
    (fun x => by exact_mod_cast ladderSign_ne_zero x)]
  exact even_ladder_weighted_laplacian_frank3_eq hr hα hβ hγ

/-! ### Part 3: Shaked-Monderer Example 2 — Explicit `8 × 12` Cube Incidence Matrix `W` & Disproof of `frank_3(W Wᵀ) = 10` -/

/-- The literal `8 × 12` unsigned edge-vertex incidence matrix `W` of the 3-cube `Q_3 = C_4 □ K_2`:
    column `(0, i)` is top edge `{u_i, u_{i+1}}`, `(1, i)` is bottom edge `{v_i, v_{i+1}}`,
    `(2, i)` is rung `{u_i, v_i}` (each column has exactly two `1`s and six `0`s). -/
def cubeIncidenceW {𝕜 : Type*} [RCLike 𝕜] :
    Matrix (ZMod 4 ⊕ ZMod 4) (Fin 3 × ZMod 4) 𝕜 :=
  Matrix.of fun v e =>
    match e.1 with
    | 0 => if v = Sum.inl e.2 ∨ v = Sum.inl (e.2 + 1) then 1 else 0
    | 1 => if v = Sum.inr e.2 ∨ v = Sum.inr (e.2 + 1) then 1 else 0
    | 2 => if v = Sum.inl e.2 ∨ v = Sum.inr e.2 then 1 else 0

/-- `W * Wᴴ` equals the unit-weight unsigned Gram matrix `ladderUnsignedGram 1 1 1` on `C_4 □ K_2`. -/
lemma cubeIncidenceW_mul_conjTranspose {𝕜 : Type*} [RCLike 𝕜] :
    (cubeIncidenceW : Matrix (ZMod 4 ⊕ ZMod 4) (Fin 3 × ZMod 4) 𝕜) * cubeIncidenceWᴴ =
      (ladderUnsignedGram (m := 4) (fun _ => 1) (fun _ => 1) (fun _ => 1)).map
        (RCLike.ofReal : ℝ → 𝕜) := by
  ext p q
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.map_apply,
    ladderUnsignedGram, Matrix.sum_apply, Matrix.add_apply, edgeSignless, Matrix.of_apply,
    Fintype.sum_prod_type, Fin.sum_univ_three, map_sum, map_add, one_mul]
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h1 : ∀ a b : ZMod 4 ⊕ ZMod 4, a ≠ b →
      ((if p = a ∨ p = b then (1 : 𝕜) else 0) * star (if q = a ∨ q = b then (1 : 𝕜) else 0)) =
      RCLike.ofReal (((if p = a then (1 : ℝ) else 0) + (if p = b then 1 else 0)) *
                     ((if q = a then (1 : ℝ) else 0) + (if q = b then 1 else 0))) := by
    intro a b hab
    by_cases hpa : p = a <;> by_cases hpb : p = b <;> by_cases hqa : q = a <;> by_cases hqb : q = b <;>
      simp_all [hab.symm]
  have hne_top : (Sum.inl i : ZMod 4 ⊕ ZMod 4) ≠ Sum.inl (i + 1) :=
    fun h => zmod_add_one_ne_self (m := 4) (by decide) i (Sum.inl.inj h).symm
  have hne_bot : (Sum.inr i : ZMod 4 ⊕ ZMod 4) ≠ Sum.inr (i + 1) :=
    fun h => zmod_add_one_ne_self (m := 4) (by decide) i (Sum.inr.inj h).symm
  have hne_rung : (Sum.inl i : ZMod 4 ⊕ ZMod 4) ≠ Sum.inr i := by simp
  dsimp only [cubeIncidenceW, Matrix.of_apply]
  rw [h1 _ _ hne_top, h1 _ _ hne_bot, h1 _ _ hne_rung]

/-- Explicit Gray-code graph isomorphism `(ZMod 4 ⊕ ZMod 4) ≃ (Fin 3 → Bool)` identifying
    `C_4 □ K_2` with the standard 3-cube `Q_3` on `{false, true}³`. -/
def grayCode2 : ZMod 4 → Bool × Bool
  | 0 => (false, false)
  | 1 => (false, true)
  | 2 => (true, true)
  | 3 => (true, false)

def invGrayCode2 : Bool × Bool → ZMod 4
  | (false, false) => 0
  | (false, true) => 1
  | (true, true) => 2
  | (true, false) => 3

def cubeEquivHypercube : (ZMod 4 ⊕ ZMod 4) ≃ (Fin 3 → Bool) where
  toFun
    | Sum.inl i => fun k => match k with | 0 => (grayCode2 i).1 | 1 => (grayCode2 i).2 | 2 => false
    | Sum.inr i => fun k => match k with | 0 => (grayCode2 i).1 | 1 => (grayCode2 i).2 | 2 => true
  invFun x :=
    match x 2 with
    | false => Sum.inl (invGrayCode2 (x 0, x 1))
    | true => Sum.inr (invGrayCode2 (x 0, x 1))
  left_inv v := by
    cases v with
    | inl i => fin_cases i <;> rfl
    | inr i => fin_cases i <;> rfl
  right_inv x := by
    ext k
    have h0 := x 0; have h1 := x 1; have h2 := x 2
    cases h0' : x 0 <;> cases h1' : x 1 <;> cases h2' : x 2 <;> fin_cases k <;>
      simp [grayCode2, invGrayCode2, h0', h1', h2']

/-- `cubeIncidenceW * cubeIncidenceWᴴ` has off-diagonal graph literally isomorphic to `Q_3`
    via `cubeEquivHypercube`. -/
lemma cubeIncidenceW_graph_eq_Q3 {𝕜 : Type*} [RCLike 𝕜] (u v : ZMod 4 ⊕ ZMod 4) (huv : u ≠ v) :
    ((cubeIncidenceW (𝕜 := 𝕜) * (cubeIncidenceW (𝕜 := 𝕜))ᴴ) u v ≠ 0) ↔
      hypercubeAdj (cubeEquivHypercube u) (cubeEquivHypercube v) := by
  rw [cubeIncidenceW_mul_conjTranspose, Matrix.map_apply]
  have hofReal_ne : ∀ t : ℝ, ((t : 𝕜) ≠ 0) ↔ t ≠ 0 := fun t => by
    constructor
    · intro h ht; exact h (by simp [ht])
    · intro ht h; exact ht (RCLike.ofReal_injective (h.trans (map_zero _).symm))
  rw [hofReal_ne]
  have hswitch := congr_fun (congr_fun
    (ladderLaplacian_diag_switch_eq_unsignedGram (r := 2) (by omega)
      (fun _ => 1) (fun _ => 1) (fun _ => 1)) u) v
  simp only [Matrix.of_apply] at hswitch
  rw [← hswitch]
  have hs1 : ladderSign (r := 2) u ≠ 0 := ladderSign_ne_zero (r := 2) u
  have hs2 : ladderSign (r := 2) v ≠ 0 := ladderSign_ne_zero (r := 2) v
  have hmul_ne : (ladderSign (r := 2) u * ladderLaplacian (m := 4) (fun _ => 1) (fun _ => 1) (fun _ => 1) u v *
      ladderSign (r := 2) v ≠ 0) ↔ ladderLaplacian (m := 4) (fun _ => 1) (fun _ => 1) (fun _ => 1) u v ≠ 0 := by
    constructor
    · intro h h0; exact h (by simp [h0])
    · intro h; exact mul_ne_zero (mul_ne_zero hs1 h) hs2
  rw [hmul_ne]
  have hadj3 : ∀ x y : Fin 3 → Bool, hypercubeAdj x y ↔
      (if x 0 ≠ y 0 then (1 : ℕ) else 0) +
      (if x 1 ≠ y 1 then 1 else 0) +
      (if x 2 ≠ y 2 then 1 else 0) = 1 := fun x y => by
    simp only [hypercubeAdj, Finset.card_filter, Fin.sum_univ_three]
  have hcheck_same : ∀ i j : ZMod 4, (j = i + 1 ∨ j = i - 1) ↔
      (if (grayCode2 i).1 ≠ (grayCode2 j).1 then (1 : ℕ) else 0) +
      (if (grayCode2 i).2 ≠ (grayCode2 j).2 then 1 else 0) + 0 = 1 := by decide
  have hcheck_opp : ∀ i j : ZMod 4, j = i ↔
      (if (grayCode2 i).1 ≠ (grayCode2 j).1 then (1 : ℕ) else 0) +
      (if (grayCode2 i).2 ≠ (grayCode2 j).2 then 1 else 0) + 1 = 1 := by decide
  rw [hadj3]
  cases u with
  | inl i =>
    cases v with
    | inl j =>
      have hij : i ≠ j := fun h => huv (by rw [h])
      rw [ladderLaplacian_inl_inl (by decide)]
      have hlhs : ((if j = i then (1 : ℝ) + 1 + 1 else if j = i + 1 then -1 else if j = i - 1 then -1 else 0) ≠ 0) ↔
          (j = i + 1 ∨ j = i - 1) := by
        simp only [hij.symm, ↓reduceIte]
        by_cases h1 : j = i + 1
        · simp [h1]
        · by_cases h2 : j = i - 1 <;> simp [h1, h2]
      rw [hlhs]
      simp only [cubeEquivHypercube, Equiv.coe_fn_mk]
      exact hcheck_same i j
    | inr j =>
      rw [ladderLaplacian_inl_inr]
      have hlhs : ((if j = i then (-1 : ℝ) else 0) ≠ 0) ↔ j = i := by
        by_cases h : j = i <;> simp [h]
      rw [hlhs]
      simp only [cubeEquivHypercube, Equiv.coe_fn_mk]
      exact hcheck_opp i j
  | inr i =>
    cases v with
    | inl j =>
      rw [ladderLaplacian_inr_inl]
      have hlhs : ((if j = i then (-1 : ℝ) else 0) ≠ 0) ↔ j = i := by
        by_cases h : j = i <;> simp [h]
      rw [hlhs]
      simp only [cubeEquivHypercube, Equiv.coe_fn_mk]
      exact hcheck_opp i j
    | inr j =>
      have hij : i ≠ j := fun h => huv (by rw [h])
      rw [ladderLaplacian_inr_inr (by decide)]
      have hlhs : ((if j = i then (1 : ℝ) + 1 + 1 else if j = i + 1 then -1 else if j = i - 1 then -1 else 0) ≠ 0) ↔
          (j = i + 1 ∨ j = i - 1) := by
        simp only [hij.symm, ↓reduceIte]
        by_cases h1 : j = i + 1
        · simp [h1]
        · by_cases h2 : j = i - 1 <;> simp [h1, h2]
      rw [hlhs]
      simp only [cubeEquivHypercube, Equiv.coe_fn_mk]
      exact hcheck_same i j

/-- **Disproof of Shaked-Monderer Example 2 Conjecture 1 (`frank_3(W Wᵀ) = 8 < 10`):**
    For the literal `8 × 12` unsigned incidence matrix `W` of the 3-cube `Q_3`,
    `frank 3 (W * Wᴴ) = 8` (and `frankNat 3 (W * Wᴴ) = 8 < 10`) over BOTH `ℝ` and `ℂ`! -/
theorem cube_Q3_unsigned_incidence_frank3_eq_eight {𝕜 : Type*} [RCLike 𝕜] :
    frank 3 ((cubeIncidenceW : Matrix _ _ 𝕜) * cubeIncidenceWᴴ) = 8 ∧
    frankNat 3 ((cubeIncidenceW : Matrix _ _ 𝕜) * cubeIncidenceWᴴ) = 8 := by
  have h8 : frank 3 ((cubeIncidenceW : Matrix _ _ 𝕜) * cubeIncidenceWᴴ) = 8 := by
    rw [cubeIncidenceW_mul_conjTranspose]
    have h := even_ladder_unsigned_gram_frank3_eq (𝕜 := 𝕜) (r := 2) (by omega)
      (α := fun _ => 1) (β := fun _ => 1) (γ := fun _ => 1)
      (fun _ => zero_lt_one) (fun _ => zero_lt_one) (fun _ => zero_lt_one)
    simpa using h
  refine ⟨h8, ?_⟩
  simp [frankNat, h8]

theorem cube_Q3_unsigned_incidence_posSemidef_real :
    ((cubeIncidenceW : Matrix _ _ ℝ) * cubeIncidenceWᴴ).PosSemidef := by
  simpa using Matrix.posSemidef_conjTranspose_mul_self (cubeIncidenceW : Matrix _ _ ℝ)ᴴ

theorem cube_Q3_unsigned_incidence_posSemidef_complex :
    ((cubeIncidenceW : Matrix _ _ ℂ) * cubeIncidenceWᴴ).PosSemidef := by
  simpa using Matrix.posSemidef_conjTranspose_mul_self (cubeIncidenceW : Matrix _ _ ℂ)ᴴ

/-! ### Part 4: Strictly Positive Definite Shifted Ladders `L(C_{2r} □ K_2) + δ I` (Theorem 1.4) -/

/-- Closed-form width-`3` factorization of `L(C_m □ K_2) + δ I` of length `2 * m`
    for ALL `m ≥ 3` and ALL `δ ≥ 0`! -/
theorem shifted_circular_ladder_width3_factorization {m : ℕ} [NeZero m] (hm : 3 ≤ m)
    {δ : ℝ} (hδ : 0 ≤ δ) :
    HasWidthKFactorization 3 (2 * m)
      (ladderLaplacian (m := m) (fun _ => 1) (fun _ => 1) (fun _ => 1) + δ • (1 : Matrix _ _ ℝ)) := by
  set s : ℝ := 3 + δ
  have hs3 : 3 ≤ s := by linarith
  have hD_nonneg : 0 ≤ (s ^ 2 - 1) * (s ^ 2 - 9) := mul_nonneg (by nlinarith) (by nlinarith)
  set t : ℝ := ((s ^ 2 - 3) + Real.sqrt ((s ^ 2 - 1) * (s ^ 2 - 9))) / 2
  have hsqrt_nonneg : 0 ≤ Real.sqrt ((s ^ 2 - 1) * (s ^ 2 - 9)) := Real.sqrt_nonneg _
  have hsqrt_sq : Real.sqrt ((s ^ 2 - 1) * (s ^ 2 - 9)) ^ 2 = (s ^ 2 - 1) * (s ^ 2 - 9) :=
    Real.sq_sqrt hD_nonneg
  have ht_ge3 : 3 ≤ t := by dsimp only [t]; nlinarith
  have ht_quad : t ^ 2 - (s ^ 2 - 3) * t + s ^ 2 = 0 := by
    have h1 : (2 * t - (s ^ 2 - 3)) ^ 2 = (s ^ 2 - 1) * (s ^ 2 - 9) := by
      have : 2 * t - (s ^ 2 - 3) = Real.sqrt ((s ^ 2 - 1) * (s ^ 2 - 9)) := by
        dsimp only [t]; ring
      rw [this, hsqrt_sq]
    nlinarith
  have ht_sub1_pos : 0 < t - 1 := by linarith
  have hs2_sub_t : s ^ 2 - t = 4 * t / (t - 1) := by
    have hne : t - 1 ≠ 0 := ne_of_gt ht_sub1_pos
    field_simp [hne]
    nlinarith
  set d : ℝ := Real.sqrt t
  have hd_sq : d ^ 2 = t := Real.sq_sqrt (by linarith)
  have hd_pos : 0 < d := Real.sqrt_pos.mpr (by linarith)
  have hd_lt_s : d < s := by
    have h1 : d ^ 2 < s ^ 2 := by
      rw [hd_sq]
      have : 0 < 4 * t / (t - 1) := div_pos (by linarith) ht_sub1_pos
      linarith
    nlinarith
  set cu : ℝ := (s + d) / 2
  set cv : ℝ := (s - d) / 2
  have hcu_pos : 0 < cu := by dsimp only [cu]; linarith
  have hcv_pos : 0 < cv := by dsimp only [cv]; linarith
  have hcucv : cu * cv = t / (t - 1) := by
    have : cu * cv = (s ^ 2 - d ^ 2) / 4 := by dsimp only [cu, cv]; ring
    rw [this, hd_sq, hs2_sub_t]; ring
  set a : ℝ := cu / d
  set b : ℝ := -(cv / d)
  have hab_sum : a + b = 1 := by
    have hdne : d ≠ 0 := ne_of_gt hd_pos
    dsimp only [a, b, cu, cv]
    field_simp [hdne]; ring
  have h1_sub_ab : 1 - a * b = cu * cv := by
    have hdne : d ≠ 0 := ne_of_gt hd_pos
    have hne : t - 1 ≠ 0 := ne_of_gt ht_sub1_pos
    have hprod : a * b = -(cu * cv) / d ^ 2 := by dsimp only [a, b]; ring
    rw [hprod, hd_sq, hcucv]
    field_simp [hne, ne_of_gt (by linarith : 0 < t)]
    ring
  have hcancel_ab : a / cu + b / cv = 0 := by
    have h1 : a / cu = 1 / d := by dsimp only [a]; field_simp [ne_of_gt hcu_pos, ne_of_gt hd_pos]
    have h2 : b / cv = -(1 / d) := by dsimp only [b]; field_simp [ne_of_gt hcv_pos, ne_of_gt hd_pos]
    linarith
  set ru : ℝ := 1 / Real.sqrt cu
  set rv : ℝ := 1 / Real.sqrt cv
  have hru_sq : ru * ru = 1 / cu := by
    dsimp only [ru]
    rw [one_div_mul_one_div, Real.mul_self_sqrt (le_of_lt hcu_pos)]
  have hrv_sq : rv * rv = 1 / cv := by
    dsimp only [rv]
    rw [one_div_mul_one_div, Real.mul_self_sqrt (le_of_lt hcv_pos)]
  let pVec : ZMod m → (ZMod m ⊕ ZMod m → ℝ) := fun i z =>
    ru * ((if z = Sum.inl i then cu else 0) -
          (if z = Sum.inl (i + 1) then 1 else 0) -
          (if z = Sum.inr i then a else 0))
  let qVec : ZMod m → (ZMod m ⊕ ZMod m → ℝ) := fun i z =>
    rv * (-(if z = Sum.inr i then (1 : ℝ) else 0) +
           (if z = Sum.inr (i + 1) then cv else 0) -
           (if z = Sum.inl (i + 1) then b else 0))
  have hp_supp : ∀ i, (vecSupport (pVec i)).card ≤ 3 := fun i => by
    have hsub : vecSupport (pVec i) ⊆ {Sum.inl i, Sum.inl (i + 1), Sum.inr i} := by
      intro z hz; rw [mem_vecSupport] at hz
      simp only [Finset.mem_insert, Finset.mem_singleton]
      by_contra hnot; push Not at hnot
      exact hz (by simp [pVec, hnot.1, hnot.2.1, hnot.2.2])
    exact (Finset.card_le_card hsub).trans (by
      calc ({Sum.inl i, Sum.inl (i + 1), Sum.inr i} : Finset _).card
          ≤ ({Sum.inl (i + 1), Sum.inr i} : Finset _).card + 1 := Finset.card_insert_le _ _
        _ ≤ 2 + 1 := Nat.add_le_add_right Finset.card_le_two 1
        _ = 3 := rfl)
  have hq_supp : ∀ i, (vecSupport (qVec i)).card ≤ 3 := fun i => by
    have hsub : vecSupport (qVec i) ⊆ {Sum.inr i, Sum.inr (i + 1), Sum.inl (i + 1)} := by
      intro z hz; rw [mem_vecSupport] at hz
      simp only [Finset.mem_insert, Finset.mem_singleton]
      by_contra hnot; push Not at hnot
      exact hz (by simp [qVec, hnot.1, hnot.2.1, hnot.2.2])
    exact (Finset.card_le_card hsub).trans (by
      calc ({Sum.inr i, Sum.inr (i + 1), Sum.inl (i + 1)} : Finset _).card
          ≤ ({Sum.inr (i + 1), Sum.inl (i + 1)} : Finset _).card + 1 := Finset.card_insert_le _ _
        _ ≤ 2 + 1 := Nat.add_le_add_right Finset.card_le_two 1
        _ = 3 := rfl)
  have hdiag_u : 1 / cu * (cu * cu) + 1 / cu + 1 / cv * (b * b) = 3 + δ := by
    have hcu_ne : cu ≠ 0 := ne_of_gt hcu_pos
    have hcv_ne : cv ≠ 0 := ne_of_gt hcv_pos
    have hd_ne : d ≠ 0 := ne_of_gt hd_pos
    have hbb : 1 / cv * (b * b) = -(a * b) / cu := by
      dsimp only [a, b]; field_simp [hcu_ne, hcv_ne, hd_ne]
    rw [hbb]
    have hsum1 : 1 / cu + -(a * b) / cu = (1 - a * b) / cu := by ring
    have h1 : 1 / cu * (cu * cu) = cu := by field_simp [hcu_ne]
    rw [h1, add_assoc, hsum1, h1_sub_ab]
    have h2 : cu * cv / cu = cv := by field_simp [hcu_ne]
    rw [h2]
    dsimp only [cu, cv, s]; ring
  have hdiag_v : 1 / cu * (a * a) + 1 / cv + 1 / cv * (cv * cv) = 3 + δ := by
    have hcu_ne : cu ≠ 0 := ne_of_gt hcu_pos
    have hcv_ne : cv ≠ 0 := ne_of_gt hcv_pos
    have hd_ne : d ≠ 0 := ne_of_gt hd_pos
    have haa : 1 / cu * (a * a) = -(a * b) / cv := by
      dsimp only [a, b]; field_simp [hcu_ne, hcv_ne, hd_ne]
    rw [haa]
    have hsum1 : -(a * b) / cv + 1 / cv = (1 - a * b) / cv := by ring
    have h1 : 1 / cv * (cv * cv) = cv := by field_simp [hcv_ne]
    rw [hsum1, h1_sub_ab, h1]
    have h2 : cu * cv / cv = cu := by field_simp [hcv_ne]
    rw [h2]
    dsimp only [cu, cv, s]; ring
  have hsum_eq : ladderLaplacian (m := m) (fun _ => 1) (fun _ => 1) (fun _ => 1) +
      δ • (1 : Matrix _ _ ℝ) = ∑ i : ZMod m, (rankOne (pVec i) + rankOne (qVec i)) := by
    ext x y
    simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
      Matrix.sum_apply, rankOne_apply, star_trivial]
    cases x with
    | inl i =>
      cases y with
      | inl j =>
        rw [ladderLaplacian_inl_inl hm]
        have hne1 : i + 1 ≠ i := zmod_add_one_ne_self hm i
        have hne2 : i - 1 ≠ i := zmod_sub_one_ne_self hm i
        have hne3 : i + 1 ≠ i - 1 := zmod_add_one_ne_sub_one hm i
        have hterm : ∀ k : ZMod m, pVec k (Sum.inl i) * pVec k (Sum.inl j) +
            qVec k (Sum.inl i) * qVec k (Sum.inl j) =
            (if k = i then ru * ru * (cu * ((if j = i then cu else 0) -
                (if j = i + 1 then 1 else 0))) else 0) +
            (if k = i - 1 then ru * ru * (-((if j = i - 1 then cu else 0) -
                (if j = i then 1 else 0))) +
                rv * rv * (if j = i then b * b else 0) else 0) := by
          intro k
          simp only [pVec, qVec, Sum.inl.injEq, reduceCtorEq, ↓reduceIte, sub_zero]
          by_cases hki : k = i
          · subst hki
            have hne_sub : ¬ (k = k - 1) := Ne.symm hne2
            have hne_add : ¬ (k = k + 1) := Ne.symm hne1
            simp only [↓reduceIte, hne_sub, hne_add, sub_zero, add_zero]
            ring
          · by_cases hkm : k = i - 1
            · subst hkm
              have hk1 : i - 1 + 1 = i := sub_add_cancel i 1
              have hne_ik : ¬ (i = i - 1) := Ne.symm hne2
              simp only [hk1, ↓reduceIte, hne_ik, hki, zero_sub]
              by_cases hji : j = i
              · subst hji; simp [hne_ik]; ring
              · simp [hji]; split_ifs <;> ring
            · have hik : ¬ (i = k) := Ne.symm hki
              have hik1 : ¬ (i = k + 1) := fun h => hkm (by rw [h]; ring)
              simp [hik, hik1, hki, hkm]
        rw [Finset.sum_congr rfl (fun k _ => hterm k), Finset.sum_add_distrib]
        simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, hru_sq, hrv_sq]
        by_cases hji : j = i
        · subst hji; simp only [↓reduceIte, hne1.symm, hne2.symm, sub_zero, zero_sub, neg_neg, mul_one]
          linarith [hdiag_u]
        · by_cases hjp : j = i + 1
          · subst hjp
            simp only [Sum.inl.injEq, hne1, hne1.symm, hne3, ↓reduceIte, mul_zero, add_zero,
              zero_sub, mul_neg, mul_one, neg_zero]
            field_simp [ne_of_gt hcu_pos]
          · by_cases hjm : j = i - 1
            · subst hjm
              simp only [Sum.inl.injEq, hne2, hne2.symm, hne3.symm, ↓reduceIte, mul_zero, add_zero,
                sub_zero, zero_add]
              field_simp [ne_of_gt hcu_pos]
            · simp [hji, hjp, hjm, Ne.symm hji]
      | inr j =>
        rw [ladderLaplacian_inl_inr]
        have hne1 : i + 1 ≠ i := zmod_add_one_ne_self hm i
        have hne2 : i - 1 ≠ i := zmod_sub_one_ne_self hm i
        have hterm : ∀ k : ZMod m, pVec k (Sum.inl i) * pVec k (Sum.inr j) +
            qVec k (Sum.inl i) * qVec k (Sum.inr j) =
            (if k = i then (if j = i then -(ru * ru * cu * a) else 0) else 0) +
            (if k = i - 1 then
              (if j = i - 1 then ru * ru * a + rv * rv * b else 0) +
              (if j = i then -(rv * rv * cv * b) else 0) else 0) := by
          intro k
          simp only [pVec, qVec, Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq, ↓reduceIte,
            sub_zero, zero_sub, add_zero]
          by_cases hki : k = i
          · subst hki
            have hne_sub : ¬ (k = k - 1) := Ne.symm hne2
            have hne_add : ¬ (k = k + 1) := Ne.symm hne1
            simp only [↓reduceIte, hne_sub, hne_add, sub_zero, add_zero, neg_zero, mul_zero]
            by_cases hjk : j = k <;> simp [hjk]; ring
          · by_cases hkm : k = i - 1
            · subst hkm
              have hk1 : i - 1 + 1 = i := sub_add_cancel i 1
              have hne_ik : ¬ (i = i - 1) := Ne.symm hne2
              simp only [hk1, ↓reduceIte, hne_ik, hki, zero_sub]
              by_cases hji : j = i
              · subst hji; simp [hne_ik]; ring
              · by_cases hjm : j = i - 1
                · subst hjm; simp [hne2]; ring
                · simp [hji, hjm]
            · have hik : ¬ (i = k) := Ne.symm hki
              have hik1 : ¬ (i = k + 1) := fun h => hkm (by rw [h]; ring)
              simp [hik, hik1, hki, hkm]
        rw [Finset.sum_congr rfl (fun k _ => hterm k), Finset.sum_add_distrib]
        simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, hru_sq, hrv_sq, reduceCtorEq,
          mul_zero, add_zero]
        by_cases hji : j = i
        · subst hji
          simp only [↓reduceIte, hne2.symm, zero_add]
          have h1 : 1 / cu * cu * a = a := by field_simp [ne_of_gt hcu_pos]
          have h2 : 1 / cv * cv * b = b := by field_simp [ne_of_gt hcv_pos]
          rw [h1, h2]; linarith [hab_sum]
        · by_cases hjm : j = i - 1
          · subst hjm
            simp only [hne2, ↓reduceIte, zero_add, add_zero]
            have h1 : 1 / cu * a = a / cu := by ring
            have h2 : 1 / cv * b = b / cv := by ring
            linarith [hcancel_ab]
          · simp [hji, hjm]
    | inr i =>
      cases y with
      | inl j =>
        rw [ladderLaplacian_inr_inl]
        have hne1 : i + 1 ≠ i := zmod_add_one_ne_self hm i
        have hne2 : i - 1 ≠ i := zmod_sub_one_ne_self hm i
        have hterm : ∀ k : ZMod m, pVec k (Sum.inr i) * pVec k (Sum.inl j) +
            qVec k (Sum.inr i) * qVec k (Sum.inl j) =
            (if k = i then
              (if j = i then -(ru * ru * cu * a) else 0) +
              (if j = i + 1 then ru * ru * a + rv * rv * b else 0) else 0) +
            (if k = i - 1 then
              (if j = i then -(rv * rv * cv * b) else 0) else 0) := by
          intro k
          simp only [pVec, qVec, Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq, ↓reduceIte,
            sub_zero, zero_sub, add_zero]
          by_cases hki : k = i
          · subst hki
            have hne_sub : ¬ (k = k - 1) := Ne.symm hne2
            have hne_add : ¬ (k = k + 1) := Ne.symm hne1
            simp only [↓reduceIte, hne_sub, hne_add, add_zero]
            by_cases hjk : j = k
            · subst hjk; simp [hne1.symm]; ring
            · by_cases hjp : j = k + 1
              · subst hjp; simp [hne1]; ring
              · simp [hjk, hjp]
          · by_cases hkm : k = i - 1
            · subst hkm
              have hk1 : i - 1 + 1 = i := sub_add_cancel i 1
              have hne_ik : ¬ (i = i - 1) := Ne.symm hne2
              simp only [hk1, ↓reduceIte, hne_ik, hki, zero_add, neg_zero, mul_zero]
              by_cases hji : j = i <;> simp [hji]; ring
            · have hik : ¬ (i = k) := Ne.symm hki
              have hik1 : ¬ (i = k + 1) := fun h => hkm (by rw [h]; ring)
              simp [hik, hik1, hki, hkm]
        rw [Finset.sum_congr rfl (fun k _ => hterm k), Finset.sum_add_distrib]
        simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, hru_sq, hrv_sq, reduceCtorEq,
          mul_zero, add_zero]
        by_cases hji : j = i
        · subst hji
          simp only [↓reduceIte, hne1.symm, add_zero]
          have h1 : 1 / cu * cu * a = a := by field_simp [ne_of_gt hcu_pos]
          have h2 : 1 / cv * cv * b = b := by field_simp [ne_of_gt hcv_pos]
          rw [h1, h2]; linarith [hab_sum]
        · by_cases hjp : j = i + 1
          · subst hjp
            simp only [hne1, ↓reduceIte, zero_add, add_zero]
            have h1 : 1 / cu * a = a / cu := by ring
            have h2 : 1 / cv * b = b / cv := by ring
            linarith [hcancel_ab]
          · simp [hji, hjp]
      | inr j =>
        rw [ladderLaplacian_inr_inr hm]
        have hne1 : i + 1 ≠ i := zmod_add_one_ne_self hm i
        have hne2 : i - 1 ≠ i := zmod_sub_one_ne_self hm i
        have hne3 : i + 1 ≠ i - 1 := zmod_add_one_ne_sub_one hm i
        have hterm : ∀ k : ZMod m, pVec k (Sum.inr i) * pVec k (Sum.inr j) +
            qVec k (Sum.inr i) * qVec k (Sum.inr j) =
            (if k = i then
              ru * ru * (if j = i then a * a else 0) +
              rv * rv * ((if j = i then (1 : ℝ) else 0) - (if j = i + 1 then cv else 0)) else 0) +
            (if k = i - 1 then
              rv * rv * (cv * (-(if j = i - 1 then (1 : ℝ) else 0) +
                (if j = i then cv else 0))) else 0) := by
          intro k
          simp only [pVec, qVec, Sum.inr.injEq, reduceCtorEq, ↓reduceIte, sub_zero, zero_sub]
          by_cases hki : k = i
          · subst hki
            have hne_sub : ¬ (k = k - 1) := Ne.symm hne2
            have hne_add : ¬ (k = k + 1) := Ne.symm hne1
            simp only [↓reduceIte, hne_sub, hne_add, add_zero]
            by_cases hjk : j = k
            · subst hjk; simp [hne1.symm]; ring
            · simp [hjk]; split_ifs <;> ring
          · by_cases hkm : k = i - 1
            · subst hkm
              have hk1 : i - 1 + 1 = i := sub_add_cancel i 1
              have hne_ik : ¬ (i = i - 1) := Ne.symm hne2
              simp only [hk1, ↓reduceIte, hne_ik, hki, zero_add, neg_zero, mul_zero]
              ring
            · have hik : ¬ (i = k) := Ne.symm hki
              have hik1 : ¬ (i = k + 1) := fun h => hkm (by rw [h]; ring)
              simp [hik, hik1, hki, hkm]
        rw [Finset.sum_congr rfl (fun k _ => hterm k), Finset.sum_add_distrib]
        simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, hru_sq, hrv_sq]
        by_cases hji : j = i
        · subst hji; simp only [↓reduceIte, hne1.symm, hne2.symm, sub_zero, neg_zero, zero_add, mul_one]
          linarith [hdiag_v]
        · by_cases hjp : j = i + 1
          · subst hjp
            simp only [Sum.inr.injEq, hne1, hne1.symm, hne3, ↓reduceIte, mul_zero, zero_add,
              zero_sub, mul_neg, neg_zero, add_zero]
            field_simp [ne_of_gt hcv_pos]
          · by_cases hjm : j = i - 1
            · subst hjm
              simp only [Sum.inr.injEq, hne2, hne2.symm, hne3.symm, ↓reduceIte, mul_zero, sub_zero,
                add_zero, zero_add, mul_neg, mul_one]
              field_simp [ne_of_gt hcv_pos]
            · simp [hji, hjp, hjm, Ne.symm hji]
  have hcard : Fintype.card (ZMod m ⊕ ZMod m) = 2 * m := by
    simp [Fintype.card_sum, ZMod.card, two_mul]
  let e : Fin (2 * m) ≃ (ZMod m ⊕ ZMod m) := (Fintype.equivFinOfCardEq hcard).symm
  refine ⟨fun c => Sum.elim pVec qVec (e c), fun c => ?_, ?_⟩
  · dsimp only
    cases h : e c with
    | inl i => exact hp_supp i
    | inr i => exact hq_supp i
  · rw [hsum_eq]
    symm
    rw [Equiv.sum_comp e (fun z => rankOne (Sum.elim pVec qVec z)), Fintype.sum_sum_type,
      ← Finset.sum_add_distrib]
    rfl

/-- **Theorem 1.4 (Strictly Positive Definite Shifted Even Circular Ladders over `ℝ` and `ℂ`):**
    For EVERY `r ≥ 2` and EVERY `δ ≥ 0`,
      `frank 3 (L(C_{2r} □ K_2) + δ I_{4r}) = 4 * r`
    and
      `frank 3 (W Wᵀ + δ I_{4r}) = 4 * r`
    over BOTH `ℝ` and `ℂ` (and both are strictly `Matrix.PosDef` whenever `δ > 0`)! -/
theorem even_ladder_pd_shift_frank3_eq {𝕜 : Type*} [RCLike 𝕜]
    {r : ℕ} [NeZero (2 * r)] (hr : 2 ≤ r) {δ : ℝ} (hδ : 0 ≤ δ) :
    frank 3 ((ladderLaplacian (m := 2 * r) (fun _ => 1) (fun _ => 1) (fun _ => 1) +
        δ • (1 : Matrix _ _ ℝ)).map (RCLike.ofReal : ℝ → 𝕜)) = ((4 * r : ℕ) : ℕ∞) := by
  have hm : 3 ≤ 2 * r := by omega
  have hupper_R : HasWidthKFactorization 3 (4 * r)
      (ladderLaplacian (m := 2 * r) (fun _ => 1) (fun _ => 1) (fun _ => 1) + δ • 1) := by
    have h := shifted_circular_ladder_width3_factorization (m := 2 * r) hm hδ
    have h4 : 2 * (2 * r) = 4 * r := by ring
    rwa [h4] at h
  have hupper := frank_le_of_hasWidthKFactorization (hasWidthKFactorization_ofReal (𝕜 := 𝕜) hupper_R)
  have hofReal_ne : ∀ t : ℝ, ((t : 𝕜) ≠ 0) ↔ t ≠ 0 := fun t => by
    constructor
    · intro h ht; exact h (by simp [ht])
    · intro ht h; exact ht (RCLike.ofReal_injective (h.trans (map_zero _).symm))
  have hlower : ((4 * r : ℕ) : ℕ∞) ≤ frank 3
      ((ladderLaplacian (m := 2 * r) (fun _ => 1) (fun _ => 1) (fun _ => 1) +
        δ • (1 : Matrix _ _ ℝ)).map (RCLike.ofReal : ℝ → 𝕜)) := by
    refine even_ladder_graph_frank3_lower_bound hr _ ?_ ?_ ?_ ?_
    · intro i j hij
      rw [Matrix.map_apply, hofReal_ne, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply,
        ladderLaplacian_inl_inl hm]
      simp only [Sum.inl.injEq, hij, hij.symm, ↓reduceIte, smul_zero, add_zero]
      by_cases h1 : j = i + 1 <;> by_cases h2 : j = i - 1 <;> simp [h1, h2]
    · intro i j hij
      rw [Matrix.map_apply, hofReal_ne, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply,
        ladderLaplacian_inr_inr hm]
      simp only [Sum.inr.injEq, hij, hij.symm, ↓reduceIte, smul_zero, add_zero]
      by_cases h1 : j = i + 1 <;> by_cases h2 : j = i - 1 <;> simp [h1, h2]
    · intro i j
      rw [Matrix.map_apply, hofReal_ne, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply,
        ladderLaplacian_inl_inr]
      simp only [reduceCtorEq, ↓reduceIte, smul_zero, add_zero]
      by_cases h : j = i <;> simp [h]
    · intro i j
      rw [Matrix.map_apply, hofReal_ne, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply,
        ladderLaplacian_inr_inl]
      simp only [reduceCtorEq, ↓reduceIte, smul_zero, add_zero]
      by_cases h : j = i <;> simp [h]
  exact le_antisymm hupper hlower

theorem even_ladder_unsigned_pd_shift_frank3_eq {𝕜 : Type*} [RCLike 𝕜]
    {r : ℕ} [NeZero (2 * r)] (hr : 2 ≤ r) {δ : ℝ} (hδ : 0 ≤ δ) :
    frank 3 ((ladderUnsignedGram (m := 2 * r) (fun _ => 1) (fun _ => 1) (fun _ => 1) +
        δ • (1 : Matrix _ _ ℝ)).map (RCLike.ofReal : ℝ → 𝕜)) = ((4 * r : ℕ) : ℕ∞) := by
  have hsq : ∀ x : ZMod (2 * r) ⊕ ZMod (2 * r), ladderSign x * ladderSign x = 1 := fun x => by
    dsimp only [ladderSign]; cases ladderColor x <;> norm_num
  have hswitch : (ladderUnsignedGram (m := 2 * r) (fun _ => 1) (fun _ => 1) (fun _ => 1) +
        δ • (1 : Matrix _ _ ℝ)).map (RCLike.ofReal : ℝ → 𝕜) =
      Matrix.of (fun p q => (ladderSign p : 𝕜) *
        ((ladderLaplacian (m := 2 * r) (fun _ => 1) (fun _ => 1) (fun _ => 1) +
          δ • (1 : Matrix _ _ ℝ)).map (RCLike.ofReal : ℝ → 𝕜)) p q * star (ladderSign q : 𝕜)) := by
    ext p q
    have hR := congr_fun (congr_fun
      (ladderLaplacian_diag_switch_eq_unsignedGram (r := r) (by omega)
        (fun _ => 1) (fun _ => 1) (fun _ => 1)) p) q
    simp only [Matrix.of_apply] at hR
    simp only [Matrix.map_apply, Matrix.of_apply, Matrix.add_apply, Matrix.smul_apply,
      Matrix.one_apply, smul_eq_mul, RCLike.star_def, RCLike.conj_ofReal]
    rw [← hR]
    by_cases hpq : p = q
    · subst hpq
      simp only [↓reduceIte, mul_one, RCLike.ofReal_add, RCLike.ofReal_mul]
      have hsq_k : (ladderSign p : 𝕜) * (ladderSign p : 𝕜) = 1 := by exact_mod_cast hsq p
      calc
        (ladderSign p : 𝕜) * (ladderLaplacian (fun _ => 1) (fun _ => 1) (fun _ => 1) p p : 𝕜) *
            (ladderSign p : 𝕜) + (δ : 𝕜)
            = (ladderSign p : 𝕜) * (ladderLaplacian (fun _ => 1) (fun _ => 1) (fun _ => 1) p p : 𝕜) *
                (ladderSign p : 𝕜) + ((ladderSign p : 𝕜) * (ladderSign p : 𝕜)) * (δ : 𝕜) := by
              rw [hsq_k, one_mul]
        _ = (ladderSign p : 𝕜) * ((ladderLaplacian (fun _ => 1) (fun _ => 1) (fun _ => 1) p p : 𝕜) +
              (δ : 𝕜)) * (ladderSign p : 𝕜) := by ring
    · simp only [hpq, ↓reduceIte, mul_zero, add_zero, RCLike.ofReal_mul]
  rw [hswitch, frank_diag_scale 3 _ (fun x => (ladderSign x : 𝕜))
    (fun x => by exact_mod_cast ladderSign_ne_zero x)]
  exact even_ladder_pd_shift_frank3_eq hr hδ

/-- For `δ > 0`, `L(C_{2r} □ K_2) + δ I` is strictly positive definite (`Matrix.PosDef`) over `ℝ`! -/
theorem even_ladder_pd_shift_posDef_real {r : ℕ} [NeZero (2 * r)] (hr : 2 ≤ r)
    {δ : ℝ} (hδ : 0 < δ) :
    (ladderLaplacian (m := 2 * r) (fun _ => 1) (fun _ => 1) (fun _ => 1) +
      δ • (1 : Matrix _ _ ℝ)).PosDef := by
  have hL_psd : (ladderLaplacian (m := 2 * r) (fun _ => 1) (fun _ => 1) (fun _ => 1)).PosSemidef :=
    posSemidef_of_hasWidthKFactorization_real
      (weighted_circular_ladder_width3_factorization (m := 2 * r) (by omega)
        (fun _ => zero_lt_one) (fun _ => zero_lt_one) (fun _ => zero_lt_one))
  have hI_pd : (δ • (1 : Matrix (ZMod (2 * r) ⊕ ZMod (2 * r)) (ZMod (2 * r) ⊕ ZMod (2 * r)) ℝ)).PosDef :=
    Matrix.PosDef.smul Matrix.PosDef.one hδ
  rw [add_comm]
  exact hI_pd.add_posSemidef hL_psd

/-- For `δ > 0`, `W Wᵀ + δ I` is strictly positive definite (`Matrix.PosDef`) over `ℝ`! -/
theorem even_ladder_unsigned_pd_shift_posDef_real {r : ℕ} [NeZero (2 * r)] (hr : 2 ≤ r)
    {δ : ℝ} (hδ : 0 < δ) :
    (ladderUnsignedGram (m := 2 * r) (fun _ => 1) (fun _ => 1) (fun _ => 1) +
      δ • (1 : Matrix _ _ ℝ)).PosDef := by
  have hL_fact := weighted_circular_ladder_width3_factorization (m := 2 * r) (by omega)
    (α := fun _ => 1) (β := fun _ => 1) (γ := fun _ => 1)
    (fun _ => zero_lt_one) (fun _ => zero_lt_one) (fun _ => zero_lt_one)
  have hW_fact : HasWidthKFactorization 3 (2 * (2 * r))
      (ladderUnsignedGram (m := 2 * r) (fun _ => 1) (fun _ => 1) (fun _ => 1)) := by
    have hsw := hasWidthKFactorization_diag_scale ladderSign hL_fact
    have heq : (Matrix.of fun p q => ladderSign p *
        ladderLaplacian (m := 2 * r) (fun _ => 1) (fun _ => 1) (fun _ => 1) p q *
        star (ladderSign q)) =
        ladderUnsignedGram (m := 2 * r) (fun _ => 1) (fun _ => 1) (fun _ => 1) := by
      simpa [star_trivial] using ladderLaplacian_diag_switch_eq_unsignedGram (r := r) (by omega)
        (fun _ => 1) (fun _ => 1) (fun _ => 1)
    rwa [heq] at hsw
  have hW_psd : (ladderUnsignedGram (m := 2 * r) (fun _ => 1) (fun _ => 1) (fun _ => 1)).PosSemidef :=
    posSemidef_of_hasWidthKFactorization_real hW_fact
  have hI_pd : (δ • (1 : Matrix (ZMod (2 * r) ⊕ ZMod (2 * r)) (ZMod (2 * r) ⊕ ZMod (2 * r)) ℝ)).PosDef :=
    Matrix.PosDef.smul Matrix.PosDef.one hδ
  rw [add_comm]
  exact hI_pd.add_posSemidef hW_psd

/-- For `δ > 0`, `L(C_{2r} □ K_2) + δ I` is also strictly positive definite (`Matrix.PosDef`) over `ℂ`! -/
theorem even_ladder_pd_shift_posDef_complex {r : ℕ} [NeZero (2 * r)] (hr : 2 ≤ r)
    {δ : ℝ} (hδ : 0 < δ) :
    ((ladderLaplacian (m := 2 * r) (fun _ => 1) (fun _ => 1) (fun _ => 1) +
      δ • (1 : Matrix _ _ ℝ)).map (RCLike.ofReal : ℝ → ℂ)).PosDef := by
  have hL_psd : ((ladderLaplacian (m := 2 * r) (fun _ => 1) (fun _ => 1) (fun _ => 1)).map
      (RCLike.ofReal : ℝ → ℂ)).PosSemidef :=
    posSemidef_of_hasWidthKFactorization_complex
      (hasWidthKFactorization_ofReal (𝕜 := ℂ)
        (weighted_circular_ladder_width3_factorization (m := 2 * r) (by omega)
          (fun _ => zero_lt_one) (fun _ => zero_lt_one) (fun _ => zero_lt_one)))
  have hI_pd : (δ • (1 : Matrix (ZMod (2 * r) ⊕ ZMod (2 * r)) (ZMod (2 * r) ⊕ ZMod (2 * r)) ℂ)).PosDef :=
    Matrix.PosDef.smul Matrix.PosDef.one hδ
  have heq : (ladderLaplacian (m := 2 * r) (fun _ => 1) (fun _ => 1) (fun _ => 1) +
      δ • (1 : Matrix _ _ ℝ)).map (RCLike.ofReal : ℝ → ℂ) =
      (ladderLaplacian (m := 2 * r) (fun _ => 1) (fun _ => 1) (fun _ => 1)).map (RCLike.ofReal : ℝ → ℂ) +
      δ • (1 : Matrix _ _ ℂ) := by
    ext p q
    by_cases hpq : p = q <;> simp [hpq, Complex.real_smul]
  rw [heq, add_comm]
  exact hI_pd.add_posSemidef hL_psd

/-- For `δ > 0`, `W Wᵀ + δ I` is also strictly positive definite (`Matrix.PosDef`) over `ℂ`! -/
theorem even_ladder_unsigned_pd_shift_posDef_complex {r : ℕ} [NeZero (2 * r)] (hr : 2 ≤ r)
    {δ : ℝ} (hδ : 0 < δ) :
    ((ladderUnsignedGram (m := 2 * r) (fun _ => 1) (fun _ => 1) (fun _ => 1) +
      δ • (1 : Matrix _ _ ℝ)).map (RCLike.ofReal : ℝ → ℂ)).PosDef := by
  have hL_fact := weighted_circular_ladder_width3_factorization (m := 2 * r) (by omega)
    (α := fun _ => 1) (β := fun _ => 1) (γ := fun _ => 1)
    (fun _ => zero_lt_one) (fun _ => zero_lt_one) (fun _ => zero_lt_one)
  have hW_fact : HasWidthKFactorization 3 (2 * (2 * r))
      (ladderUnsignedGram (m := 2 * r) (fun _ => 1) (fun _ => 1) (fun _ => 1)) := by
    have hsw := hasWidthKFactorization_diag_scale ladderSign hL_fact
    have heq : (Matrix.of fun p q => ladderSign p *
        ladderLaplacian (m := 2 * r) (fun _ => 1) (fun _ => 1) (fun _ => 1) p q *
        star (ladderSign q)) =
        ladderUnsignedGram (m := 2 * r) (fun _ => 1) (fun _ => 1) (fun _ => 1) := by
      simpa [star_trivial] using ladderLaplacian_diag_switch_eq_unsignedGram (r := r) (by omega)
        (fun _ => 1) (fun _ => 1) (fun _ => 1)
    rwa [heq] at hsw
  have hW_psd : ((ladderUnsignedGram (m := 2 * r) (fun _ => 1) (fun _ => 1) (fun _ => 1)).map
      (RCLike.ofReal : ℝ → ℂ)).PosSemidef :=
    posSemidef_of_hasWidthKFactorization_complex (hasWidthKFactorization_ofReal (𝕜 := ℂ) hW_fact)
  have hI_pd : (δ • (1 : Matrix (ZMod (2 * r) ⊕ ZMod (2 * r)) (ZMod (2 * r) ⊕ ZMod (2 * r)) ℂ)).PosDef :=
    Matrix.PosDef.smul Matrix.PosDef.one hδ
  have heq : (ladderUnsignedGram (m := 2 * r) (fun _ => 1) (fun _ => 1) (fun _ => 1) +
      δ • (1 : Matrix _ _ ℝ)).map (RCLike.ofReal : ℝ → ℂ) =
      (ladderUnsignedGram (m := 2 * r) (fun _ => 1) (fun _ => 1) (fun _ => 1)).map (RCLike.ofReal : ℝ → ℂ) +
      δ • (1 : Matrix _ _ ℂ) := by
    ext p q
    by_cases hpq : p = q <;> simp [hpq, Complex.real_smul]
  rw [heq, add_comm]
  exact hI_pd.add_posSemidef hW_psd

end CubeFW3
