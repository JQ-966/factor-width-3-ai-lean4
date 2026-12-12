import CubeFW3.Defs
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.FinCases

open scoped Matrix BigOperators

namespace CubeFW3

variable {𝕜 : Type*} [RCLike 𝕜]

/-! ### Graph Properties of a Matrix over a Bipartition `color : ι → Bool` -/

/-- Ordered cross-part pairs `(u, w)` with `color u = false` and `color w = true`. -/
def crossPairs {ι : Type*} [Fintype ι] (color : ι → Bool) : Finset (ι × ι) :=
  Finset.univ.filter fun p => color p.1 = false ∧ color p.2 = true

@[simp]
lemma mem_crossPairs {ι : Type*} [Fintype ι] {color : ι → Bool} {p : ι × ι} :
    p ∈ crossPairs color ↔ color p.1 = false ∧ color p.2 = true := by
  simp [crossPairs]

/-- The edges of `G(A)` oriented from the `false` part to the `true` part. -/
noncomputable def bipEdges {ι : Type*} [Fintype ι] (color : ι → Bool) (A : Matrix ι ι 𝕜) :
    Finset (ι × ι) := by
  classical
  exact (crossPairs color).filter fun p => A p.1 p.2 ≠ 0

lemma mem_bipEdges {ι : Type*} [Fintype ι] {color : ι → Bool} {A : Matrix ι ι 𝕜} {p : ι × ι} :
    p ∈ bipEdges color A ↔ color p.1 = false ∧ color p.2 = true ∧ A p.1 p.2 ≠ 0 := by
  classical
  simp [bipEdges, and_assoc]

/-- A matrix `A` is bipartite with respect to `color : ι → Bool` if every nonzero off-diagonal
    entry connects opposite color classes. -/
def IsBipartite {ι : Type*} (color : ι → Bool) (A : Matrix ι ι 𝕜) : Prop :=
  ∀ x y : ι, x ≠ y → A x y ≠ 0 → color x ≠ color y

/-- Neighbors of vertex `x` in the matrix graph `G(A)`. -/
noncomputable def neighbors {ι : Type*} [Fintype ι] (A : Matrix ι ι 𝕜) (x : ι) : Finset ι := by
  classical
  exact Finset.univ.filter fun y => y ≠ x ∧ A x y ≠ 0

lemma mem_neighbors {ι : Type*} [Fintype ι] {A : Matrix ι ι 𝕜} {x y : ι} :
    y ∈ neighbors A x ↔ y ≠ x ∧ A x y ≠ 0 := by
  classical
  simp [neighbors]

/-- Degree of vertex `x` in the matrix graph `G(A)`. -/
noncomputable def matDeg {ι : Type*} [Fintype ι] (A : Matrix ι ι 𝕜) (x : ι) : ℕ :=
  (neighbors A x).card

/-- Number of odd-degree vertices `o(G(A))`. -/
noncomputable def oddVertCount {ι : Type*} [Fintype ι] (A : Matrix ι ι 𝕜) : ℕ :=
  (Finset.univ.filter fun x => Odd (matDeg A x)).card

/-- Common neighbors of `a` and `b` in the opposite color class of `G(A)`. -/
noncomputable def commonNeighbors {ι : Type*} [Fintype ι]
    (color : ι → Bool) (A : Matrix ι ι 𝕜) (a b : ι) : Finset ι := by
  classical
  exact Finset.univ.filter fun c => color c ≠ color a ∧ A a c ≠ 0 ∧ A b c ≠ 0

lemma mem_commonNeighbors {ι : Type*} [Fintype ι]
    {color : ι → Bool} {A : Matrix ι ι 𝕜} {a b c : ι} :
    c ∈ commonNeighbors color A a b ↔ color c ≠ color a ∧ A a c ≠ 0 ∧ A b c ≠ 0 := by
  classical
  simp [commonNeighbors]

/-- `G(A)` is `K_{2,3}`-free (with respect to bipartition `color`): any two distinct vertices
    of the same color have at most `2` common neighbors in the opposite color class. -/
def IsK23Free {ι : Type*} [Fintype ι] (color : ι → Bool) (A : Matrix ι ι 𝕜) : Prop :=
  ∀ a b : ι, a ≠ b → color a = color b → (commonNeighbors color A a b).card ≤ 2

/-! ### `ZMod 2` Parity Vector Utilities -/

/-- Indicator vector in `ι → ZMod 2` of a finite set `S : Finset ι`. -/
def finsetVec {ι : Type*} [DecidableEq ι] (S : Finset ι) : ι → ZMod 2 :=
  fun x => if x ∈ S then 1 else 0

/-- Parity vector `1_a + 1_b` in `ι → ZMod 2`. -/
def pairVec {ι : Type*} [DecidableEq ι] (a b : ι) : ι → ZMod 2 :=
  fun x => (if x = a then 1 else 0) + (if x = b then 1 else 0)

/-- Hamming weight `|{x : f x ≠ 0}|` of a vector `f : ι → ZMod 2`. -/
def hamming {ι : Type*} [Fintype ι] (f : ι → ZMod 2) : ℕ :=
  (Finset.univ.filter fun x => f x ≠ 0).card

lemma hamming_add_le {ι : Type*} [Fintype ι] [DecidableEq ι] (f g : ι → ZMod 2) :
    hamming (f + g) ≤ hamming f + hamming g := by
  have hsub : (Finset.univ.filter fun x => (f + g) x ≠ 0) ⊆
      (Finset.univ.filter fun x => f x ≠ 0) ∪ (Finset.univ.filter fun x => g x ≠ 0) := by
    intro x hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Pi.add_apply, Finset.mem_union] at hx ⊢
    by_contra h
    push Not at h
    exact hx (by simp [h.1, h.2])
  exact (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)

lemma hamming_sum_le {ι α : Type*} [Fintype ι] [DecidableEq ι] [DecidableEq α]
    (s : Finset α) (f : α → ι → ZMod 2) :
    hamming (∑ a ∈ s, f a) ≤ ∑ a ∈ s, hamming (f a) := by
  induction s using Finset.induction_on with
  | empty => simp [hamming]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (hamming_add_le _ _).trans (Nat.add_le_add_left ih _)

lemma hamming_pairVec_le_two {ι : Type*} [Fintype ι] [DecidableEq ι] (a b : ι) :
    hamming (pairVec a b) ≤ 2 := by
  have hsub : (Finset.univ.filter fun x => pairVec a b x ≠ 0) ⊆ {a, b} := by
    intro x hx
    rw [Finset.mem_filter] at hx
    simp only [Finset.mem_insert, Finset.mem_singleton]
    by_contra h
    push Not at h
    exact hx.2 (by simp [pairVec, h.1, h.2])
  exact (Finset.card_le_card hsub).trans (Finset.card_le_two)

lemma zmod2_add_self (x : ZMod 2) : x + x = 0 := by
  fin_cases x <;> decide

lemma zmod2_natCast_ne_zero_iff (n : ℕ) : (n : ZMod 2) ≠ 0 ↔ Odd n := by
  rw [ne_eq, ZMod.natCast_eq_zero_iff, Nat.odd_iff]
  omega

lemma hamming_le_two_of_support_le_three_sum_zero {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : ι → ZMod 2) (S : Finset ι) (hS : S.card ≤ 3)
    (hsupp : ∀ x, f x ≠ 0 → x ∈ S) (hsum : ∑ x : ι, f x = 0) :
    hamming f ≤ 2 := by
  let T := Finset.univ.filter fun x => f x ≠ 0
  have hTsub : T ⊆ S := fun x hx => hsupp x (Finset.mem_filter.mp hx).2
  have hTle3 : T.card ≤ 3 := (Finset.card_le_card hTsub).trans hS
  have hsumT : (T.card : ZMod 2) = 0 := by
    have h1 : ∑ x : ι, f x = ∑ x ∈ T, f x := by
      symm
      refine Finset.sum_subset (Finset.subset_univ T) fun x _ hx => ?_
      simp only [T, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hx
      exact hx
    have h2 : ∑ x ∈ T, f x = ∑ _x ∈ T, (1 : ZMod 2) := by
      refine Finset.sum_congr rfl fun x hx => ?_
      have hne : f x ≠ 0 := (Finset.mem_filter.mp hx).2
      generalize f x = z at hne
      fin_cases z
      · exact absurd rfl hne
      · rfl
    rw [← hsum, h1, h2, Finset.sum_const, nsmul_eq_mul, mul_one]
  have heven : 2 ∣ T.card := (ZMod.natCast_eq_zero_iff T.card 2).mp hsumT
  change T.card ≤ 2
  omega

lemma sum_finsetVec_eq_zero_of_card_two {ι : Type*} [Fintype ι] [DecidableEq ι]
    (e : Finset ι) (he : e.card = 2) :
    ∑ x : ι, finsetVec e x = 0 := by
  have h1 : ∑ x : ι, finsetVec e x = (e.card : ZMod 2) := by
    simp [finsetVec]
  rw [h1, he]
  decide

lemma pairVec_eq_finsetVec_of_ne {ι : Type*} [DecidableEq ι] {a b : ι} (hab : a ≠ b) :
    pairVec a b = finsetVec {a, b} := by
  ext x
  by_cases hxa : x = a
  · subst hxa; simp [pairVec, finsetVec, hab]
  · by_cases hxb : x = b
    · subst hxb; simp [pairVec, finsetVec, hxa]
    · simp [pairVec, finsetVec, hxa, hxb]

lemma hamming_finsetVec_add_pairVec_le_two {ι : Type*} [Fintype ι] [DecidableEq ι]
    (e : Finset ι) (he : e.card = 2) (a c : ι) (ha : a ∈ e) :
    hamming (finsetVec e + pairVec a c) ≤ 2 := by
  rcases Finset.card_eq_two.mp he with ⟨x, y, hxy, rfl⟩
  have hax : a = x ∨ a = y := by simpa using ha
  rcases hax with rfl | rfl
  · have heq : finsetVec {a, y} + pairVec a c = pairVec y c := by
      ext z
      rw [← pairVec_eq_finsetVec_of_ne hxy]
      simp only [Pi.add_apply, pairVec]
      have h1 : (if z = a then (1 : ZMod 2) else 0) + (if z = a then (1 : ZMod 2) else 0) = 0 :=
        zmod2_add_self _
      calc
        (if z = a then (1 : ZMod 2) else 0) + (if z = y then 1 else 0) +
            ((if z = a then 1 else 0) + (if z = c then 1 else 0))
            = ((if z = a then (1 : ZMod 2) else 0) + (if z = a then 1 else 0)) +
              ((if z = y then 1 else 0) + (if z = c then 1 else 0)) := by ring
        _ = (if z = y then 1 else 0) + (if z = c then 1 else 0) := by rw [h1, zero_add]
    rw [heq]; exact hamming_pairVec_le_two y c
  · have heq : finsetVec {x, a} + pairVec a c = pairVec x c := by
      ext z
      rw [← pairVec_eq_finsetVec_of_ne hxy]
      simp only [Pi.add_apply, pairVec]
      have h1 : (if z = a then (1 : ZMod 2) else 0) + (if z = a then (1 : ZMod 2) else 0) = 0 :=
        zmod2_add_self _
      calc
        (if z = x then (1 : ZMod 2) else 0) + (if z = a then 1 else 0) +
            ((if z = a then 1 else 0) + (if z = c then 1 else 0))
            = ((if z = a then (1 : ZMod 2) else 0) + (if z = a then 1 else 0)) +
              ((if z = x then 1 else 0) + (if z = c then 1 else 0)) := by ring
        _ = (if z = x then 1 else 0) + (if z = c then 1 else 0) := by rw [h1, zero_add]
    rw [heq]; exact hamming_pairVec_le_two x c

/-! ### Main Theorem 1.1: Universal Parity Lower Bound for `K_{2,3}`-Free Bipartite Graphs -/

/-- For a Hermitian bipartite matrix `A`, the mod-2 degree vector equals the sum of
    `pairVec p.1 p.2` over all oriented edges `p ∈ bipEdges color A`. -/
lemma deg_mod2_eq_sum_bipEdges {ι : Type*} [Fintype ι] [DecidableEq ι]
    (color : ι → Bool) (A : Matrix ι ι 𝕜)
    (hH : Aᴴ = A) (hbip : IsBipartite color A) (x : ι) :
    (matDeg A x : ZMod 2) = ∑ p ∈ bipEdges color A, pairVec p.1 p.2 x := by
  classical
  have hsym : ∀ a b : ι, A a b ≠ 0 ↔ A b a ≠ 0 := by
    intro a b
    have heq : A b a = star (A a b) := by
      have := congr_fun (congr_fun hH b) a
      simpa [Matrix.conjTranspose_apply] using this.symm
    rw [heq]
    exact star_ne_zero.symm
  cases hcx : color x
  · -- color x = false
    have hcard : matDeg A x = ((bipEdges color A).filter fun p => p.1 = x).card := by
      refine Finset.card_bij (fun y _ => (x, y)) ?_ ?_ ?_
      · intro y hy
        rw [mem_neighbors] at hy
        have hcy : color y = true := by
          have hne := hbip x y hy.1.symm hy.2
          rw [hcx] at hne
          cases hcy' : color y <;> simp_all
        rw [Finset.mem_filter, mem_bipEdges]
        exact ⟨⟨hcx, hcy, hy.2⟩, rfl⟩
      · intro y₁ _ y₂ _ h; exact (Prod.mk.inj h).2
      · intro p hp
        rw [Finset.mem_filter, mem_bipEdges] at hp
        rcases hp with ⟨⟨_, hcp2, hne⟩, rfl⟩
        refine ⟨p.2, ?_, rfl⟩
        rw [mem_neighbors]
        refine ⟨fun h => by rw [h, hcx] at hcp2; exact Bool.noConfusion hcp2, hne⟩
    rw [hcard]
    have hterm : ∀ p ∈ bipEdges color A, pairVec p.1 p.2 x = if p.1 = x then 1 else 0 := by
      intro p hp
      rw [mem_bipEdges] at hp
      have hne2 : x ≠ p.2 := fun h => by rw [h, hp.2.1] at hcx; exact Bool.noConfusion hcx
      simp only [pairVec, hne2, ↓reduceIte, add_zero]
      by_cases h1 : x = p.1
      · subst h1; simp
      · have h1' : p.1 ≠ x := Ne.symm h1; simp [h1, h1']
    rw [Finset.sum_congr rfl hterm]
    simp
  · -- color x = true
    have hcard : matDeg A x = ((bipEdges color A).filter fun p => p.2 = x).card := by
      refine Finset.card_bij (fun y _ => (y, x)) ?_ ?_ ?_
      · intro y hy
        rw [mem_neighbors] at hy
        have hcy : color y = false := by
          have hne := hbip x y hy.1.symm hy.2
          rw [hcx] at hne
          cases hcy' : color y <;> simp_all
        have hne' : A y x ≠ 0 := (hsym x y).mp hy.2
        rw [Finset.mem_filter, mem_bipEdges]
        exact ⟨⟨hcy, hcx, hne'⟩, rfl⟩
      · intro y₁ _ y₂ _ h; exact (Prod.mk.inj h).1
      · intro p hp
        rw [Finset.mem_filter, mem_bipEdges] at hp
        rcases hp with ⟨⟨hcp1, _, hne⟩, rfl⟩
        refine ⟨p.1, ?_, rfl⟩
        rw [mem_neighbors]
        refine ⟨fun h => by rw [h, hcx] at hcp1; exact Bool.noConfusion hcp1, (hsym p.1 p.2).mp hne⟩
    rw [hcard]
    have hterm : ∀ p ∈ bipEdges color A, pairVec p.1 p.2 x = if p.2 = x then 1 else 0 := by
      intro p hp
      rw [mem_bipEdges] at hp
      have hne1 : x ≠ p.1 := fun h => by rw [h, hp.1] at hcx; exact Bool.noConfusion hcx
      simp only [pairVec, hne1, ↓reduceIte, zero_add]
      by_cases h2 : x = p.2
      · subst h2; simp
      · have h2' : p.2 ≠ x := Ne.symm h2; simp [h2, h2']
    rw [Finset.sum_congr rfl hterm]
    simp

/-- Number of pure columns (supported within a single bipartition class) in a family `v`. -/
noncomputable def pureColCount {ι : Type*} [Fintype ι] {m : ℕ}
    (color : ι → Bool) (v : Fin m → (ι → 𝕜)) : ℕ :=
  (Finset.univ.filter fun j : Fin m =>
    ((vecSupport (v j)).filter fun x => color x = false).card *
    ((vecSupport (v j)).filter fun x => color x = true).card = 0).card

/-- **Theorem 1.1 (Sharpened Parity Lower Bound with Pure-Column Surplus).**
    For any `K_{2,3}`-free bipartite matrix `A` over `𝕜 ∈ {ℝ, ℂ}` and any distinct-support
    width-`3` factorization `A = ∑ j, v_j v_j*` of length `m'`,
      `2 * |E(G(A))| + o(G(A)) + 2 * pureColCount color v ≤ 4 * m'`. -/
theorem bipartite_k23free_distinct_support_pure_bound {ι : Type*} [Fintype ι] [DecidableEq ι]
    (color : ι → Bool) (A : Matrix ι ι 𝕜)
    (hbip : IsBipartite color A) (hk23 : IsK23Free color A)
    {m' : ℕ} {v : Fin m' → (ι → 𝕜)}
    (hv_k : ∀ j, (vecSupport (v j)).card ≤ 3)
    (hv_inj : Function.Injective fun j => vecSupport (v j))
    (hsum : A = ∑ j : Fin m', rankOne (v j)) :
    2 * (bipEdges color A).card + oddVertCount A + 2 * pureColCount color v ≤ 4 * m' := by
  classical
  -- A is Hermitian since A = ∑ rankOne (v j)
  have hH : Aᴴ = A := by
    rw [hsum]
    ext i j
    simp [Matrix.conjTranspose_apply, Matrix.sum_apply, rankOne, mul_comm]
  -- Support decomposition into false/true color parts for each column j
  let suppF : Fin m' → Finset ι := fun j => (vecSupport (v j)).filter fun x => color x = false
  let suppT : Fin m' → Finset ι := fun j => (vecSupport (v j)).filter fun x => color x = true
  have hpart_card : ∀ j : Fin m', (suppF j).card + (suppT j).card = (vecSupport (v j)).card := by
    intro j
    have hdisj : Disjoint (suppF j) (suppT j) := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      have h1 := (Finset.mem_filter.mp hx1).2
      have h2 := (Finset.mem_filter.mp hx2).2
      rw [h1] at h2; exact Bool.false_ne_true h2
    have hunion : suppF j ∪ suppT j = vecSupport (v j) := by
      ext x
      simp only [suppF, suppT, Finset.mem_union, Finset.mem_filter]
      cases color x <;> simp
    rw [← Finset.card_union_of_disjoint hdisj, hunion]
  -- Cross-part incidences for each column j
  let colCross : Fin m' → Finset (ι × ι) := fun j => (suppF j) ×ˢ (suppT j)
  have hcolCross_card : ∀ j, (colCross j).card = (suppF j).card * (suppT j).card := fun j =>
    Finset.card_product _ _
  have hcolCross_le_two : ∀ j, (colCross j).card ≤ 2 := by
    intro j
    have h1 := hpart_card j
    have h2 := hv_k j
    rw [hcolCross_card j]
    have hsum3 : (suppF j).card + (suppT j).card ≤ 3 := by omega
    by_cases h0 : (suppF j).card = 0
    · simp [h0]
    · by_cases h1' : (suppF j).card = 1
      · rw [h1', one_mul]; omega
      · by_cases h2' : (suppF j).card = 2
        · rw [h2']; omega
        · have ht0 : (suppT j).card = 0 := by omega
          simp [ht0]
  -- Partition Fin m' into P (0 cross pairs), S (1 cross pair), T (2 cross pairs)
  let P_cols : Finset (Fin m') := Finset.univ.filter fun j => (colCross j).card = 0
  let S_cols : Finset (Fin m') := Finset.univ.filter fun j => (colCross j).card = 1
  let T_cols : Finset (Fin m') := Finset.univ.filter fun j => (colCross j).card = 2
  have hPST_card : P_cols.card + S_cols.card + T_cols.card = m' := by
    have h1 : Disjoint P_cols S_cols := by
      rw [Finset.disjoint_left]; intro j h1 h2
      simp only [P_cols, S_cols, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
      omega
    have h2 : Disjoint (P_cols ∪ S_cols) T_cols := by
      rw [Finset.disjoint_left]; intro j h1 h2
      simp only [Finset.mem_union, P_cols, S_cols, T_cols, Finset.mem_filter, Finset.mem_univ,
        true_and] at h1 h2
      omega
    have hu : (P_cols ∪ S_cols) ∪ T_cols = Finset.univ := by
      ext j
      simp only [Finset.mem_union, P_cols, S_cols, T_cols, Finset.mem_filter, Finset.mem_univ,
        true_and, iff_true]
      have := hcolCross_le_two j
      omega
    calc
      P_cols.card + S_cols.card + T_cols.card
          = (P_cols ∪ S_cols).card + T_cols.card := by rw [Finset.card_union_of_disjoint h1]
      _ = ((P_cols ∪ S_cols) ∪ T_cols).card := by rw [Finset.card_union_of_disjoint h2]
      _ = (Finset.univ : Finset (Fin m')).card := by rw [hu]
      _ = m' := by simp
  -- Global incidence set: pairs (j, p) where p ∈ colCross j
  let inc : Finset (Fin m' × (ι × ι)) :=
    Finset.univ.biUnion fun j => (colCross j).map ⟨fun p => (j, p), fun _ _ h => (Prod.mk.inj h).2⟩
  have hmem_inc : ∀ (j : Fin m') (p : ι × ι), (j, p) ∈ inc ↔ p ∈ colCross j := by
    intro j p
    simp only [inc, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_map]
    constructor
    · rintro ⟨j', p', hp', h⟩
      rcases Prod.mk.inj h with ⟨rfl, rfl⟩
      exact hp'
    · intro hp; exact ⟨j, p, hp, rfl⟩
  have hinc_card : inc.card = S_cols.card + 2 * T_cols.card := by
    have hdisj : Set.PairwiseDisjoint (↑(Finset.univ : Finset (Fin m')) : Set (Fin m'))
        (fun j => (colCross j).map ⟨fun p => (j, p), fun _ _ h => (Prod.mk.inj h).2⟩) := by
      intro j₁ _ j₂ _ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      simp only [Finset.mem_map] at hx1 hx2
      rcases hx1 with ⟨p₁, _, rfl⟩
      rcases hx2 with ⟨p₂, _, h⟩
      exact hne (Prod.mk.inj h).1.symm
    rw [Finset.card_biUnion hdisj]
    have hsimp : ∀ j : Fin m',
        ((colCross j).map ⟨fun p => (j, p), fun _ _ h => (Prod.mk.inj h).2⟩).card = (colCross j).card :=
      fun j => Finset.card_map _
    simp_rw [hsimp]
    have hsplit : ∑ j : Fin m', (colCross j).card =
        (∑ j ∈ P_cols, (colCross j).card) + (∑ j ∈ S_cols, (colCross j).card) +
        (∑ j ∈ T_cols, (colCross j).card) := by
      have h1 : Disjoint P_cols S_cols := by
        rw [Finset.disjoint_left]; intro j h1 h2
        simp only [P_cols, S_cols, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
        omega
      have h2 : Disjoint (P_cols ∪ S_cols) T_cols := by
        rw [Finset.disjoint_left]; intro j h1 h2
        simp only [Finset.mem_union, P_cols, S_cols, T_cols, Finset.mem_filter, Finset.mem_univ,
          true_and] at h1 h2
        omega
      have hu : (P_cols ∪ S_cols) ∪ T_cols = Finset.univ := by
        ext j
        simp only [Finset.mem_union, P_cols, S_cols, T_cols, Finset.mem_filter, Finset.mem_univ,
          true_and, iff_true]
        have := hcolCross_le_two j; omega
      rw [← hu, Finset.sum_union h2, Finset.sum_union h1]
    rw [hsplit]
    have hP : ∑ j ∈ P_cols, (colCross j).card = 0 :=
      Finset.sum_eq_zero fun j hj => (Finset.mem_filter.mp hj).2
    have hS : ∑ j ∈ S_cols, (colCross j).card = S_cols.card := by
      trans ∑ _j ∈ S_cols, 1
      · exact Finset.sum_congr rfl fun j hj => (Finset.mem_filter.mp hj).2
      · simp
    have hT : ∑ j ∈ T_cols, (colCross j).card = 2 * T_cols.card := by
      trans ∑ _j ∈ T_cols, 2
      · exact Finset.sum_congr rfl fun j hj => (Finset.mem_filter.mp hj).2
      · simp [mul_comm]
    rw [hP, hS, hT, zero_add]
  -- Every edge p ∈ bipEdges color A is covered by at least one column j_edge p
  have hex_edge : ∀ p ∈ bipEdges color A, ∃ j : Fin m', p ∈ colCross j := by
    intro p hp
    rw [mem_bipEdges] at hp
    rcases hp with ⟨hc1, hc2, hne⟩
    rw [hsum, Matrix.sum_apply] at hne
    have hex : ∃ j ∈ (Finset.univ : Finset (Fin m')), rankOne (v j) p.1 p.2 ≠ 0 := by
      by_contra hall
      push Not at hall
      exact hne (Finset.sum_eq_zero hall)
    rcases hex with ⟨j, _, hj⟩
    simp only [rankOne_apply] at hj
    have hv1 : v j p.1 ≠ 0 := left_ne_zero_of_mul hj
    have hv2 : v j p.2 ≠ 0 := fun h0 => right_ne_zero_of_mul hj (by simp [h0])
    exact ⟨j, Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨mem_vecSupport.mpr hv1, hc1⟩,
      Finset.mem_filter.mpr ⟨mem_vecSupport.mpr hv2, hc2⟩⟩⟩
  choose j_edge hj_edge using fun (p : { p // p ∈ bipEdges color A }) => hex_edge p.1 p.2
  let inc_base : Finset (Fin m' × (ι × ι)) :=
    (bipEdges color A).attach.image fun p => (j_edge p, p.1)
  have hbase_sub : inc_base ⊆ inc := by
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨p, _, rfl⟩
    exact (hmem_inc _ _).mpr (hj_edge p)
  have hbase_card : inc_base.card = (bipEdges color A).card := by
    rw [Finset.card_image_of_injective]
    · exact Finset.card_attach
    · intro p₁ p₂ h; exact Subtype.ext (Prod.mk.inj h).2
  let inc_rem : Finset (Fin m' × (ι × ι)) := inc \ inc_base
  have hinc_split : inc_base.card + inc_rem.card = inc.card := by
    rw [← Finset.card_union_of_disjoint Finset.disjoint_sdiff, Finset.union_sdiff_of_subset hbase_sub]
  -- Counting identity (★): 2 * m' = edges.card + 2 * P + S + inc_rem.card
  have hcount_star : 2 * m' = (bipEdges color A).card + 2 * P_cols.card + S_cols.card + inc_rem.card := by
    omega
  -- Now prove the ZMod 2 degree identity and bound oddVertCount A ≤ 2*S + 2*P + 2*inc_rem!
  -- Step 1: ∑_{x ∈ inc} pairVec x.2.1 x.2.2 = degVec + ∑_{x ∈ inc_rem} pairVec x.2.1 x.2.2
  let degVec : ι → ZMod 2 := fun x => (matDeg A x : ZMod 2)
  have hdeg_eq_base : degVec = ∑ x ∈ inc_base, pairVec x.2.1 x.2.2 := by
    ext z
    simp only [degVec, Finset.sum_apply]
    rw [deg_mod2_eq_sum_bipEdges color A hH hbip z]
    rw [Finset.sum_image (by intro p₁ _ p₂ _ h; exact Subtype.ext (Prod.mk.inj h).2)]
    rw [Finset.sum_attach (bipEdges color A) (fun p => pairVec p.1 p.2 z)]
  have hsum_inc_1 : ∑ x ∈ inc, pairVec x.2.1 x.2.2 =
      degVec + ∑ x ∈ inc_rem, pairVec x.2.1 x.2.2 := by
    rw [← Finset.union_sdiff_of_subset hbase_sub, Finset.sum_union Finset.disjoint_sdiff, hdeg_eq_base]
  -- Step 2: Same-part pair for T_cols and columnwise decomposition of ∑_{x ∈ inc}
  let samePair : Fin m' → Finset ι := fun j =>
    if (suppF j).card = 2 then suppF j else suppT j
  let oppSingleton : Fin m' → Finset ι := fun j =>
    if (suppF j).card = 2 then suppT j else suppF j
  have hT_sizes : ∀ j ∈ T_cols, (samePair j).card = 2 ∧ (oppSingleton j).card = 1 := by
    intro j hj
    have h2 : (suppF j).card * (suppT j).card = 2 := by
      have := (Finset.mem_filter.mp hj).2
      rwa [hcolCross_card j] at this
    have hsum3 : (suppF j).card + (suppT j).card ≤ 3 := by
      rw [hpart_card j]; exact hv_k j
    by_cases hf2 : (suppF j).card = 2
    · have ht1 : (suppT j).card = 1 := by rw [hf2] at h2; omega
      simp [samePair, oppSingleton, hf2, ht1]
    · have hf1 : (suppF j).card = 1 := by
        by_cases hf0 : (suppF j).card = 0
        · simp [hf0] at h2
        · by_cases hf3 : (suppF j).card = 3
          · have ht0 : (suppT j).card = 0 := by omega
            simp [ht0] at h2
          · omega
      have ht2 : (suppT j).card = 2 := by rw [hf1, one_mul] at h2; exact h2
      simp [samePair, oppSingleton, hf1, ht2]
  have hT_col_sum : ∀ j ∈ T_cols,
      (∑ p ∈ colCross j, pairVec p.1 p.2) = finsetVec (samePair j) := by
    intro j hj
    have ⟨hs2, ho1⟩ := hT_sizes j hj
    by_cases hf2 : (suppF j).card = 2
    · have hT1 : (suppT j).card = 1 := by simpa [oppSingleton, hf2] using ho1
      have hsame_eq : samePair j = suppF j := by simp [samePair, hf2]
      rw [hsame_eq]
      rcases Finset.card_eq_two.mp hf2 with ⟨a, b, hab, hF⟩
      rcases Finset.card_eq_one.mp hT1 with ⟨c, hT⟩
      ext z
      simp only [colCross, hF, hT, Finset.sum_apply]
      rw [Finset.product_singleton, Finset.sum_map, Finset.sum_pair hab]
      simp only [pairVec, finsetVec]
      have hcc : (if z = c then (1 : ZMod 2) else 0) + (if z = c then (1 : ZMod 2) else 0) = 0 :=
        zmod2_add_self _
      have hpair : (if z = a then (1 : ZMod 2) else 0) + (if z = b then 1 else 0) =
          if z ∈ ({a, b} : Finset ι) then 1 else 0 := by
        have := congr_fun (pairVec_eq_finsetVec_of_ne hab) z
        simpa [pairVec, finsetVec] using this
      calc
        (if z = a then (1 : ZMod 2) else 0) + (if z = c then 1 else 0) +
            ((if z = b then 1 else 0) + (if z = c then 1 else 0))
            = ((if z = a then (1 : ZMod 2) else 0) + (if z = b then 1 else 0)) +
              ((if z = c then 1 else 0) + (if z = c then 1 else 0)) := by ring
        _ = if z ∈ ({a, b} : Finset ι) then 1 else 0 := by rw [hcc, add_zero, hpair]
    · have hT2 : (suppT j).card = 2 := by simpa [samePair, hf2] using hs2
      have hF1 : (suppF j).card = 1 := by simpa [oppSingleton, hf2] using ho1
      have hsame_eq : samePair j = suppT j := by simp [samePair, hf2]
      rw [hsame_eq]
      rcases Finset.card_eq_two.mp hT2 with ⟨a, b, hab, hT⟩
      rcases Finset.card_eq_one.mp hF1 with ⟨c, hF⟩
      ext z
      simp only [colCross, hF, hT, Finset.sum_apply]
      rw [Finset.singleton_product, Finset.sum_map, Finset.sum_pair hab]
      simp only [pairVec, finsetVec]
      have hcc : (if z = c then (1 : ZMod 2) else 0) + (if z = c then (1 : ZMod 2) else 0) = 0 :=
        zmod2_add_self _
      have hpair : (if z = a then (1 : ZMod 2) else 0) + (if z = b then 1 else 0) =
          if z ∈ ({a, b} : Finset ι) then 1 else 0 := by
        have := congr_fun (pairVec_eq_finsetVec_of_ne hab) z
        simpa [pairVec, finsetVec] using this
      calc
        (if z = c then (1 : ZMod 2) else 0) + (if z = a then 1 else 0) +
            ((if z = c then 1 else 0) + (if z = b then 1 else 0))
            = ((if z = a then (1 : ZMod 2) else 0) + (if z = b then 1 else 0)) +
              ((if z = c then 1 else 0) + (if z = c then 1 else 0)) := by ring
        _ = if z ∈ ({a, b} : Finset ι) then 1 else 0 := by rw [hcc, add_zero, hpair]
  -- Evaluate ∑_{x ∈ inc} by grouping over columns j
  have hsum_inc_2 : ∑ x ∈ inc, pairVec x.2.1 x.2.2 =
      (∑ j ∈ S_cols, ∑ p ∈ colCross j, pairVec p.1 p.2) +
      (∑ j ∈ T_cols, finsetVec (samePair j)) := by
    have hdisj : Set.PairwiseDisjoint (↑(Finset.univ : Finset (Fin m')) : Set (Fin m'))
        (fun j => (colCross j).map ⟨fun p => (j, p), fun _ _ h => (Prod.mk.inj h).2⟩) := by
      intro j₁ _ j₂ _ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      simp only [Finset.mem_map] at hx1 hx2
      rcases hx1 with ⟨p₁, _, rfl⟩
      rcases hx2 with ⟨p₂, _, h⟩
      exact hne (Prod.mk.inj h).1.symm
    rw [Finset.sum_biUnion hdisj]
    have hmap : ∀ j : Fin m',
        ∑ x ∈ (colCross j).map ⟨fun p => (j, p), fun _ _ h => (Prod.mk.inj h).2⟩, pairVec x.2.1 x.2.2 =
        ∑ p ∈ colCross j, pairVec p.1 p.2 := fun j => by
      rw [Finset.sum_map]; rfl
    simp_rw [hmap]
    have h1 : Disjoint P_cols S_cols := by
      rw [Finset.disjoint_left]; intro j h1 h2
      simp only [P_cols, S_cols, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
      omega
    have h2 : Disjoint (P_cols ∪ S_cols) T_cols := by
      rw [Finset.disjoint_left]; intro j h1 h2
      simp only [Finset.mem_union, P_cols, S_cols, T_cols, Finset.mem_filter, Finset.mem_univ,
        true_and] at h1 h2
      omega
    have hu : (P_cols ∪ S_cols) ∪ T_cols = Finset.univ := by
      ext j
      simp only [Finset.mem_union, P_cols, S_cols, T_cols, Finset.mem_filter, Finset.mem_univ,
        true_and, iff_true]
      have := hcolCross_le_two j; omega
    rw [← hu, Finset.sum_union h2, Finset.sum_union h1]
    have hP0 : ∑ j ∈ P_cols, ∑ p ∈ colCross j, pairVec p.1 p.2 = 0 :=
      Finset.sum_eq_zero fun j hj => by
        have hempty : colCross j = ∅ := Finset.card_eq_zero.mp (Finset.mem_filter.mp hj).2
        simp [hempty]
    rw [hP0, zero_add]
    congr 1
    exact Finset.sum_congr rfl hT_col_sum
  -- Step 3: Group T_cols by samePair j; even groups vanish in ZMod 2, leaving O1 and O3
  let E_same : Finset (Finset ι) := T_cols.image samePair
  let grp : Finset ι → Finset (Fin m') := fun e => T_cols.filter fun j => samePair j = e
  let O1 : Finset (Finset ι) := E_same.filter fun e => (grp e).card = 1
  let O3 : Finset (Finset ι) := E_same.filter fun e => Odd (grp e).card ∧ 3 ≤ (grp e).card
  have hT_group : (∑ j ∈ T_cols, finsetVec (samePair j)) =
      (∑ e ∈ O1, finsetVec e) + (∑ e ∈ O3, finsetVec e) := by
    have hfib := Finset.sum_fiberwise_of_maps_to
      (s := T_cols) (t := E_same) (g := samePair) (f := fun j => finsetVec (samePair j))
      (fun j hj => Finset.mem_image_of_mem samePair hj)
    rw [← hfib]
    have hconst : ∀ e ∈ E_same,
        ∑ j ∈ grp e, finsetVec (samePair j) = ((grp e).card : ZMod 2) • finsetVec e := by
      intro e _
      have hcongr : ∑ j ∈ grp e, finsetVec (samePair j) = ∑ _j ∈ grp e, finsetVec e :=
        Finset.sum_congr rfl fun j hj => by rw [(Finset.mem_filter.mp hj).2]
      rw [hcongr, Finset.sum_const]
      ext z
      simp [Pi.smul_apply, nsmul_eq_mul, smul_eq_mul]
    have hfib' : ∑ e ∈ E_same, ∑ j ∈ grp e, finsetVec (samePair j) =
        ∑ e ∈ E_same.filter (fun e => Odd (grp e).card), finsetVec e := by
      rw [Finset.sum_congr rfl hconst]
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun e _ => ?_
      by_cases hodd : Odd (grp e).card
      · have h1 : ((grp e).card : ZMod 2) = 1 := by
          have hne := (zmod2_natCast_ne_zero_iff (grp e).card).mpr hodd
          generalize ((grp e).card : ZMod 2) = z at hne ⊢
          fin_cases z
          · exact absurd rfl hne
          · rfl
        simp [hodd, h1]
      · have h0 : ((grp e).card : ZMod 2) = 0 := by
          by_contra hne
          exact hodd ((zmod2_natCast_ne_zero_iff (grp e).card).mp hne)
        simp [hodd, h0]
    rw [hfib']
    have hdisj : Disjoint O1 O3 := by
      rw [Finset.disjoint_left]; intro e h1 h2
      have hc1 := (Finset.mem_filter.mp h1).2
      have hc3 := (Finset.mem_filter.mp h2).2.2
      omega
    have hunion : O1 ∪ O3 = E_same.filter fun e => Odd (grp e).card := by
      ext e
      simp only [O1, O3, Finset.mem_union, Finset.mem_filter]
      constructor
      · rintro (⟨he, h1⟩ | ⟨he, hodd, _⟩)
        · exact ⟨he, by rw [h1]; exact ⟨0, rfl⟩⟩
        · exact ⟨he, hodd⟩
      · rintro ⟨he, hodd⟩
        rcases hodd with ⟨k, hk⟩
        by_cases hk0 : k = 0
        · left; exact ⟨he, by omega⟩
        · right; exact ⟨he, ⟨k, hk⟩, by omega⟩
    rw [← Finset.sum_union hdisj, hunion]
  -- Step 4: Every e ∈ O1 must be cancelled by some pure column P ∈ P_cols!
  have hO1_pure : ∀ e ∈ O1, ∃ j ∈ P_cols, e ⊆ vecSupport (v j) := by
    intro e he
    have he_mem : e ∈ E_same := (Finset.mem_filter.mp he).1
    have hcard1 : (grp e).card = 1 := (Finset.mem_filter.mp he).2
    rcases Finset.card_eq_one.mp hcard1 with ⟨j₀, hj₀_eq⟩
    have hj₀_mem : j₀ ∈ grp e := by rw [hj₀_eq]; exact Finset.mem_singleton_self j₀
    have hj₀_T : j₀ ∈ T_cols := (Finset.mem_filter.mp hj₀_mem).1
    have hj₀_same : samePair j₀ = e := (Finset.mem_filter.mp hj₀_mem).2
    have he_card2 : e.card = 2 := by rw [← hj₀_same]; exact (hT_sizes j₀ hj₀_T).1
    rcases Finset.card_eq_two.mp he_card2 with ⟨a, b, hab, rfl⟩
    -- a and b have the same color, so A a b = 0 by bipartiteness
    have hsame_col : color a = color b := by
      have ha : a ∈ samePair j₀ := by rw [hj₀_same]; simp
      have hb : b ∈ samePair j₀ := by rw [hj₀_same]; simp
      by_cases hf2 : (suppF j₀).card = 2
      · simp only [samePair, hf2, ↓reduceIte, suppF, Finset.mem_filter] at ha hb
        rw [ha.2, hb.2]
      · simp only [samePair, hf2, ↓reduceIte, suppT, Finset.mem_filter] at ha hb
        rw [ha.2, hb.2]
    have hAab0 : A a b = 0 := by
      by_contra hne
      exact hbip a b hab hne hsame_col
    -- Column j₀ has nonzero (a, b) rankOne entry
    have ha_supp : a ∈ vecSupport (v j₀) := by
      have ha : a ∈ samePair j₀ := by rw [hj₀_same]; simp
      by_cases hf2 : (suppF j₀).card = 2
      · simp only [samePair, hf2, ↓reduceIte, suppF, Finset.mem_filter] at ha; exact ha.1
      · simp only [samePair, hf2, ↓reduceIte, suppT, Finset.mem_filter] at ha; exact ha.1
    have hb_supp : b ∈ vecSupport (v j₀) := by
      have hb : b ∈ samePair j₀ := by rw [hj₀_same]; simp
      by_cases hf2 : (suppF j₀).card = 2
      · simp only [samePair, hf2, ↓reduceIte, suppF, Finset.mem_filter] at hb; exact hb.1
      · simp only [samePair, hf2, ↓reduceIte, suppT, Finset.mem_filter] at hb; exact hb.1
    have hne_j0 : rankOne (v j₀) a b ≠ 0 := by
      simp only [rankOne_apply]
      exact mul_ne_zero (mem_vecSupport.mp ha_supp)
        (fun h0 => mem_vecSupport.mp hb_supp (by simpa using congr_arg star h0))
    -- Therefore some OTHER column j₁ ≠ j₀ must also have rankOne (v j₁) a b ≠ 0
    have hex_other : ∃ j₁ : Fin m', j₁ ≠ j₀ ∧ rankOne (v j₁) a b ≠ 0 := by
      by_contra hall
      push Not at hall
      have hsum_ab : A a b = rankOne (v j₀) a b := by
        rw [hsum, Matrix.sum_apply]
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j₀)]
        have hzero : ∑ j ∈ Finset.univ.erase j₀, rankOne (v j) a b = 0 :=
          Finset.sum_eq_zero fun j hj => hall j (Finset.mem_erase.mp hj).1
        rw [hzero, add_zero]
      rw [hAab0] at hsum_ab
      exact hne_j0 hsum_ab.symm
    rcases hex_other with ⟨j₁, hj₁_ne, hj₁_nz⟩
    have ha1 : a ∈ vecSupport (v j₁) := mem_vecSupport.mpr (left_ne_zero_of_mul hj₁_nz)
    have hb1 : b ∈ vecSupport (v j₁) := mem_vecSupport.mpr
      (fun h0 => right_ne_zero_of_mul hj₁_nz (by simp [h0]))
    have hsub1 : ({a, b} : Finset ι) ⊆ vecSupport (v j₁) := by
      intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> assumption
    -- j₁ MUST lie in P_cols! (If j₁ ∈ S_cols, impossible since a,b same color and card=2;
    -- if j₁ ∈ T_cols, then samePair j₁ = {a,b}, contradicting grp {a,b} = {j₀}!)
    have hj₁_P : j₁ ∈ P_cols := by
      by_contra hnotP
      have hcard_pos : 0 < (colCross j₁).card := by
        simp only [P_cols, Finset.mem_filter, Finset.mem_univ, true_and] at hnotP
        omega
      rw [hcolCross_card j₁] at hcard_pos
      have hf_pos : 0 < (suppF j₁).card := Nat.pos_of_ne_zero (left_ne_zero_of_mul (Nat.ne_of_gt hcard_pos))
      have ht_pos : 0 < (suppT j₁).card := Nat.pos_of_ne_zero (right_ne_zero_of_mul (Nat.ne_of_gt hcard_pos))
      have hsame_ge2 : 2 ≤ (suppF j₁).card ∨ 2 ≤ (suppT j₁).card := by
        cases hca : color a
        · left
          have hsubF : ({a, b} : Finset ι) ⊆ suppF j₁ := by
            intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
            rcases hx with rfl | rfl
            · exact Finset.mem_filter.mpr ⟨ha1, hca⟩
            · exact Finset.mem_filter.mpr ⟨hb1, hsame_col.symm.trans hca⟩
          calc 2 = ({a, b} : Finset ι).card := (Finset.card_pair hab).symm
               _ ≤ (suppF j₁).card := Finset.card_le_card hsubF
        · right
          have hsubT : ({a, b} : Finset ι) ⊆ suppT j₁ := by
            intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
            rcases hx with rfl | rfl
            · exact Finset.mem_filter.mpr ⟨ha1, hca⟩
            · exact Finset.mem_filter.mpr ⟨hb1, hsame_col.symm.trans hca⟩
          calc 2 = ({a, b} : Finset ι).card := (Finset.card_pair hab).symm
               _ ≤ (suppT j₁).card := Finset.card_le_card hsubT
      have htot3 : (suppF j₁).card + (suppT j₁).card ≤ 3 := by
        rw [hpart_card j₁]; exact hv_k j₁
      have hj₁_T : j₁ ∈ T_cols := by
        simp only [T_cols, Finset.mem_filter, Finset.mem_univ, true_and, hcolCross_card]
        rcases hsame_ge2 with h2 | h2 <;> nlinarith
      have hj₁_same : samePair j₁ = {a, b} := by
        cases hca : color a
        · have hsubF : ({a, b} : Finset ι) ⊆ suppF j₁ := by
            intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
            rcases hx with rfl | rfl
            · exact Finset.mem_filter.mpr ⟨ha1, hca⟩
            · exact Finset.mem_filter.mpr ⟨hb1, hsame_col.symm.trans hca⟩
          have hf2 : (suppF j₁).card = 2 := by
            have := Finset.card_le_card hsubF; rw [Finset.card_pair hab] at this; omega
          simp only [samePair, hf2, ↓reduceIte]
          exact (Finset.eq_of_subset_of_card_le hsubF (by rw [hf2, Finset.card_pair hab])).symm
        · have hsubT : ({a, b} : Finset ι) ⊆ suppT j₁ := by
            intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
            rcases hx with rfl | rfl
            · exact Finset.mem_filter.mpr ⟨ha1, hca⟩
            · exact Finset.mem_filter.mpr ⟨hb1, hsame_col.symm.trans hca⟩
          have ht2 : (suppT j₁).card = 2 := by
            have := Finset.card_le_card hsubT; rw [Finset.card_pair hab] at this; omega
          have hfne2 : (suppF j₁).card ≠ 2 := by omega
          simp only [samePair, hfne2, ↓reduceIte]
          exact (Finset.eq_of_subset_of_card_le hsubT (by rw [ht2, Finset.card_pair hab])).symm
      have hj₁_grp : j₁ ∈ grp {a, b} := Finset.mem_filter.mpr ⟨hj₁_T, hj₁_same⟩
      rw [hj₀_eq, Finset.mem_singleton] at hj₁_grp
      exact hj₁_ne hj₁_grp
    exact ⟨j₁, hj₁_P, hsub1⟩
  choose p_col hp_col_mem hp_col_sub using fun (e : { e // e ∈ O1 }) => hO1_pure e.1 e.2
  have hO1_hamming : hamming (∑ e ∈ O1, finsetVec e) ≤ 2 * P_cols.card := by
    have hsum_eq : ∑ e ∈ O1, finsetVec e = ∑ P ∈ P_cols,
        ∑ e ∈ O1.attach.filter (fun x => p_col x = P), finsetVec e.1 := by
      rw [← Finset.sum_attach O1 (fun e => finsetVec e)]
      exact (Finset.sum_fiberwise_of_maps_to (s := O1.attach) (t := P_cols) (g := p_col)
        (f := fun x => finsetVec x.1) (fun x _ => hp_col_mem x)).symm
    rw [hsum_eq]
    calc
      hamming (∑ P ∈ P_cols, ∑ e ∈ O1.attach.filter (fun x => p_col x = P), finsetVec e.1)
          ≤ ∑ P ∈ P_cols, hamming (∑ e ∈ O1.attach.filter (fun x => p_col x = P), finsetVec e.1) :=
            hamming_sum_le _ _
      _ ≤ ∑ _P ∈ P_cols, 2 := by
            refine Finset.sum_le_sum fun P _ => ?_
            refine hamming_le_two_of_support_le_three_sum_zero _ (vecSupport (v P)) (hv_k P) ?_ ?_
            · intro z hz
              simp only [Finset.sum_apply] at hz
              have hex : ∃ x ∈ O1.attach.filter (fun x => p_col x = P), finsetVec x.1 z ≠ 0 := by
                by_contra hall; push Not at hall; exact hz (Finset.sum_eq_zero hall)
              rcases hex with ⟨x, hx, hxz⟩
              have hzx : z ∈ x.1 := by
                simp only [finsetVec] at hxz; split_ifs at hxz with h; exact h; exact absurd rfl hxz
              have hpx : p_col x = P := (Finset.mem_filter.mp hx).2
              rw [← hpx]
              exact hp_col_sub x hzx
            · simp only [Finset.sum_apply]
              rw [Finset.sum_comm]
              refine Finset.sum_eq_zero fun x _ => ?_
              have hx_mem : x.1 ∈ E_same := (Finset.mem_filter.mp x.2).1
              rcases Finset.mem_image.mp hx_mem with ⟨j, hjT, hje⟩
              have he2 : x.1.card = 2 := by rw [← hje]; exact (hT_sizes j hjT).1
              exact sum_finsetVec_eq_zero_of_card_two x.1 he2
      _ = 2 * P_cols.card := by simp [mul_comm]
  -- Step 5: Every e ∈ O3 pairs injectively with a non-edge incidence (j_e, p_e) ∈ inc_rem!
  have hO3_pair : ∀ e ∈ O3, ∃ x ∈ inc_rem,
      samePair x.1 = e ∧ (x.2.1 ∈ e ∨ x.2.2 ∈ e) := by
    intro e he
    have he_mem : e ∈ E_same := (Finset.mem_filter.mp he).1
    have hge3 : 3 ≤ (grp e).card := (Finset.mem_filter.mp he).2.2
    rcases Finset.mem_image.mp he_mem with ⟨j₀, hj₀T, hj₀e⟩
    have he2 : e.card = 2 := by rw [← hj₀e]; exact (hT_sizes j₀ hj₀T).1
    rcases Finset.card_eq_two.mp he2 with ⟨a, b, hab, rfl⟩
    -- All vertices of e have the same color `col_e`
    have hcol_e : color a = color b := by
      have ha : a ∈ samePair j₀ := by rw [hj₀e]; simp
      have hb : b ∈ samePair j₀ := by rw [hj₀e]; simp
      by_cases hf2 : (suppF j₀).card = 2
      · simp only [samePair, hf2, ↓reduceIte, suppF, Finset.mem_filter] at ha hb
        rw [ha.2, hb.2]
      · simp only [samePair, hf2, ↓reduceIte, suppT, Finset.mem_filter] at ha hb
        rw [ha.2, hb.2]
    -- Every j ∈ grp {a, b} has a unique opposite vertex c(j) with color c(j) ≠ color a
    -- and vecSupport (v j) = insert (c j) {a, b}
    have hex_opp : ∀ j ∈ grp {a, b}, ∃ c : ι,
        color c ≠ color a ∧ vecSupport (v j) = insert c {a, b} ∧
        (∀ x ∈ ({a, b} : Finset ι), (if color a = false then (x, c) else (c, x)) ∈ colCross j) := by
      intro j hj
      have hjT : j ∈ T_cols := (Finset.mem_filter.mp hj).1
      have hjsame : samePair j = {a, b} := (Finset.mem_filter.mp hj).2
      have ho1 : (oppSingleton j).card = 1 := (hT_sizes j hjT).2
      rcases Finset.card_eq_one.mp ho1 with ⟨c, hc_eq⟩
      have hc_mem : c ∈ oppSingleton j := by rw [hc_eq]; exact Finset.mem_singleton_self c
      have hdisj_FT : Disjoint (suppF j) (suppT j) := by
        rw [Finset.disjoint_left]; intro x h1 h2
        have c1 := (Finset.mem_filter.mp h1).2; have c2 := (Finset.mem_filter.mp h2).2
        rw [c1] at c2; exact Bool.false_ne_true c2
      have hunion_FT : suppF j ∪ suppT j = vecSupport (v j) := by
        ext x; simp only [suppF, suppT, Finset.mem_union, Finset.mem_filter]; cases color x <;> simp
      by_cases hf2 : (suppF j).card = 2
      · have hF : suppF j = {a, b} := by simpa [samePair, hf2] using hjsame
        have hT : suppT j = {c} := by simpa [oppSingleton, hf2] using hc_eq
        have haF : a ∈ suppF j := by rw [hF]; simp
        have hca : color a = false := (Finset.mem_filter.mp haF).2
        have hcT : c ∈ suppT j := by rw [hT]; simp
        have hcc : color c = true := (Finset.mem_filter.mp hcT).2
        refine ⟨c, by rw [hca, hcc]; decide, ?_, ?_⟩
        · rw [← hunion_FT, hF, hT, Finset.union_comm, Finset.singleton_union]
        · intro x hx
          simp only [hca, ↓reduceIte, colCross, hF, hT]
          exact Finset.mem_product.mpr ⟨hx, Finset.mem_singleton_self c⟩
      · have hT : suppT j = {a, b} := by simpa [samePair, hf2] using hjsame
        have hF : suppF j = {c} := by simpa [oppSingleton, hf2] using hc_eq
        have haT : a ∈ suppT j := by rw [hT]; simp
        have hca : color a = true := (Finset.mem_filter.mp haT).2
        have hcF : c ∈ suppF j := by rw [hF]; simp
        have hcc : color c = false := (Finset.mem_filter.mp hcF).2
        refine ⟨c, by rw [hca, hcc]; decide, ?_, ?_⟩
        · rw [← hunion_FT, hF, hT, Finset.singleton_union]
        · intro x hx
          simp only [hca, Bool.true_eq_false, ↓reduceIte, colCross, hF, hT]
          exact Finset.mem_product.mpr ⟨Finset.mem_singleton_self c, hx⟩
    choose opp hopp_col hopp_supp hopp_cross using fun (j : { j // j ∈ grp {a, b} }) => hex_opp j.1 j.2
    -- Map j ↦ opp j is injective on grp {a, b} because supports are distinct!
    have hopp_inj : Function.Injective opp := by
      intro j₁ j₂ heq
      apply Subtype.ext
      apply hv_inj
      dsimp only
      rw [hopp_supp j₁, hopp_supp j₂, heq]
    -- By IsK23Free, some j ∈ grp {a, b} has opp j NOT a common neighbor of a and b!
    have hex_nonedge : ∃ j : { j // j ∈ grp {a, b} }, A a (opp j) = 0 ∨ A b (opp j) = 0 := by
      by_contra hall
      push Not at hall
      let img := (grp {a, b}).attach.image opp
      have himg_card : 3 ≤ img.card := by
        rw [Finset.card_image_of_injective _ hopp_inj, Finset.card_attach]; exact hge3
      have himg_sub : img ⊆ commonNeighbors color A a b := by
        intro c hc
        rcases Finset.mem_image.mp hc with ⟨j, _, rfl⟩
        rw [mem_commonNeighbors]
        exact ⟨hopp_col j, (hall j).1, (hall j).2⟩
      have hle2 : img.card ≤ 2 := (Finset.card_le_card himg_sub).trans (hk23 a b hab hcol_e)
      omega
    rcases hex_nonedge with ⟨j, hzero⟩
    have hsym_zero : ∀ x y : ι, A x y = 0 → A y x = 0 := by
      intro x y h0
      have heq : A y x = star (A x y) := by
        have := congr_fun (congr_fun hH y) x
        simpa [Matrix.conjTranspose_apply] using this.symm
      rw [heq, h0, star_zero]
    rcases hzero with ha0 | hb0
    · let p := if color a = false then (a, opp j) else (opp j, a)
      have hp_cross : p ∈ colCross j.1 := hopp_cross j a (by simp)
      have hp_not_edge : p ∉ bipEdges color A := by
        intro hmem
        have hnz := (mem_bipEdges.mp hmem).2.2
        by_cases hca : color a = false
        · simp only [p, hca, ↓reduceIte] at hnz; exact hnz ha0
        · simp only [p, hca] at hnz; exact hnz (hsym_zero _ _ ha0)
      have hrem : (j.1, p) ∈ inc_rem := by
        rw [Finset.mem_sdiff]
        refine ⟨(hmem_inc _ _).mpr hp_cross, ?_⟩
        intro hbase
        rcases Finset.mem_image.mp hbase with ⟨q, _, hq⟩
        have hpq : q.1 = p := (Prod.mk.inj hq).2
        exact hp_not_edge (hpq ▸ q.2)
      refine ⟨(j.1, p), hrem, (Finset.mem_filter.mp j.2).2, ?_⟩
      by_cases hca : color a = false
      · left; simp [p, hca]
      · right; simp [p, hca]
    · let p := if color a = false then (b, opp j) else (opp j, b)
      have hp_cross : p ∈ colCross j.1 := hopp_cross j b (by simp)
      have hp_not_edge : p ∉ bipEdges color A := by
        intro hmem
        have hnz := (mem_bipEdges.mp hmem).2.2
        by_cases hca : color a = false
        · simp only [p, hca, ↓reduceIte] at hnz; exact hnz hb0
        · simp only [p, hca] at hnz; exact hnz (hsym_zero _ _ hb0)
      have hrem : (j.1, p) ∈ inc_rem := by
        rw [Finset.mem_sdiff]
        refine ⟨(hmem_inc _ _).mpr hp_cross, ?_⟩
        intro hbase
        rcases Finset.mem_image.mp hbase with ⟨q, _, hq⟩
        have hpq : q.1 = p := (Prod.mk.inj hq).2
        exact hp_not_edge (hpq ▸ q.2)
      refine ⟨(j.1, p), hrem, (Finset.mem_filter.mp j.2).2, ?_⟩
      by_cases hca : color a = false
      · left; simp [p, hca]
      · right; simp [p, hca]
  choose paired_inc hpaired_rem hpaired_same hpaired_end using
    fun (e : { e // e ∈ O3 }) => hO3_pair e.1 e.2
  have hpaired_inj : Function.Injective paired_inc := by
    intro e₁ e₂ heq
    apply Subtype.ext
    rw [← hpaired_same e₁, ← hpaired_same e₂, heq]
  let rem_paired : Finset (Fin m' × (ι × ι)) := O3.attach.image paired_inc
  have hrem_paired_sub : rem_paired ⊆ inc_rem := by
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨e, _, rfl⟩
    exact hpaired_rem e
  let rem_unpaired : Finset (Fin m' × (ι × ι)) := inc_rem \ rem_paired
  -- Step 6: Combine all terms in ZMod 2!
  -- degVec = (∑ S_cols) + (∑ O1) + (∑_{e ∈ O3} (finsetVec e + pairVec (paired_inc e).2)) + (∑ rem_unpaired)
  have hdeg_decomp : degVec =
      (∑ j ∈ S_cols, ∑ p ∈ colCross j, pairVec p.1 p.2) +
      (∑ e ∈ O1, finsetVec e) +
      (∑ e ∈ O3.attach, (finsetVec e.1 + pairVec (paired_inc e).2.1 (paired_inc e).2.2)) +
      (∑ x ∈ rem_unpaired, pairVec x.2.1 x.2.2) := by
    have h_eq : degVec + ∑ x ∈ inc_rem, pairVec x.2.1 x.2.2 =
        (∑ j ∈ S_cols, ∑ p ∈ colCross j, pairVec p.1 p.2) +
        ((∑ e ∈ O1, finsetVec e) + (∑ e ∈ O3, finsetVec e)) := by
      rw [← hsum_inc_1, hsum_inc_2, hT_group]
    have hrem_split : ∑ x ∈ inc_rem, pairVec x.2.1 x.2.2 =
        (∑ e ∈ O3.attach, pairVec (paired_inc e).2.1 (paired_inc e).2.2) +
        (∑ x ∈ rem_unpaired, pairVec x.2.1 x.2.2) := by
      rw [← Finset.union_sdiff_of_subset hrem_paired_sub, Finset.sum_union Finset.disjoint_sdiff]
      congr 1
      exact Finset.sum_image (fun e₁ _ e₂ _ h => hpaired_inj h)
    ext z
    have hz := congr_fun h_eq z
    have hr := congr_fun hrem_split z
    simp only [Pi.add_apply, Finset.sum_apply] at hz hr ⊢
    have hO3_att : ∑ e ∈ O3, finsetVec e z = ∑ e ∈ O3.attach, finsetVec e.1 z :=
      (Finset.sum_attach O3 (fun e => finsetVec e z)).symm
    have hzero_rem : (∑ x ∈ inc_rem, pairVec x.2.1 x.2.2 z) +
        (∑ x ∈ inc_rem, pairVec x.2.1 x.2.2 z) = 0 := zmod2_add_self _
    rw [Finset.sum_add_distrib]
    rw [hO3_att] at hz
    -- Add `∑ inc_rem` to both sides of hz
    calc
      degVec z = degVec z + ((∑ x ∈ inc_rem, pairVec x.2.1 x.2.2 z) +
          (∑ x ∈ inc_rem, pairVec x.2.1 x.2.2 z)) := by rw [hzero_rem, add_zero]
      _ = (degVec z + ∑ x ∈ inc_rem, pairVec x.2.1 x.2.2 z) +
          ∑ x ∈ inc_rem, pairVec x.2.1 x.2.2 z := by ring
      _ = ((∑ j ∈ S_cols, ∑ p ∈ colCross j, pairVec p.1 p.2 z) +
            ((∑ e ∈ O1, finsetVec e z) + ∑ e ∈ O3.attach, finsetVec e.1 z)) +
          ((∑ e ∈ O3.attach, pairVec (paired_inc e).2.1 (paired_inc e).2.2 z) +
            ∑ x ∈ rem_unpaired, pairVec x.2.1 x.2.2 z) := by rw [hz, hr]
      _ = (∑ j ∈ S_cols, ∑ p ∈ colCross j, pairVec p.1 p.2 z) +
          (∑ e ∈ O1, finsetVec e z) +
          ((∑ e ∈ O3.attach, finsetVec e.1 z) +
            ∑ e ∈ O3.attach, pairVec (paired_inc e).2.1 (paired_inc e).2.2 z) +
          ∑ x ∈ rem_unpaired, pairVec x.2.1 x.2.2 z := by ring
  -- Step 7: Take Hamming weight of both sides!
  have hodd_eq_ham : oddVertCount A = hamming degVec := by
    simp only [oddVertCount, hamming, degVec]
    congr 1; ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact (zmod2_natCast_ne_zero_iff (matDeg A x)).symm
  have hS_ham : hamming (∑ j ∈ S_cols, ∑ p ∈ colCross j, pairVec p.1 p.2) ≤ 2 * S_cols.card := by
    calc
      hamming (∑ j ∈ S_cols, ∑ p ∈ colCross j, pairVec p.1 p.2)
          ≤ ∑ j ∈ S_cols, hamming (∑ p ∈ colCross j, pairVec p.1 p.2) := hamming_sum_le _ _
      _ ≤ ∑ _j ∈ S_cols, 2 := by
            refine Finset.sum_le_sum fun j hj => ?_
            have hc1 : (colCross j).card = 1 := (Finset.mem_filter.mp hj).2
            rcases Finset.card_eq_one.mp hc1 with ⟨p, hp⟩
            rw [hp, Finset.sum_singleton]
            exact hamming_pairVec_le_two p.1 p.2
      _ = 2 * S_cols.card := by simp [mul_comm]
  have hO3_ham : hamming (∑ e ∈ O3.attach,
      (finsetVec e.1 + pairVec (paired_inc e).2.1 (paired_inc e).2.2)) ≤ 2 * O3.card := by
    calc
      hamming (∑ e ∈ O3.attach, (finsetVec e.1 + pairVec (paired_inc e).2.1 (paired_inc e).2.2))
          ≤ ∑ e ∈ O3.attach, hamming (finsetVec e.1 + pairVec (paired_inc e).2.1 (paired_inc e).2.2) :=
            hamming_sum_le _ _
      _ ≤ ∑ _e ∈ O3.attach, 2 := by
            refine Finset.sum_le_sum fun e _ => ?_
            have he_mem : e.1 ∈ E_same := (Finset.mem_filter.mp e.2).1
            rcases Finset.mem_image.mp he_mem with ⟨j, hjT, hje⟩
            have he2 : e.1.card = 2 := by rw [← hje]; exact (hT_sizes j hjT).1
            rcases hpaired_end e with h1 | h2
            · exact hamming_finsetVec_add_pairVec_le_two e.1 he2 _ _ h1
            · have hcomm : pairVec (paired_inc e).2.1 (paired_inc e).2.2 =
                  pairVec (paired_inc e).2.2 (paired_inc e).2.1 := by
                ext z; simp only [pairVec]; ring
              rw [hcomm]
              exact hamming_finsetVec_add_pairVec_le_two e.1 he2 _ _ h2
      _ = 2 * O3.card := by simp [Finset.card_attach, mul_comm]
  have hunp_ham : hamming (∑ x ∈ rem_unpaired, pairVec x.2.1 x.2.2) ≤ 2 * rem_unpaired.card := by
    calc
      hamming (∑ x ∈ rem_unpaired, pairVec x.2.1 x.2.2)
          ≤ ∑ x ∈ rem_unpaired, hamming (pairVec x.2.1 x.2.2) := hamming_sum_le _ _
      _ ≤ ∑ _x ∈ rem_unpaired, 2 := Finset.sum_le_sum fun x _ => hamming_pairVec_le_two _ _
      _ = 2 * rem_unpaired.card := by simp [mul_comm]
  have hrem_cards : O3.card + rem_unpaired.card = inc_rem.card := by
    have hp_card : rem_paired.card = O3.card := by
      rw [Finset.card_image_of_injective _ hpaired_inj, Finset.card_attach]
    rw [← hp_card, ← Finset.card_union_of_disjoint Finset.disjoint_sdiff,
      Finset.union_sdiff_of_subset hrem_paired_sub]
  have hham_total : oddVertCount A ≤ 2 * S_cols.card + 2 * P_cols.card + 2 * inc_rem.card := by
    rw [hodd_eq_ham, hdeg_decomp]
    let vS := ∑ j ∈ S_cols, ∑ p ∈ colCross j, pairVec p.1 p.2
    let vO1 := ∑ e ∈ O1, finsetVec e
    let vO3 := ∑ e ∈ O3.attach, (finsetVec e.1 + pairVec (paired_inc e).2.1 (paired_inc e).2.2)
    let vU := ∑ x ∈ rem_unpaired, pairVec x.2.1 x.2.2
    have h1 : hamming (((vS + vO1) + vO3) + vU) ≤ hamming vS + hamming vO1 + hamming vO3 + hamming vU :=
      (hamming_add_le _ _).trans <| Nat.add_le_add_right
        ((hamming_add_le _ _).trans (Nat.add_le_add_right (hamming_add_le _ _) _)) _
    have h2 : hamming vS + hamming vO1 + hamming vO3 + hamming vU ≤
        2 * S_cols.card + 2 * P_cols.card + 2 * O3.card + 2 * rem_unpaired.card := by
      have hS' : hamming vS ≤ 2 * S_cols.card := hS_ham
      have hO1' : hamming vO1 ≤ 2 * P_cols.card := hO1_hamming
      have hO3' : hamming vO3 ≤ 2 * O3.card := hO3_ham
      have hU' : hamming vU ≤ 2 * rem_unpaired.card := hunp_ham
      omega
    have h3 : hamming (((vS + vO1) + vO3) + vU) ≤ 2 * S_cols.card + 2 * P_cols.card + 2 * inc_rem.card := by
      omega
    exact h3
  have hP_eq : P_cols.card = pureColCount color v := by
    simp only [P_cols, pureColCount]
    congr 1; ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, hcolCross_card, suppF, suppT]
  rw [← hP_eq]
  omega

/-- Equality characterization in Theorem 1.1: any distinct-support factorization attaining
    `4 * m' = 2 * |E(G(A))| + o(G(A))` has zero pure columns (`pureColCount color v = 0`). -/
theorem bipartite_k23free_pure_zero_of_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    (color : ι → Bool) (A : Matrix ι ι 𝕜)
    (hbip : IsBipartite color A) (hk23 : IsK23Free color A)
    {m' : ℕ} {v : Fin m' → (ι → 𝕜)}
    (hv_k : ∀ j, (vecSupport (v j)).card ≤ 3)
    (hv_inj : Function.Injective fun j => vecSupport (v j))
    (hsum : A = ∑ j : Fin m', rankOne (v j))
    (heq : 4 * m' = 2 * (bipEdges color A).card + oddVertCount A) :
    pureColCount color v = 0 := by
  have h := bipartite_k23free_distinct_support_pure_bound color A hbip hk23 hv_k hv_inj hsum
  omega

/-- **Theorem 1.1 (Universal Parity Lower Bound for `K_{2,3}`-Free Bipartite Graphs).**
    For any `K_{2,3}`-free bipartite matrix `A` over `𝕜 ∈ {ℝ, ℂ}` admitting a width-`3`
    factorization of length `m`, `2 * |E(G(A))| + o(G(A)) ≤ 4 * m`. -/
theorem bipartite_k23free_width3_bound {ι : Type*} [Fintype ι] [DecidableEq ι]
    (color : ι → Bool) (A : Matrix ι ι 𝕜)
    (hbip : IsBipartite color A) (hk23 : IsK23Free color A)
    {m : ℕ} (hfact : HasWidthKFactorization 3 m A) :
    2 * (bipEdges color A).card + oddVertCount A ≤ 4 * m := by
  obtain ⟨m', hm'_le, v, hv_k, _, hv_inj, hsum⟩ :=
    exists_distinct_support_factorization hfact
  have h := bipartite_k23free_distinct_support_pure_bound color A hbip hk23 hv_k hv_inj hsum
  omega

/-- Elementary bipartite width-`3` edge-covering bound: every width-`3` column covers at most `2`
    cross-part edges, so `|E(G(A))| ≤ 2 * m` for any bipartite matrix `A`. -/
theorem bipartite_edge_cover_bound {ι : Type*} [Fintype ι] [DecidableEq ι]
    (color : ι → Bool) (A : Matrix ι ι 𝕜)
    {m : ℕ} (hfact : HasWidthKFactorization 3 m A) :
    (bipEdges color A).card ≤ 2 * m := by
  classical
  rcases hfact with ⟨v, hv_k, hsum⟩
  let suppF : Fin m → Finset ι := fun j => (vecSupport (v j)).filter fun x => color x = false
  let suppT : Fin m → Finset ι := fun j => (vecSupport (v j)).filter fun x => color x = true
  let colCross : Fin m → Finset (ι × ι) := fun j => (suppF j) ×ˢ (suppT j)
  have hcol_le : ∀ j : Fin m, (colCross j).card ≤ 2 := by
    intro j
    have hdisj : Disjoint (suppF j) (suppT j) := by
      rw [Finset.disjoint_left]; intro x h1 h2
      have c1 := (Finset.mem_filter.mp h1).2; have c2 := (Finset.mem_filter.mp h2).2
      rw [c1] at c2; exact Bool.false_ne_true c2
    have hunion : suppF j ∪ suppT j = vecSupport (v j) := by
      ext x; simp only [suppF, suppT, Finset.mem_union, Finset.mem_filter]; cases color x <;> simp
    have hsum3 : (suppF j).card + (suppT j).card ≤ 3 := by
      rw [← Finset.card_union_of_disjoint hdisj, hunion]; exact hv_k j
    rw [Finset.card_product]
    by_cases h0 : (suppF j).card = 0
    · simp [h0]
    · by_cases h1 : (suppF j).card = 1
      · rw [h1, one_mul]; omega
      · by_cases h2 : (suppF j).card = 2
        · rw [h2]; omega
        · have ht0 : (suppT j).card = 0 := by omega
          simp [ht0]
  have hsub : bipEdges color A ⊆ Finset.univ.biUnion colCross := by
    intro p hp
    rw [mem_bipEdges] at hp
    rcases hp with ⟨hc1, hc2, hne⟩
    rw [hsum, Matrix.sum_apply] at hne
    have hex : ∃ j ∈ (Finset.univ : Finset (Fin m)), rankOne (v j) p.1 p.2 ≠ 0 := by
      by_contra hall; push Not at hall; exact hne (Finset.sum_eq_zero hall)
    rcases hex with ⟨j, _, hj⟩
    simp only [rankOne_apply] at hj
    have hv1 : v j p.1 ≠ 0 := left_ne_zero_of_mul hj
    have hv2 : v j p.2 ≠ 0 := fun h0 => right_ne_zero_of_mul hj (by simp [h0])
    exact Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j,
      Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨mem_vecSupport.mpr hv1, hc1⟩,
        Finset.mem_filter.mpr ⟨mem_vecSupport.mpr hv2, hc2⟩⟩⟩
  calc
    (bipEdges color A).card ≤ (Finset.univ.biUnion colCross).card := Finset.card_le_card hsub
    _ ≤ ∑ j : Fin m, (colCross j).card := Finset.card_biUnion_le
    _ ≤ ∑ _j : Fin m, 2 := Finset.sum_le_sum fun j _ => hcol_le j
    _ = 2 * m := by simp [mul_comm]

/-- `frank 3 A` ceiling form of Theorem 1.1 over any `𝕜 ∈ {ℝ, ℂ}`. -/
theorem bipartite_k23free_frank3_lower_bound {ι : Type*} [Fintype ι] [DecidableEq ι]
    (color : ι → Bool) (A : Matrix ι ι 𝕜)
    (hbip : IsBipartite color A) (hk23 : IsK23Free color A) :
    (((2 * (bipEdges color A).card + oddVertCount A + 3) / 4 : ℕ) : ℕ∞) ≤ frank 3 A := by
  refine le_frank_of_forall fun m hm => ?_
  have h := bipartite_k23free_width3_bound color A hbip hk23 hm
  omega

/-! ### Corollary 1.2: Odd Hypercubes `Q_d` (`d` odd) and the Cube `Q_3` (`frank_3 ≥ 8`) -/

/-- The `d`-dimensional hypercube adjacency relation on `Fin d → Bool`: Hamming distance `1`. -/
def hypercubeAdj {d : ℕ} (x y : Fin d → Bool) : Prop :=
  (Finset.univ.filter fun i : Fin d => x i ≠ y i).card = 1

/-- Bipartition of `Q_d` by parity of the number of `true` coordinates. -/
def hypercubeColor {d : ℕ} (x : Fin d → Bool) : Bool :=
  ((Finset.univ.filter fun i : Fin d => x i = true).card % 2 == 1)

lemma hypercube_adj_flip_color {d : ℕ} {x y : Fin d → Bool} (h : hypercubeAdj x y) :
    hypercubeColor x ≠ hypercubeColor y := by
  rcases Finset.card_eq_one.mp h with ⟨i₀, hi₀⟩
  have hdiff : ∀ i : Fin d, x i ≠ y i ↔ i = i₀ := by
    intro i
    have := Finset.ext_iff.mp hi₀ i
    simpa using this
  have hx_ne : x i₀ ≠ y i₀ := (hdiff i₀).mpr rfl
  have hsame : ∀ i : Fin d, i ≠ i₀ → x i = y i := fun i hi => by
    by_contra hne; exact hi ((hdiff i).mp hne)
  let Sx := Finset.univ.filter fun i : Fin d => x i = true
  let Sy := Finset.univ.filter fun i : Fin d => y i = true
  have hcard_diff : Sx.card + 1 = Sy.card ∨ Sy.card + 1 = Sx.card := by
    cases hxi : x i₀ <;> cases hyi : y i₀
    · rw [hxi, hyi] at hx_ne; exact absurd rfl hx_ne
    · left
      have hSy : Sy = insert i₀ Sx := by
        ext i; by_cases hi : i = i₀
        · subst hi; simp [Sx, Sy, hxi, hyi]
        · simp [Sx, Sy, hi, hsame i hi]
      have hni : i₀ ∉ Sx := by simp [Sx, hxi]
      rw [hSy, Finset.card_insert_of_notMem hni]
    · right
      have hSx : Sx = insert i₀ Sy := by
        ext i; by_cases hi : i = i₀
        · subst hi; simp [Sx, Sy, hxi, hyi]
        · simp [Sx, Sy, hi, hsame i hi]
      have hni : i₀ ∉ Sy := by simp [Sy, hyi]
      rw [hSx, Finset.card_insert_of_notMem hni]
    · rw [hxi, hyi] at hx_ne; exact absurd rfl hx_ne
  simp only [hypercubeColor]
  intro heq
  have h1' : ((Sx.card % 2 == 1) = true) ↔ ((Sy.card % 2 == 1) = true) := by rw [heq]
  simp only [beq_iff_eq] at h1'
  rcases hcard_diff with h1 | h2 <;> omega

lemma hypercube_K23Free {d : ℕ} (A : Matrix (Fin d → Bool) (Fin d → Bool) 𝕜)
    (hG : ∀ x y, x ≠ y → (A x y ≠ 0 ↔ hypercubeAdj x y)) :
    IsK23Free hypercubeColor A := by
  classical
  intro a b hab hab_col
  let D := Finset.univ.filter fun i : Fin d => a i ≠ b i
  by_cases hD2 : D.card = 2
  · rcases Finset.card_eq_two.mp hD2 with ⟨i₁, i₂, hi12, hDeq⟩
    -- Every common neighbor c differs from a in exactly one coordinate i ∈ {i₁, i₂}!
    have hsub : commonNeighbors hypercubeColor A a b ⊆
        { Function.update a i₁ (!a i₁), Function.update a i₂ (!a i₂) } := by
      intro c hc
      rw [mem_commonNeighbors] at hc
      have hac_ne : a ≠ c := fun h => hc.1 (by rw [h])
      have hbc_ne : b ≠ c := fun h => by subst h; exact hc.1 hab_col.symm
      have hac : hypercubeAdj a c := (hG a c hac_ne).mp hc.2.1
      have hbc : hypercubeAdj b c := (hG b c hbc_ne).mp hc.2.2
      rcases Finset.card_eq_one.mp hac with ⟨k, hk⟩
      have hk_diff : ∀ i, a i ≠ c i ↔ i = k := fun i => by simpa using Finset.ext_iff.mp hk i
      have hk_mem : k ∈ D := by
        by_contra hnotD
        have hab_k : a k = b k := by
          simp only [D, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hnotD
          exact hnotD
        -- Then c differs from b at k, AND at BOTH i₁ and i₂ (since c = a off k)!
        have hi1_ne_k : i₁ ≠ k := fun h => hnotD (by rw [← h, hDeq]; simp)
        have hi2_ne_k : i₂ ≠ k := fun h => hnotD (by rw [← h, hDeq]; simp)
        have hci1 : a i₁ = c i₁ := by by_contra h; exact hi1_ne_k ((hk_diff i₁).mp h)
        have hci2 : a i₂ = c i₂ := by by_contra h; exact hi2_ne_k ((hk_diff i₂).mp h)
        have hi1D : i₁ ∈ D := by rw [hDeq]; simp
        have hi2D : i₂ ∈ D := by rw [hDeq]; simp
        have hbi1 : b i₁ ≠ c i₁ := by
          rw [← hci1]; exact Ne.symm (Finset.mem_filter.mp hi1D).2
        have hbi2 : b i₂ ≠ c i₂ := by
          rw [← hci2]; exact Ne.symm (Finset.mem_filter.mp hi2D).2
        have hsub2 : ({i₁, i₂} : Finset (Fin d)) ⊆ Finset.univ.filter (fun i => b i ≠ c i) := by
          intro i hi; simp only [Finset.mem_insert, Finset.mem_singleton] at hi
          rcases hi with rfl | rfl <;> simp [hbi1, hbi2]
        have hge2 := Finset.card_le_card hsub2
        rw [Finset.card_pair hi12, hbc] at hge2
        omega
      rw [hDeq] at hk_mem
      have hc_upd : c = Function.update a k (!a k) := by
        ext i
        by_cases hik : i = k
        · subst hik
          have hne := (hk_diff i).mpr rfl
          simp only [Function.update_self]
          cases h1 : a i <;> cases h2 : c i <;> simp_all
        · rw [Function.update_of_ne hik]
          by_contra hne; exact hik ((hk_diff i).mp (Ne.symm hne))
      simp only [Finset.mem_insert, Finset.mem_singleton] at hk_mem ⊢
      rcases hk_mem with rfl | rfl
      · left; exact hc_upd
      · right; exact hc_upd
    exact (Finset.card_le_card hsub).trans Finset.card_le_two
  · -- If D.card ≠ 2, then NO common neighbor exists (card = 0 ≤ 2)!
    have hempty : commonNeighbors hypercubeColor A a b = ∅ := by
      ext c
      rw [mem_commonNeighbors]
      simp only [Finset.notMem_empty, iff_false, not_and]
      intro hcol hac_nz hbc_nz
      have hac_ne : a ≠ c := fun h => hcol (by rw [h])
      have hbc_ne : b ≠ c := fun h => by subst h; exact hcol hab_col.symm
      have hac := (hG a c hac_ne).mp hac_nz
      have hbc := (hG b c hbc_ne).mp hbc_nz
      rcases Finset.card_eq_one.mp hac with ⟨k₁, hk1⟩
      rcases Finset.card_eq_one.mp hbc with ⟨k₂, hk2⟩
      have h1 : ∀ i, a i ≠ c i ↔ i = k₁ := fun i => by simpa using Finset.ext_iff.mp hk1 i
      have h2 : ∀ i, b i ≠ c i ↔ i = k₂ := fun i => by simpa using Finset.ext_iff.mp hk2 i
      have hk12 : k₁ ≠ k₂ := by
        intro heq; subst heq
        apply hab; ext i
        by_cases hik : i = k₁
        · subst hik
          have ha1 := (h1 i).mpr rfl; have hb1 := (h2 i).mpr rfl
          cases h1' : a i <;> cases h2' : b i <;> cases h3' : c i <;> simp_all
        · have ha1 : a i = c i := by by_contra h; exact hik ((h1 i).mp h)
          have hb1 : b i = c i := by by_contra h; exact hik ((h2 i).mp h)
          rw [ha1, hb1]
      have hDeq : D = {k₁, k₂} := by
        ext i
        simp only [D, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Finset.mem_singleton]
        constructor
        · intro hne
          by_contra hnot
          push Not at hnot
          have ha1 : a i = c i := by by_contra h; exact hnot.1 ((h1 i).mp h)
          have hb1 : b i = c i := by by_contra h; exact hnot.2 ((h2 i).mp h)
          exact hne (ha1.trans hb1.symm)
        · rintro (rfl | rfl)
          · have ha1 := (h1 i).mpr rfl
            have hb1 : b i = c i := by by_contra h; exact hk12 ((h2 i).mp h)
            rwa [hb1]
          · have hb1 := (h2 i).mpr rfl
            have ha1 : a i = c i := by by_contra h; exact hk12.symm ((h1 i).mp h)
            rw [ha1]; exact hb1.symm
      exact hD2 (by rw [hDeq, Finset.card_pair hk12])
    rw [hempty]; simp

lemma hypercube_deg {d : ℕ} (A : Matrix (Fin d → Bool) (Fin d → Bool) 𝕜)
    (hG : ∀ x y, x ≠ y → (A x y ≠ 0 ↔ hypercubeAdj x y)) (x : Fin d → Bool) :
    matDeg A x = d := by
  classical
  have hbij : neighbors A x =
      Finset.univ.image (fun i : Fin d => Function.update x i (!x i)) := by
    ext y
    rw [mem_neighbors]
    simp only [Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨hyx, hnz⟩
      have hadj := (hG x y hyx.symm).mp hnz
      rcases Finset.card_eq_one.mp hadj with ⟨i, hi⟩
      refine ⟨i, ?_⟩
      have hdiff : ∀ k, x k ≠ y k ↔ k = i := fun k => by simpa using Finset.ext_iff.mp hi k
      ext k
      by_cases hki : k = i
      · subst hki
        have hne := (hdiff k).mpr rfl
        simp only [Function.update_self]
        cases h1 : x k <;> cases h2 : y k <;> simp_all
      · rw [Function.update_of_ne hki]
        by_contra hne; exact hki ((hdiff k).mp hne)
    · rintro ⟨i, rfl⟩
      have hne : Function.update x i (!x i) ≠ x := by
        intro heq
        have := congr_fun heq i
        simp only [Function.update_self] at this
        cases h1 : x i <;> simp_all
      refine ⟨hne, (hG x _ hne.symm).mpr ?_⟩
      have hfilt : (Finset.univ.filter fun k : Fin d => x k ≠ Function.update x i (!x i) k) = {i} := by
        ext k
        by_cases hki : k = i
        · subst hki
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, iff_true,
            Function.update_self]
          cases x k <;> decide
        · simp [hki]
      simp [hypercubeAdj, hfilt]
  rw [matDeg, hbij, Finset.card_image_of_injective]
  · simp
  · intro i j heq
    by_contra hij
    have h := congr_fun heq i
    dsimp only at h
    rw [Function.update_self, Function.update_of_ne hij] at h
    cases h1 : x i <;> simp_all

lemma hypercube_edges_card {d : ℕ} (hd : 1 ≤ d)
    (A : Matrix (Fin d → Bool) (Fin d → Bool) 𝕜)
    (hG : ∀ x y, x ≠ y → (A x y ≠ 0 ↔ hypercubeAdj x y)) :
    (bipEdges hypercubeColor A).card = d * 2 ^ (d - 1) := by
  classical
  -- Count false-colored vertices (card = 2^(d-1)); each has degree d!
  let F : Finset (Fin d → Bool) := Finset.univ.filter fun x => hypercubeColor x = false
  have hF_card : F.card = 2 ^ (d - 1) := by
    let i₀ : Fin d := ⟨0, by omega⟩
    let flip : (Fin d → Bool) → (Fin d → Bool) := fun x => Function.update x i₀ (!x i₀)
    have hflip_inv : Function.Involutive flip := by
      intro x; ext i; by_cases hi : i = i₀ <;> simp [flip, hi]
    have hflip_adj : ∀ x, hypercubeAdj x (flip x) := by
      intro x
      have hfilt : (Finset.univ.filter fun k : Fin d => x k ≠ flip x k) = {i₀} := by
        ext k; by_cases hk : k = i₀
        · subst hk
          simp only [flip, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
            iff_true, Function.update_self]
          cases x i₀ <;> simp
        · simp [flip, hk]
      simp [hypercubeAdj, hfilt]
    have hflip_col : ∀ x, hypercubeColor (flip x) ≠ hypercubeColor x :=
      fun x => (hypercube_adj_flip_color (hflip_adj x)).symm
    let T : Finset (Fin d → Bool) := Finset.univ.filter fun x => hypercubeColor x = true
    have hFT_eq : F.card = T.card := by
      refine Finset.card_bij (fun x _ => flip x) ?_ ?_ ?_
      · intro x hx
        have hfx := (Finset.mem_filter.mp hx).2
        have hne := hflip_col x
        rw [hfx] at hne
        cases ht : hypercubeColor (flip x) <;> simp_all [T]
      · intro x₁ _ x₂ _ h; exact hflip_inv.injective h
      · intro y hy
        refine ⟨flip y, ?_, hflip_inv y⟩
        have hty := (Finset.mem_filter.mp hy).2
        have hne := hflip_col y
        rw [hty] at hne
        cases hf : hypercubeColor (flip y) <;> simp_all [F]
    have hdisj : Disjoint F T := by
      rw [Finset.disjoint_left]; intro x h1 h2
      have c1 := (Finset.mem_filter.mp h1).2; have c2 := (Finset.mem_filter.mp h2).2
      rw [c1] at c2; exact Bool.false_ne_true c2
    have hunion : F ∪ T = Finset.univ := by
      ext x; simp only [F, T, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      cases hypercubeColor x <;> simp
    have htot : F.card + T.card = 2 ^ d := by
      rw [← Finset.card_union_of_disjoint hdisj, hunion]
      simp [Fintype.card_pi]
    have hpow : 2 ^ d = 2 * 2 ^ (d - 1) := by
      conv_lhs => rw [← Nat.sub_add_cancel hd, pow_succ, mul_comm]
    omega
  -- Sum degrees over x ∈ F
  have hbip : IsBipartite hypercubeColor A := fun x y hxy hnz =>
    hypercube_adj_flip_color ((hG x y hxy).mp hnz)
  have hsum_deg : (bipEdges hypercubeColor A).card = ∑ x ∈ F, matDeg A x := by
    have hfib := Finset.card_eq_sum_card_fiberwise
      (s := bipEdges hypercubeColor A) (t := F) (f := Prod.fst)
      (fun p hp => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (mem_bipEdges.mp hp).1⟩)
    rw [hfib]
    refine Finset.sum_congr rfl fun x hx => ?_
    have hcx : hypercubeColor x = false := (Finset.mem_filter.mp hx).2
    symm
    refine Finset.card_bij (fun y _ => (x, y)) ?_ ?_ ?_
    · intro y hy
      rw [mem_neighbors] at hy
      have hcy : hypercubeColor y = true := by
        have := hbip x y hy.1.symm hy.2; rw [hcx] at this; cases ht : hypercubeColor y <;> simp_all
      rw [Finset.mem_filter, mem_bipEdges]
      exact ⟨⟨hcx, hcy, hy.2⟩, rfl⟩
    · intro y₁ _ y₂ _ h; exact (Prod.mk.inj h).2
    · intro p hp
      rw [Finset.mem_filter, mem_bipEdges] at hp
      rcases hp with ⟨⟨_, hcp2, hnz⟩, rfl⟩
      refine ⟨p.2, ?_, rfl⟩
      rw [mem_neighbors]
      exact ⟨fun h => by rw [h, hcx] at hcp2; exact Bool.noConfusion hcp2, hnz⟩
  rw [hsum_deg]
  have hconst : ∑ x ∈ F, matDeg A x = ∑ _x ∈ F, d :=
    Finset.sum_congr rfl fun x _ => hypercube_deg A hG x
  rw [hconst, Finset.sum_const, smul_eq_mul, hF_card, mul_comm]

/-- **Corollary 1.2 (All Odd Hypercubes `Q_d`, `d = 2ℓ + 1 ≥ 3`).**
    Every PSD matrix over `𝕜 ∈ {ℝ, ℂ}` with matrix graph `Q_d` (`d ≥ 3` odd) satisfies
      `(d + 1) * 2^(d - 2) ≤ frank 3 A`. -/
theorem odd_hypercube_frank3_lower_bound {d : ℕ} (hd : 3 ≤ d) (hodd : Odd d)
    (A : Matrix (Fin d → Bool) (Fin d → Bool) 𝕜)
    (hG : ∀ x y, x ≠ y → (A x y ≠ 0 ↔ hypercubeAdj x y)) :
    (((d + 1) * 2 ^ (d - 2) : ℕ) : ℕ∞) ≤ frank 3 A := by
  have hbip : IsBipartite hypercubeColor A := fun x y hxy hnz =>
    hypercube_adj_flip_color ((hG x y hxy).mp hnz)
  have hk23 : IsK23Free hypercubeColor A := hypercube_K23Free A hG
  have hedges := hypercube_edges_card (by omega) A hG
  have hoddV : oddVertCount A = 2 ^ d := by
    have hall : (Finset.univ.filter fun x : Fin d → Bool => Odd (matDeg A x)) = Finset.univ := by
      ext x; simp [hypercube_deg A hG x, hodd]
    simp [oddVertCount, hall, Fintype.card_pi]
  refine le_frank_of_forall fun m hm => ?_
  have hb := bipartite_k23free_width3_bound hypercubeColor A hbip hk23 hm
  rw [hedges, hoddV] at hb
  have hpow1 : 2 ^ (d - 1) = 2 * 2 ^ (d - 2) := by
    have h1 : d - 1 = (d - 2) + 1 := by omega
    conv_lhs => rw [h1]
    rw [pow_succ, mul_comm]
  have hpow2 : 2 ^ d = 4 * 2 ^ (d - 2) := by
    have h2 : d = (d - 2) + 2 := by omega
    conv_lhs => rw [h2]
    rw [pow_add]; ring
  rw [hpow1, hpow2] at hb
  -- hb : 2 * (d * (2 * 2^(d-2))) + 4 * 2^(d-2) ≤ 4 * m
  have hfactor : 2 * (d * (2 * 2 ^ (d - 2))) + 4 * 2 ^ (d - 2) = 4 * ((d + 1) * 2 ^ (d - 2)) := by ring
  rw [hfactor] at hb
  omega

/-- **Resolution of Shaked-Monderer Example 2 Conjecture 2 (`Q_3`):**
    Every matrix with graph `Q_3` satisfies `8 ≤ frank 3 A` over `ℝ` and `ℂ`. -/
theorem cube_Q3_frank3_ge_eight
    (A : Matrix (Fin 3 → Bool) (Fin 3 → Bool) 𝕜)
    (hG : ∀ x y, x ≠ y → (A x y ≠ 0 ↔ hypercubeAdj x y)) :
    (8 : ℕ∞) ≤ frank 3 A := by
  have h := odd_hypercube_frank3_lower_bound (d := 3) (by omega) ⟨1, rfl⟩ A hG
  norm_num at h
  exact h

/-! ### Sharpness of the `K_{2,3}`-Free Hypothesis: `G(A) = K_{2,3}` with `frank_3(A) = 3 < 4` -/

/-- Explicit `5 × 3` integer matrix whose columns have support `3` and Gram matrix has graph `K_{2,3}`. -/
def k23Factor : Matrix (Fin 5) (Fin 3) 𝕜 :=
  !![1, 1, 1;
     1, 1, -2;
     1, 0, 0;
     0, 1, 0;
     0, 0, 1]

def k23Matrix : Matrix (Fin 5) (Fin 5) 𝕜 :=
  (k23Factor : Matrix (Fin 5) (Fin 3) 𝕜) * k23Factorᴴ

def k23Color : Fin 5 → Bool := fun i => decide (2 ≤ i.1)

/-- `k23Matrix` is bipartite with graph exactly `K_{2,3}` (`|E| = 6`, `o = 2`) and `frank_3 = 3 < 4`. -/
theorem k23_sharpness_witness :
    IsBipartite k23Color (k23Matrix : Matrix (Fin 5) (Fin 5) 𝕜) ∧
    (bipEdges k23Color (k23Matrix : Matrix (Fin 5) (Fin 5) 𝕜)).card = 6 ∧
    oddVertCount (k23Matrix : Matrix (Fin 5) (Fin 5) 𝕜) = 2 ∧
    frank 3 (k23Matrix : Matrix (Fin 5) (Fin 5) 𝕜) = 3 := by
  classical
  have hentry : ∀ i j : Fin 5, (k23Matrix : Matrix (Fin 5) (Fin 5) 𝕜) i j =
      (match i, j with
       | 0, 0 => 3 | 0, 1 => 0 | 0, 2 => 1 | 0, 3 => 1 | 0, 4 => 1
       | 1, 0 => 0 | 1, 1 => 6 | 1, 2 => 1 | 1, 3 => 1 | 1, 4 => -2
       | 2, 0 => 1 | 2, 1 => 1 | 2, 2 => 1 | 2, 3 => 0 | 2, 4 => 0
       | 3, 0 => 1 | 3, 1 => 1 | 3, 2 => 0 | 3, 3 => 1 | 3, 4 => 0
       | 4, 0 => 1 | 4, 1 => -2 | 4, 2 => 0 | 4, 3 => 0 | 4, 4 => 1) := by
    intro i j
    fin_cases i <;> fin_cases j <;>
      simp [k23Matrix, k23Factor, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_three,
        map_ofNat] <;> norm_num
  have hne_neg2 : (-2 : 𝕜) ≠ 0 := by norm_num
  have hne_one : (1 : 𝕜) ≠ 0 := one_ne_zero
  have hedges : (bipEdges k23Color (k23Matrix : Matrix (Fin 5) (Fin 5) 𝕜)).card = 6 := by
    have hEq : bipEdges k23Color (k23Matrix : Matrix (Fin 5) (Fin 5) 𝕜) =
        crossPairs k23Color := by
      ext ⟨x, y⟩
      rw [mem_bipEdges, mem_crossPairs]
      constructor
      · rintro ⟨hx, hy, _⟩; exact ⟨hx, hy⟩
      · rintro ⟨hx, hy⟩
        refine ⟨hx, hy, ?_⟩
        rw [hentry]
        fin_cases x <;> fin_cases y <;> simp [k23Color, hne_neg2] at hx hy ⊢
    rw [hEq]
    decide
  refine ⟨?_, hedges, ?_, ?_⟩
  · intro x y hxy hnz
    rw [hentry] at hnz
    fin_cases x <;> fin_cases y <;> simp [k23Color] at hxy hnz ⊢
  · have hdeg : ∀ x : Fin 5, matDeg (k23Matrix : Matrix (Fin 5) (Fin 5) 𝕜) x =
        if x.1 < 2 then 3 else 2 := by
      intro x
      fin_cases x
      · have hfilt : neighbors (k23Matrix : Matrix _ _ 𝕜) 0 = {2, 3, 4} := by
          ext y; rw [mem_neighbors, hentry]; fin_cases y <;> simp
        simp [matDeg, hfilt]
      · have hfilt : neighbors (k23Matrix : Matrix _ _ 𝕜) 1 = {2, 3, 4} := by
          ext y; rw [mem_neighbors, hentry]; fin_cases y <;> simp [hne_neg2]
        simp [matDeg, hfilt]
      · have hfilt : neighbors (k23Matrix : Matrix _ _ 𝕜) 2 = {0, 1} := by
          ext y; rw [mem_neighbors, hentry]; fin_cases y <;> simp
        simp [matDeg, hfilt]
      · have hfilt : neighbors (k23Matrix : Matrix _ _ 𝕜) 3 = {0, 1} := by
          ext y; rw [mem_neighbors, hentry]; fin_cases y <;> simp
        simp [matDeg, hfilt]
      · have hfilt : neighbors (k23Matrix : Matrix _ _ 𝕜) 4 = {0, 1} := by
          ext y; rw [mem_neighbors, hentry]; fin_cases y <;> simp [hne_neg2]
        simp [matDeg, hfilt]
    have hfilt_odd : (Finset.univ.filter fun x : Fin 5 => Odd (matDeg (k23Matrix : Matrix _ _ 𝕜) x)) =
        {0, 1} := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, hdeg]
      fin_cases x <;> decide
    simp [oddVertCount, hfilt_odd]
  · apply le_antisymm
    · refine frank_le_of_hasWidthKFactorization ?_
      rw [hasWidthKFactorization_iff_mul_conjTranspose]
      refine ⟨k23Factor, fun j => ?_, rfl⟩
      fin_cases j
      · have hsub : vecSupport (fun i : Fin 5 => (k23Factor : Matrix _ _ 𝕜) i 0) ⊆ {0, 1, 2} := by
          intro i hi; rw [mem_vecSupport] at hi; fin_cases i <;> simp [k23Factor] at hi ⊢
        exact (Finset.card_le_card hsub).trans (by decide)
      · have hsub : vecSupport (fun i : Fin 5 => (k23Factor : Matrix _ _ 𝕜) i 1) ⊆ {0, 1, 3} := by
          intro i hi; rw [mem_vecSupport] at hi; fin_cases i <;> simp [k23Factor] at hi ⊢
        exact (Finset.card_le_card hsub).trans (by decide)
      · have hsub : vecSupport (fun i : Fin 5 => (k23Factor : Matrix _ _ 𝕜) i 2) ⊆ {0, 1, 4} := by
          intro i hi; rw [mem_vecSupport] at hi; fin_cases i <;> simp [k23Factor] at hi ⊢
        exact (Finset.card_le_card hsub).trans (by decide)
    · refine le_frank_of_forall (b := 3) fun m hm => ?_
      have hc := bipartite_edge_cover_bound k23Color (k23Matrix : Matrix (Fin 5) (Fin 5) 𝕜) hm
      omega

/-! ### Proposition 1.5 (General Odd `q ≥ 3` Sharpness Family `K_{2,q}` with `frank_3 = q < q + 1`) -/

/-- `(2 + q) × q` integer factor matrix `V_q` whose Gram matrix has graph `K_{2,q}` (`q ≥ 3`). -/
def k2qFactor (q : ℕ) : Matrix (Fin 2 ⊕ Fin q) (Fin q) 𝕜 :=
  Matrix.of fun v j =>
    match v with
    | Sum.inl 0 => 1
    | Sum.inl 1 => if j.1 + 1 = q then -((q - 1 : ℕ) : 𝕜) else 1
    | Sum.inr i => if i = j then 1 else 0

def k2qMatrix (q : ℕ) : Matrix (Fin 2 ⊕ Fin q) (Fin 2 ⊕ Fin q) 𝕜 :=
  (k2qFactor q : Matrix (Fin 2 ⊕ Fin q) (Fin q) 𝕜) * (k2qFactor q)ᴴ

def k2qColor {q : ℕ} : Fin 2 ⊕ Fin q → Bool :=
  Sum.elim (fun _ => false) (fun _ => true)

/-- **Proposition 1.5 (Full General Sharpness Family over `ℝ` and `ℂ`):**
    For every odd `q ≥ 3`, `k2qMatrix q` is bipartite with graph `K_{2,q}` (`|E| = 2 * q`, `o = 2`)
    and satisfies `frank 3 (k2qMatrix q) = q` (strictly below `⌈(2|E| + o)/4⌉ = q + 1`). -/
theorem k2q_sharpness_exact_frank3 {q : ℕ} (hq : 3 ≤ q) (hodd : Odd q) :
    IsBipartite (k2qColor (q := q)) (k2qMatrix q : Matrix (Fin 2 ⊕ Fin q) (Fin 2 ⊕ Fin q) 𝕜) ∧
    (bipEdges (k2qColor (q := q)) (k2qMatrix q : Matrix (Fin 2 ⊕ Fin q) (Fin 2 ⊕ Fin q) 𝕜)).card = 2 * q ∧
    oddVertCount (k2qMatrix q : Matrix (Fin 2 ⊕ Fin q) (Fin 2 ⊕ Fin q) 𝕜) = 2 ∧
    frank 3 (k2qMatrix q : Matrix (Fin 2 ⊕ Fin q) (Fin 2 ⊕ Fin q) 𝕜) = (q : ℕ∞) := by
  classical
  have hstar_nat : ∀ n : ℕ, star ((n : 𝕜)) = (n : 𝕜) := fun n => by simp
  have hlast_ne : (-((q - 1 : ℕ) : 𝕜)) ≠ 0 := by
    rw [neg_ne_zero, Nat.cast_ne_zero]; omega
  -- Explicit entry formulas for k2qMatrix q
  let jlast : Fin q := ⟨q - 1, by omega⟩
  have h01 : (k2qMatrix q : Matrix _ _ 𝕜) (Sum.inl 0) (Sum.inl 1) = 0 := by
    simp only [k2qMatrix, k2qFactor, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply,
      one_mul]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ jlast)]
    have hlast_eq : jlast.1 + 1 = q := by dsimp only [jlast]; omega
    have hrest : ∑ j ∈ Finset.univ.erase jlast,
        star (if j.1 + 1 = q then -((q - 1 : ℕ) : 𝕜) else (1 : 𝕜)) = ((q - 1 : ℕ) : 𝕜) := by
      have h1 : ∀ j ∈ Finset.univ.erase jlast,
          star (if j.1 + 1 = q then -((q - 1 : ℕ) : 𝕜) else (1 : 𝕜)) = 1 := by
        intro j hj
        have hne : j ≠ jlast := (Finset.mem_erase.mp hj).1
        have hne' : j.1 + 1 ≠ q := by
          intro heq; apply hne; apply Fin.ext; dsimp only [jlast]; omega
        simp [hne']
      rw [Finset.sum_congr rfl h1, Finset.sum_const, nsmul_eq_mul, mul_one,
        Finset.card_erase_of_mem (Finset.mem_univ jlast), Finset.card_univ, Fintype.card_fin]
    rw [hrest]
    simp [hlast_eq, star_neg, hstar_nat]
  have h10 : (k2qMatrix q : Matrix _ _ 𝕜) (Sum.inl 1) (Sum.inl 0) = 0 := by
    have hH : (k2qMatrix q : Matrix _ _ 𝕜)ᴴ = k2qMatrix q := by
      simp [k2qMatrix, Matrix.conjTranspose_mul]
    have := congr_fun (congr_fun hH (Sum.inl 1)) (Sum.inl 0)
    simpa [Matrix.conjTranspose_apply, h01] using this.symm
  have hinr_inr : ∀ i₁ i₂ : Fin q, (k2qMatrix q : Matrix _ _ 𝕜) (Sum.inr i₁) (Sum.inr i₂) =
      if i₁ = i₂ then 1 else 0 := by
    intro i₁ i₂
    simp only [k2qMatrix, k2qFactor, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply]
    have hterm : ∀ j : Fin q, (if i₁ = j then (1 : 𝕜) else 0) * star (if i₂ = j then (1 : 𝕜) else 0) =
        if j = i₁ then (if i₁ = i₂ then 1 else 0) else 0 := by
      intro j
      by_cases h1 : j = i₁
      · subst h1; by_cases h2 : i₂ = j <;> simp [h2, eq_comm]
      · have h1' : i₁ ≠ j := Ne.symm h1; simp [h1, h1']
    rw [Finset.sum_congr rfl fun j _ => hterm j]
    simp
  have h0_inr : ∀ i : Fin q, (k2qMatrix q : Matrix _ _ 𝕜) (Sum.inl 0) (Sum.inr i) = 1 := by
    intro i
    simp only [k2qMatrix, k2qFactor, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply,
      one_mul]
    have hterm : ∀ j : Fin q, star (if i = j then (1 : 𝕜) else 0) = if j = i then 1 else 0 := by
      intro j
      by_cases h : j = i
      · subst h; simp
      · simp [h, Ne.symm h]
    rw [Finset.sum_congr rfl fun j _ => hterm j]
    simp
  have h1_inr : ∀ i : Fin q, (k2qMatrix q : Matrix _ _ 𝕜) (Sum.inl 1) (Sum.inr i) =
      if i.1 + 1 = q then -((q - 1 : ℕ) : 𝕜) else 1 := by
    intro i
    simp only [k2qMatrix, k2qFactor, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply]
    have hterm : ∀ j : Fin q, (if j.1 + 1 = q then -((q - 1 : ℕ) : 𝕜) else 1) *
        star (if i = j then (1 : 𝕜) else 0) =
        if j = i then (if i.1 + 1 = q then -((q - 1 : ℕ) : 𝕜) else 1) else 0 := by
      intro j
      by_cases h : j = i
      · subst h; simp
      · have h' : i ≠ j := Ne.symm h; simp [h, h']
    rw [Finset.sum_congr rfl fun j _ => hterm j]
    simp
  have hinr_0 : ∀ i : Fin q, (k2qMatrix q : Matrix _ _ 𝕜) (Sum.inr i) (Sum.inl 0) = 1 := by
    intro i
    have hH : (k2qMatrix q : Matrix _ _ 𝕜)ᴴ = k2qMatrix q := by
      simp [k2qMatrix, Matrix.conjTranspose_mul]
    have := congr_fun (congr_fun hH (Sum.inr i)) (Sum.inl 0)
    simpa [Matrix.conjTranspose_apply, h0_inr i] using this.symm
  have hinr_1 : ∀ i : Fin q, (k2qMatrix q : Matrix _ _ 𝕜) (Sum.inr i) (Sum.inl 1) =
      if i.1 + 1 = q then -((q - 1 : ℕ) : 𝕜) else 1 := by
    intro i
    have hH : (k2qMatrix q : Matrix _ _ 𝕜)ᴴ = k2qMatrix q := by
      simp [k2qMatrix, Matrix.conjTranspose_mul]
    have := congr_fun (congr_fun hH (Sum.inr i)) (Sum.inl 1)
    rw [Matrix.conjTranspose_apply, h1_inr i] at this
    rw [← this]
    by_cases h : i.1 + 1 = q <;> simp [h, star_neg, hstar_nat]
  have h1_inr_ne : ∀ i : Fin q, (k2qMatrix q : Matrix _ _ 𝕜) (Sum.inl 1) (Sum.inr i) ≠ 0 := by
    intro i; rw [h1_inr i]; split_ifs <;> [exact hlast_ne; exact one_ne_zero]
  have hinr_1_ne : ∀ i : Fin q, (k2qMatrix q : Matrix _ _ 𝕜) (Sum.inr i) (Sum.inl 1) ≠ 0 := by
    intro i; rw [hinr_1 i]; split_ifs <;> [exact hlast_ne; exact one_ne_zero]
  have hedges : (bipEdges (k2qColor (q := q)) (k2qMatrix q : Matrix _ _ 𝕜)).card = 2 * q := by
    have hEq : bipEdges (k2qColor (q := q)) (k2qMatrix q : Matrix _ _ 𝕜) =
        crossPairs (k2qColor (q := q)) := by
      ext ⟨x, y⟩
      rw [mem_bipEdges, mem_crossPairs]
      constructor
      · rintro ⟨hx, hy, _⟩; exact ⟨hx, hy⟩
      · rintro ⟨hx, hy⟩
        refine ⟨hx, hy, ?_⟩
        cases x with
        | inl a =>
          cases y with
          | inl b => simp [k2qColor] at hy
          | inr i =>
            fin_cases a
            · simp [h0_inr i]
            · simpa using h1_inr_ne i
        | inr i => simp [k2qColor] at hx
    rw [hEq]
    have hcp : crossPairs (k2qColor (q := q)) =
        (Finset.univ.image (Sum.inl : Fin 2 → Fin 2 ⊕ Fin q)) ×ˢ
        (Finset.univ.image (Sum.inr : Fin q → Fin 2 ⊕ Fin q)) := by
      ext ⟨x, y⟩
      simp only [mem_crossPairs, Finset.mem_product, Finset.mem_image, Finset.mem_univ, true_and]
      cases x <;> cases y <;> simp [k2qColor]
    rw [hcp, Finset.card_product, Finset.card_image_of_injective _ Sum.inl_injective,
      Finset.card_image_of_injective _ Sum.inr_injective]
    simp
  refine ⟨?_, hedges, ?_, ?_⟩
  · -- IsBipartite
    intro x y hxy hnz
    cases x with
    | inl a =>
      cases y with
      | inl b =>
        fin_cases a <;> fin_cases b
        · exact absurd rfl hxy
        · exact absurd h01 hnz
        · exact absurd h10 hnz
        · exact absurd rfl hxy
      | inr i => simp [k2qColor]
    | inr i =>
      cases y with
      | inl b => simp [k2qColor]
      | inr j =>
        have hij : i ≠ j := fun h => hxy (by rw [h])
        rw [hinr_inr i j] at hnz
        simp [hij] at hnz
  · -- oddVertCount = 2
    have hdeg_inl : ∀ a : Fin 2, matDeg (k2qMatrix q : Matrix _ _ 𝕜) (Sum.inl a) = q := by
      intro a
      have hfilt : neighbors (k2qMatrix q : Matrix _ _ 𝕜) (Sum.inl a) =
          Finset.univ.image (Sum.inr : Fin q → Fin 2 ⊕ Fin q) := by
        ext y
        rw [mem_neighbors]
        simp only [Finset.mem_image, Finset.mem_univ, true_and]
        cases y with
        | inl b =>
          simp only [reduceCtorEq, exists_false, iff_false, not_and]
          intro hba
          fin_cases a <;> fin_cases b
          · exact absurd rfl hba
          · exact not_not.mpr h01
          · exact not_not.mpr h10
          · exact absurd rfl hba
        | inr i =>
          simp only [Sum.inr.injEq, exists_eq, iff_true]
          refine ⟨by simp, ?_⟩
          fin_cases a
          · simp [h0_inr i]
          · simpa using h1_inr_ne i
      rw [matDeg, hfilt, Finset.card_image_of_injective _ Sum.inr_injective]
      simp
    have hdeg_inr : ∀ i : Fin q, matDeg (k2qMatrix q : Matrix _ _ 𝕜) (Sum.inr i) = 2 := by
      intro i
      have hfilt : neighbors (k2qMatrix q : Matrix _ _ 𝕜) (Sum.inr i) =
          {Sum.inl 0, Sum.inl 1} := by
        ext y
        rw [mem_neighbors]
        simp only [Finset.mem_insert, Finset.mem_singleton]
        cases y with
        | inl a =>
          fin_cases a
          · simp [hinr_0 i]
          · simp [hinr_1_ne i]
        | inr j =>
          simp only [reduceCtorEq, or_self, iff_false, not_and, not_not]
          intro hji
          have hij : i ≠ j := fun h => hji (by rw [h])
          rw [hinr_inr i j]; simp [hij]
      rw [matDeg, hfilt, Finset.card_pair (by simp)]
    have hfilt_odd : (Finset.univ.filter fun x : Fin 2 ⊕ Fin q =>
        Odd (matDeg (k2qMatrix q : Matrix _ _ 𝕜) x)) = {Sum.inl 0, Sum.inl 1} := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton]
      cases x with
      | inl a =>
        fin_cases a <;> simp [hdeg_inl, hodd]
      | inr i =>
        simp [hdeg_inr i]
    rw [oddVertCount, hfilt_odd, Finset.card_pair (by simp)]
  · -- frank 3 (k2qMatrix q) = q
    apply le_antisymm
    · refine frank_le_of_hasWidthKFactorization ?_
      rw [hasWidthKFactorization_iff_mul_conjTranspose]
      refine ⟨k2qFactor q, fun j => ?_, rfl⟩
      have hsub : vecSupport (fun v : Fin 2 ⊕ Fin q => (k2qFactor q : Matrix _ _ 𝕜) v j) ⊆
          {Sum.inl 0, Sum.inl 1, Sum.inr j} := by
        intro v hv
        rw [mem_vecSupport] at hv
        simp only [Finset.mem_insert, Finset.mem_singleton]
        cases v with
        | inl a => fin_cases a <;> simp
        | inr i =>
          by_cases hij : i = j
          · subst hij; simp
          · simp [k2qFactor, hij] at hv
      exact (Finset.card_le_card hsub).trans (by
        calc ({Sum.inl 0, Sum.inl 1, Sum.inr j} : Finset (Fin 2 ⊕ Fin q)).card
            ≤ ({Sum.inl 1, Sum.inr j} : Finset _).card + 1 := Finset.card_insert_le _ _
          _ ≤ 2 + 1 := Nat.add_le_add_right Finset.card_le_two 1
          _ = 3 := rfl)
    · refine le_frank_of_forall fun m hm => ?_
      have hc := bipartite_edge_cover_bound (k2qColor (q := q)) (k2qMatrix q : Matrix _ _ 𝕜) hm
      omega

end CubeFW3
