import FactorWidth3.SparseElim
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Dimension.Finrank

open scoped Matrix BigOperators

namespace FactorWidth3

variable {𝕜 : Type*} [RCLike 𝕜]

/-! ### Auxiliary Linear Algebra & Graph Lemmas -/

/-- If `R` is Hermitian PSD and `Re(x* R x) = 0`, then `R x = 0`. -/
lemma IsPSD.mulVec_eq_zero_of_re_quad_eq_zero {V : Type*} [Fintype V]
    {R : Matrix V V 𝕜} (hR : IsPSD R) {x : V → 𝕜}
    (hx : RCLike.re (star x ⬝ᵥ R.mulVec x) = 0) :
    R.mulVec x = 0 := by
  by_contra hy_ne
  set y : V → 𝕜 := R.mulVec x
  have hny_pos : 0 < RCLike.re (star y ⬝ᵥ y) := by
    have hsum : RCLike.re (star y ⬝ᵥ y) = ∑ i : V, ‖y i‖ ^ 2 := by
      simp only [dotProduct, Pi.star_apply, map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [RCLike.star_def, RCLike.conj_mul]
      rw [show (‖y i‖ : 𝕜) ^ 2 = ((‖y i‖ ^ 2 : ℝ) : 𝕜) by push_cast; rfl, RCLike.ofReal_re]
    rw [hsum]
    have hex : ∃ i : V, y i ≠ 0 := Function.ne_iff.mp hy_ne
    rcases hex with ⟨i₀, hi₀⟩
    exact Finset.sum_pos' (fun i _ => sq_nonneg ‖y i‖)
      ⟨i₀, Finset.mem_univ i₀, sq_pos_of_pos (norm_pos_iff.mpr hi₀)⟩
  set ny : ℝ := RCLike.re (star y ⬝ᵥ y)
  set q : ℝ := RCLike.re (star y ⬝ᵥ R.mulVec y)
  have hq_nn : 0 ≤ q := hR.2 y
  set t : ℝ := ny / (q + 1)
  have ht_pos : 0 < t := div_pos hny_pos (by linarith)
  let w : V → 𝕜 := x + (-t : 𝕜) • y
  have hcross : star x ⬝ᵥ R.mulVec y = star y ⬝ᵥ y := by
    have h1 : star x ⬝ᵥ R.mulVec y = star (R.mulVec x) ⬝ᵥ y := by
      simp only [dotProduct, Matrix.mulVec, Pi.star_apply, star_sum, star_mul,
        Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      have hij : star (R i j) = R j i := by
        have := congr_fun (congr_fun hR.1 j) i
        simpa [Matrix.conjTranspose_apply] using this
      rw [hij]; ring
    exact h1
  have hquad : star w ⬝ᵥ R.mulVec w =
      star x ⬝ᵥ R.mulVec x + (-t : 𝕜) * (star y ⬝ᵥ y) +
      (-t : 𝕜) * (star y ⬝ᵥ y) + ((t * t : ℝ) : 𝕜) * (star y ⬝ᵥ R.mulVec y) := by
    have hsw : star w = star x + (-t : 𝕜) • star y := by
      ext i
      simp [w, RCLike.star_def]
    rw [hsw, Matrix.mulVec_add, Matrix.mulVec_smul, dotProduct_add, add_dotProduct, add_dotProduct,
      dotProduct_smul, smul_dotProduct, smul_dotProduct, dotProduct_smul, hcross]
    simp only [smul_eq_mul, y]
    push_cast
    ring
  have hx' : RCLike.re (star x ⬝ᵥ R.mulVec x) = 0 := hx
  have hre_w : RCLike.re (star w ⬝ᵥ R.mulVec w) = -2 * t * ny + t * t * q := by
    rw [hquad]
    simp only [map_add, hx', zero_add]
    have h1 : RCLike.re ((-t : 𝕜) * (star y ⬝ᵥ y)) = -t * ny := by
      rw [show (-t : 𝕜) = ((-t : ℝ) : 𝕜) by push_cast; rfl, RCLike.re_ofReal_mul]
    have h2 : RCLike.re (((t * t : ℝ) : 𝕜) * (star y ⬝ᵥ R.mulVec y)) = t * t * q := by
      rw [RCLike.re_ofReal_mul]
    rw [h1, h2]
    ring
  have hneg : -2 * t * ny + t * t * q < 0 := by
    have hq_lt : t * q < ny := by
      dsimp only [t]
      rw [div_mul_eq_mul_div, div_lt_iff₀ (by linarith : (0 : ℝ) < q + 1)]
      nlinarith
    nlinarith
  linarith [hR.2 w]

/-- PSD monotonicity of matrix rank: if `R, Q` are PSD, then `R.rank ≤ (R + Q).rank`. -/
lemma rank_le_of_add_isPSD {V : Type*} [Fintype V]
    {R Q : Matrix V V 𝕜} (hR : IsPSD R) (hQ : IsPSD Q) :
    R.rank ≤ (R + Q).rank := by
  have hker : LinearMap.ker (R + Q).mulVecLin ≤ LinearMap.ker R.mulVecLin := by
    intro x hx
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply] at hx ⊢
    have hsum0 : RCLike.re (star x ⬝ᵥ R.mulVec x) + RCLike.re (star x ⬝ᵥ Q.mulVec x) = 0 := by
      rw [← map_add, ← dotProduct_add, ← Matrix.add_mulVec, hx, dotProduct_zero, map_zero]
    have hR0 : RCLike.re (star x ⬝ᵥ R.mulVec x) = 0 := by
      linarith [hR.2 x, hQ.2 x]
    exact hR.mulVec_eq_zero_of_re_quad_eq_zero hR0
  have h1 := LinearMap.finrank_range_add_finrank_ker R.mulVecLin
  have h2 := LinearMap.finrank_range_add_finrank_ker (R + Q).mulVecLin
  have hle : Module.finrank 𝕜 (LinearMap.ker (R + Q).mulVecLin) ≤
      Module.finrank 𝕜 (LinearMap.ker R.mulVecLin) := Submodule.finrank_mono hker
  change Module.finrank 𝕜 (LinearMap.range R.mulVecLin) ≤
    Module.finrank 𝕜 (LinearMap.range (R + Q).mulVecLin)
  omega

/-- Rank is additive on block-diagonal matrices `fromBlocks B 0 0 C`. -/
lemma rank_fromBlocks_zero {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    (B : Matrix ι₁ ι₁ 𝕜) (C : Matrix ι₂ ι₂ 𝕜) :
    (Matrix.fromBlocks B 0 0 C).rank = B.rank + C.rank := by
  let e : (ι₁ ⊕ ι₂ → 𝕜) ≃ₗ[𝕜] (ι₁ → 𝕜) × (ι₂ → 𝕜) :=
    LinearEquiv.sumArrowLequivProdArrow ι₁ ι₂ 𝕜 𝕜
  have hmap : Submodule.map e.toLinearMap (LinearMap.range (Matrix.fromBlocks B 0 0 C).mulVecLin) =
      (LinearMap.range B.mulVecLin).prod (LinearMap.range C.mulVecLin) := by
    ext ⟨u, v⟩
    simp only [Submodule.mem_map, LinearMap.mem_range, Submodule.mem_prod,
      LinearEquiv.coe_coe]
    constructor
    · rintro ⟨w, ⟨x, rfl⟩, hw⟩
      have h1 : u = B.mulVec (x ∘ Sum.inl) := by
        have := congr_arg Prod.fst hw
        ext i
        have hi := congr_fun this i
        simp only [e, LinearEquiv.sumArrowLequivProdArrow_apply_fst, Matrix.mulVecLin_apply,
          Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Matrix.fromBlocks_apply₁₁,
          Matrix.fromBlocks_apply₁₂, Matrix.zero_apply, zero_mul, Finset.sum_const_zero,
          add_zero] at hi
        exact hi.symm
      have h2 : v = C.mulVec (x ∘ Sum.inr) := by
        have := congr_arg Prod.snd hw
        ext j
        have hj := congr_fun this j
        simp only [e, LinearEquiv.sumArrowLequivProdArrow_apply_snd, Matrix.mulVecLin_apply,
          Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Matrix.fromBlocks_apply₂₁,
          Matrix.fromBlocks_apply₂₂, Matrix.zero_apply, zero_mul, Finset.sum_const_zero,
          zero_add] at hj
        exact hj.symm
      exact ⟨⟨x ∘ Sum.inl, h1.symm⟩, ⟨x ∘ Sum.inr, h2.symm⟩⟩
    · rintro ⟨⟨x₁, rfl⟩, ⟨x₂, rfl⟩⟩
      refine ⟨(Matrix.fromBlocks B 0 0 C).mulVecLin (Sum.elim x₁ x₂), ⟨Sum.elim x₁ x₂, rfl⟩, ?_⟩
      apply Prod.ext
      · ext i
        simp [e, Matrix.mulVec, dotProduct, Fintype.sum_sum_type]
      · ext j
        simp [e, Matrix.mulVec, dotProduct, Fintype.sum_sum_type]
  change Module.finrank 𝕜 (LinearMap.range (Matrix.fromBlocks B 0 0 C).mulVecLin) =
    Module.finrank 𝕜 (LinearMap.range B.mulVecLin) + Module.finrank 𝕜 (LinearMap.range C.mulVecLin)
  rw [← e.finrank_map_eq, hmap]
  let pe : ↥((LinearMap.range B.mulVecLin).prod (LinearMap.range C.mulVecLin)) ≃ₗ[𝕜]
      ↥(LinearMap.range B.mulVecLin) × ↥(LinearMap.range C.mulVecLin) :=
    { toFun := fun z => (⟨z.1.1, z.2.1⟩, ⟨z.1.2, z.2.2⟩)
      invFun := fun p => ⟨(p.1.1, p.2.1), p.1.2, p.2.2⟩
      left_inv := fun ⟨⟨_, _⟩, _, _⟩ => rfl
      right_inv := fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ => rfl
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  rw [pe.finrank_eq, Module.finrank_prod]

/-- Elementary Prim's-algorithm spanning tree selection: any connected multigraph
    indexed by `edgeCols` on a nonempty finite vertex set `V` contains a subset `T ⊆ edgeCols`
    of size `Fintype.card V - 1` that spans `V`. -/
lemma exists_spanning_tree_cols {V α : Type*} [Fintype V] [DecidableEq V] [DecidableEq α]
    [Nonempty V] (edgeCols : Finset α) (edgeOf : α → Sym2 V)
    (hconn : (multisetGraph (edgeCols.val.map edgeOf)).Connected) :
    ∃ T ⊆ edgeCols, T.card = Fintype.card V - 1 ∧
      (multisetGraph (T.val.map edgeOf)).Connected := by
  classical
  -- Grow a connected subset U of V together with T ⊆ edgeCols of size U.card - 1
  have hgrow : ∀ k : ℕ, k ≤ Fintype.card V - 1 →
      ∃ (U : Finset V) (T : Finset α),
        U.card = k + 1 ∧ T ⊆ edgeCols ∧ T.card = k ∧
        (∀ j ∈ T, ∀ x ∈ edgeOf j, x ∈ U) ∧
        (∀ a ∈ U, ∀ b ∈ U, (multisetGraph (T.val.map edgeOf)).Reachable a b) := by
    intro k
    induction k with
    | zero =>
      intro _
      obtain ⟨v₀⟩ := ‹Nonempty V›
      exact ⟨{v₀}, ∅, Finset.card_singleton v₀, Finset.empty_subset _, Finset.card_empty,
        fun _ h => absurd h (Finset.notMem_empty _),
        fun a ha b hb => by
          rw [Finset.mem_singleton.mp ha, Finset.mem_singleton.mp hb]⟩
    | succ k ih =>
      intro hk
      obtain ⟨U, T, hU_card, hT_sub, hT_card, hT_in, hU_reach⟩ := ih (by omega)
      -- Since U.card = k + 1 < Fintype.card V, there exists a vertex y ∉ U
      have hU_lt : U.card < Fintype.card V := by omega
      have hex_y : ∃ y : V, y ∉ U := by
        by_contra hall
        push Not at hall
        have hsub : (Finset.univ : Finset V) ⊆ U := fun x _ => hall x
        have := Finset.card_le_card hsub
        rw [Finset.card_univ] at this
        omega
      obtain ⟨y, hy⟩ := hex_y
      obtain ⟨u₀, hu₀⟩ := Finset.card_pos.mp (by omega : 0 < U.card)
      obtain ⟨p⟩ := hconn u₀ y
      -- Along walk p from u₀ ∈ U to y ∉ U, find an edge crossing from U to V \ U
      have hcross : ∀ {s t : V} (w : (multisetGraph (edgeCols.val.map edgeOf)).Walk s t),
          s ∈ U → t ∉ U →
          ∃ a ∈ U, ∃ b ∉ U, (multisetGraph (edgeCols.val.map edgeOf)).Adj a b := by
        intro s t w
        induction w with
        | nil => intro hs ht; exact absurd hs ht
        | @cons x₁ x₂ x₃ hadj rest ihw =>
          intro hx₁ hx₃
          by_cases hx₂ : x₂ ∈ U
          · exact ihw hx₂ hx₃
          · exact ⟨x₁, hx₁, x₂, hx₂, hadj⟩
      obtain ⟨a, ha, b, hb, hadj⟩ := hcross p hu₀ hy
      have hmem : s(a, b) ∈ edgeCols.val.map edgeOf := hadj.2
      rcases Multiset.mem_map.mp hmem with ⟨j, hj_cols, hj_eq⟩
      have hj_not_T : j ∉ T := by
        intro hjT
        have hb_in : b ∈ edgeOf j := by rw [hj_eq]; exact Sym2.mem_mk_right a b
        exact hb (hT_in j hjT b hb_in)
      refine ⟨insert b U, insert j T, Finset.card_insert_of_notMem hb ▸ by omega,
        Finset.insert_subset_iff.mpr ⟨hj_cols, hT_sub⟩,
        Finset.card_insert_of_notMem hj_not_T ▸ by omega, ?_, ?_⟩
      · intro j' hj' x hx
        rcases Finset.mem_insert.mp hj' with rfl | hj'T
        · rw [hj_eq, Sym2.mem_iff] at hx
          rcases hx with rfl | rfl
          · exact Finset.mem_insert_of_mem ha
          · exact Finset.mem_insert_self x U
        · exact Finset.mem_insert_of_mem (hT_in j' hj'T x hx)
      · have hmono : ∀ {x y : V}, (multisetGraph (T.val.map edgeOf)).Reachable x y →
            (multisetGraph ((insert j T).val.map edgeOf)).Reachable x y := by
          intro x y hr
          refine SimpleGraph.Reachable.mono ?_ hr
          intro p q ⟨hne, hm⟩
          refine ⟨hne, ?_⟩
          rcases Multiset.mem_map.mp hm with ⟨c, hc, hce⟩
          exact Multiset.mem_map.mpr ⟨c, Finset.mem_insert_of_mem hc, hce⟩
        have hab_new : (multisetGraph ((insert j T).val.map edgeOf)).Adj a b := by
          refine ⟨hadj.1, Multiset.mem_map.mpr ⟨j, Finset.mem_insert_self j T, hj_eq⟩⟩
        intro x hx y hy'
        rcases Finset.mem_insert.mp hx with hxb | hxU <;>
          rcases Finset.mem_insert.mp hy' with hyb | hyU
        · rw [hxb, hyb]
        · rw [hxb]
          exact (SimpleGraph.Adj.reachable hab_new.symm).trans (hmono (hU_reach a ha y hyU))
        · rw [hyb]
          exact (hmono (hU_reach x hxU a ha)).trans (SimpleGraph.Adj.reachable hab_new)
        · exact hmono (hU_reach x hxU y hyU)
  obtain ⟨U, T, hU_card, hT_sub, hT_card, _, hU_reach⟩ := hgrow (Fintype.card V - 1) le_rfl
  have hU_univ : U = Finset.univ := by
    apply Finset.eq_univ_of_card
    have hpos : 1 ≤ Fintype.card V := Fintype.card_pos
    omega
  refine ⟨T, hT_sub, hT_card, SimpleGraph.Connected.mk fun a b => ?_⟩
  exact hU_reach a (hU_univ ▸ Finset.mem_univ a) b (hU_univ ▸ Finset.mem_univ b)

/-! ### Component Separation Lemma (Unified Proof — No Case Analysis!) -/

/-- Support of a restricted vector `fun p : {a // a ∈ S} => v p.1`. -/
lemma card_vecSupport_restrict_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    (S : Finset ι) (v : ι → 𝕜) :
    (vecSupport (fun p : {a // a ∈ S} => v p.1)).card ≤ (vecSupport v).card := by
  have hsub : (vecSupport (fun p : {a // a ∈ S} => v p.1)).map
      ⟨Subtype.val, Subtype.val_injective⟩ ⊆ vecSupport v := by
    intro a ha
    rcases Finset.mem_map.mp ha with ⟨p, hp, rfl⟩
    rw [mem_vecSupport] at hp ⊢
    exact hp
  have hc := Finset.card_le_card hsub
  rwa [Finset.card_map] at hc

/-- Extend a width-3 factorization on a subset `{a // a ∈ S}` back to `ι` by padding with zeros. -/
lemma lift_width3_factorization_subtype {ι : Type*} [Fintype ι] [DecidableEq ι]
    (S : Finset ι) {M : Matrix ι ι 𝕜} {r : ℕ}
    (hzero : ∀ i j, (i ∉ S ∨ j ∉ S) → M i j = 0)
    (hsub : HasWidthKFactorization 3 r
      (M.submatrix (Subtype.val : {a // a ∈ S} → ι) Subtype.val)) :
    HasWidthKFactorization 3 r M := by
  classical
  rcases hsub with ⟨v, hv, hsum⟩
  let vext : Fin r → (ι → 𝕜) := fun j i => if hi : i ∈ S then v j ⟨i, hi⟩ else 0
  refine ⟨vext, fun j => ?_, ?_⟩
  · have hsub_s : vecSupport (vext j) ⊆
        (vecSupport (v j)).map ⟨Subtype.val, Subtype.val_injective⟩ := by
      intro i hi
      rw [mem_vecSupport] at hi
      by_cases hiS : i ∈ S
      · refine Finset.mem_map.mpr ⟨⟨i, hiS⟩, ?_, rfl⟩
        simpa [vext, hiS] using hi
      · simp [vext, hiS] at hi
    exact (Finset.card_le_card hsub_s).trans (by simpa using hv j)
  · ext i j
    by_cases hi : i ∈ S
    · by_cases hj : j ∈ S
      · have := congr_fun (congr_fun hsum ⟨i, hi⟩) ⟨j, hj⟩
        simpa [Matrix.submatrix_apply, Matrix.sum_apply, rankOne, vext, hi, hj] using this
      · rw [hzero i j (Or.inr hj)]
        simp [Matrix.sum_apply, rankOne, vext, hj]
    · rw [hzero i j (Or.inl hi)]
      simp [Matrix.sum_apply, rankOne, vext, hi]

/-- **Core Component Separation Lemma (Unified Marking of `t = min(m_K, v + w)` Columns).**
    Given a nonempty family `K` of mixed width-3 vectors `(x_j, y_j)` with vanishing cross sum
    `∑_{j ∈ K} x_j y_j* = 0` whose projected edge multigraphs `G_X, G_Y` are connected on their
    active coordinate sets `X, Y`, the projected Gram matrices `M_X = ∑ x_j x_j*` and
    `M_Y = ∑ y_j y_j*` admit pure width-3 factorizations of combined length at most `K.card`. -/
lemma separate_connected_mixed_component {ι₁ ι₂ α : Type*}
    [Fintype ι₁] [Fintype ι₂] [DecidableEq ι₁] [DecidableEq ι₂] [DecidableEq α]
    (K : Finset α) (x : α → ι₁ → 𝕜) (y : α → ι₂ → 𝕜)
    (_hK_ne : K.Nonempty)
    (hwidth : ∀ j ∈ K, (vecSupport (x j)).card + (vecSupport (y j)).card ≤ 3)
    (hx_ne : ∀ j ∈ K, (vecSupport (x j)).Nonempty)
    (hy_ne : ∀ j ∈ K, (vecSupport (y j)).Nonempty)
    (hcross : ∀ p q, ∑ j ∈ K, x j p * star (y j q) = 0)
    (X : Finset ι₁) (Y : Finset ι₂)
    (hX_def : ∀ p, p ∈ X ↔ ∃ j ∈ K, x j p ≠ 0)
    (hY_def : ∀ q, q ∈ Y ↔ ∃ j ∈ K, y j q ≠ 0)
    (K_X : Finset α) (edgeX : α → Sym2 {p // p ∈ X})
    (hKX_def : ∀ j, j ∈ K_X ↔ j ∈ K ∧ (vecSupport (x j)).card = 2)
    (hedgeX : ∀ j ∈ K_X, ∀ a b : {p // p ∈ X}, a ≠ b → x j a.1 ≠ 0 → x j b.1 ≠ 0 →
      edgeX j = s(a, b))
    (hconnX : (multisetGraph (K_X.val.map edgeX)).Connected)
    (K_Y : Finset α) (edgeY : α → Sym2 {q // q ∈ Y})
    (hKY_def : ∀ j, j ∈ K_Y ↔ j ∈ K ∧ (vecSupport (y j)).card = 2)
    (hedgeY : ∀ j ∈ K_Y, ∀ a b : {q // q ∈ Y}, a ≠ b → y j a.1 ≠ 0 → y j b.1 ≠ 0 →
      edgeY j = s(a, b))
    (hconnY : (multisetGraph (K_Y.val.map edgeY)).Connected) :
    ∃ r₁ r₂ : ℕ, r₁ + r₂ ≤ K.card ∧
      HasWidthKFactorization 3 r₁ (∑ j ∈ K, rankOne (x j)) ∧
      HasWidthKFactorization 3 r₂ (∑ j ∈ K, rankOne (y j)) := by
  classical
  let VX := {p // p ∈ X}
  let VY := {q // q ∈ Y}
  have : Nonempty VX := hconnX.nonempty
  have : Nonempty VY := hconnY.nonempty
  set v : ℕ := Fintype.card VX
  set w : ℕ := Fintype.card VY
  set mK : ℕ := K.card
  -- Step 2: Choose spanning trees T_X ⊆ K_X and T_Y ⊆ K_Y
  obtain ⟨TX, hTX_sub, hTX_card, hTX_conn⟩ := exists_spanning_tree_cols K_X edgeX hconnX
  obtain ⟨TY, hTY_sub, hTY_card, hTY_conn⟩ := exists_spanning_tree_cols K_Y edgeY hconnY
  -- K_X and K_Y are disjoint because width ≤ 3 forbids (2, 2)
  have hdisj_K : Disjoint K_X K_Y := by
    rw [Finset.disjoint_left]
    intro j hjX hjY
    have h1 := (hKX_def j).mp hjX
    have h2 := (hKY_def j).mp hjY
    have hw := hwidth j h1.1
    omega
  have hdisj_T : Disjoint TX TY := Disjoint.mono hTX_sub hTY_sub hdisj_K
  have hT_sub_K : TX ∪ TY ⊆ K := by
    refine Finset.union_subset ?_ ?_
    · exact hTX_sub.trans (fun j hj => ((hKX_def j).mp hj).1)
    · exact hTY_sub.trans (fun j hj => ((hKY_def j).mp hj).1)
  have hv_pos : 1 ≤ v := Fintype.card_pos
  have hw_pos : 1 ≤ w := Fintype.card_pos
  have hT_card : (TX ∪ TY).card = v + w - 2 := by
    have h1 : TX.card = v - 1 := hTX_card
    have h2 : TY.card = w - 1 := hTY_card
    rw [Finset.card_union_of_disjoint hdisj_T, h1, h2]
    omega
  have hT_le_mK : v + w - 2 ≤ mK := by
    rw [← hT_card]; exact Finset.card_le_card hT_sub_K
  -- Mark t = min mK (v + w) columns containing TX ∪ TY
  set t : ℕ := min mK (v + w)
  have ht_ge : (TX ∪ TY).card ≤ t := by
    rw [hT_card]
    exact le_min hT_le_mK (by omega)
  have hrem_card : t - (TX ∪ TY).card ≤ (K \ (TX ∪ TY)).card := by
    rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hT_sub_K]
    have ht_le_mK : t ≤ mK := min_le_left _ _
    omega
  obtain ⟨Extra, hExtra_sub, hExtra_card⟩ :=
    Finset.exists_subset_card_eq hrem_card
  have hExtra_disj : Disjoint (TX ∪ TY) Extra :=
    Disjoint.mono_right hExtra_sub Finset.disjoint_sdiff
  have hExtra_le_2 : Extra.card ≤ 2 := by
    rw [hExtra_card, hT_card]
    have ht_le : t ≤ v + w := min_le_right _ _
    omega
  let Marked : Finset α := (TX ∪ TY) ∪ Extra
  have hMarked_sub : Marked ⊆ K :=
    Finset.union_subset hT_sub_K (hExtra_sub.trans Finset.sdiff_subset)
  have hMarked_card : Marked.card = t := by
    rw [Finset.card_union_of_disjoint hExtra_disj, hExtra_card]
    omega
  let Unmarked : Finset α := K \ Marked
  have hUnmarked_card : Unmarked.card = mK - t := by
    rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hMarked_sub, hMarked_card]
  -- Step 3: Set aside 2-entry projections of unmarked columns
  let UX : Finset α := Unmarked ∩ K_X
  let UY : Finset α := Unmarked ∩ K_Y
  have hUX_sub : UX ⊆ K := Finset.inter_subset_left.trans Finset.sdiff_subset
  have hUY_sub : UY ⊆ K := Finset.inter_subset_left.trans Finset.sdiff_subset
  have hdisj_U : Disjoint UX UY :=
    Disjoint.mono Finset.inter_subset_right Finset.inter_subset_right hdisj_K
  have hU_card : UX.card + UY.card ≤ mK - t := by
    rw [← Finset.card_union_of_disjoint hdisj_U, ← hUnmarked_card]
    exact Finset.card_le_card (Finset.union_subset Finset.inter_subset_left Finset.inter_subset_left)
  -- Remaining matrices on VX and VY
  let xR : α → VX → 𝕜 := fun j p => x j p.1
  let yR : α → VY → 𝕜 := fun j q => y j q.1
  let RX : Matrix VX VX 𝕜 := ∑ j ∈ K \ UX, rankOne (xR j)
  let RY : Matrix VY VY 𝕜 := ∑ j ∈ K \ UY, rankOne (yR j)
  let QX : Matrix VX VX 𝕜 := ∑ j ∈ UX, rankOne (xR j)
  let QY : Matrix VY VY 𝕜 := ∑ j ∈ UY, rankOne (yR j)
  let MX_sub : Matrix VX VX 𝕜 := ∑ j ∈ K, rankOne (xR j)
  let MY_sub : Matrix VY VY 𝕜 := ∑ j ∈ K, rankOne (yR j)
  have hMX_split : MX_sub = RX + QX := (Finset.sum_sdiff hUX_sub).symm
  have hMY_split : MY_sub = RY + QY := (Finset.sum_sdiff hUY_sub).symm
  -- Auxiliary multigraphs EX on VX and EY on VY
  let SX : Finset α := TX ∪ (Extra ∩ K_X)
  let SY : Finset α := TY ∪ (Extra ∩ K_Y)
  have hEX_card : (SX.val.map edgeX).card ≤ v + 1 := by
    rw [Multiset.card_map, Finset.card_val]
    have h1 : SX.card ≤ TX.card + (Extra ∩ K_X).card := Finset.card_union_le TX (Extra ∩ K_X)
    have h2 : (Extra ∩ K_X).card ≤ Extra.card := Finset.card_le_card Finset.inter_subset_left
    have h3 : TX.card = v - 1 := hTX_card
    omega
  have hEY_card : (SY.val.map edgeY).card ≤ w + 1 := by
    rw [Multiset.card_map, Finset.card_val]
    have h1 : SY.card ≤ TY.card + (Extra ∩ K_Y).card := Finset.card_union_le TY (Extra ∩ K_Y)
    have h2 : (Extra ∩ K_Y).card ≤ Extra.card := Finset.card_le_card Finset.inter_subset_left
    have h3 : TY.card = w - 1 := hTY_card
    omega
  have hEX_conn : (multisetGraph (SX.val.map edgeX)).Connected := by
    refine SimpleGraph.Connected.mk fun a b => ?_
    refine SimpleGraph.Reachable.mono ?_ (hTX_conn a b)
    intro p q ⟨hne, hm⟩
    refine ⟨hne, ?_⟩
    rcases Multiset.mem_map.mp hm with ⟨j, hj, hje⟩
    exact Multiset.mem_map.mpr ⟨j, Finset.mem_union_left _ hj, hje⟩
  have hEY_conn : (multisetGraph (SY.val.map edgeY)).Connected := by
    refine SimpleGraph.Connected.mk fun a b => ?_
    refine SimpleGraph.Reachable.mono ?_ (hTY_conn a b)
    intro p q ⟨hne, hm⟩
    refine ⟨hne, ?_⟩
    rcases Multiset.mem_map.mp hm with ⟨j, hj, hje⟩
    exact Multiset.mem_map.mpr ⟨j, Finset.mem_union_left _ hj, hje⟩
  have hRX_supp : ∀ a b : VX, a ≠ b → RX a b ≠ 0 → s(a, b) ∈ SX.val.map edgeX := by
    intro a b hab hne
    have hex : ∃ j ∈ K \ UX, rankOne (xR j) a b ≠ 0 := by
      by_contra hall
      push Not at hall
      apply hne
      simp only [RX, Matrix.sum_apply]
      exact Finset.sum_eq_zero hall
    rcases hex with ⟨j, hj, hjne⟩
    have hjK : j ∈ K := (Finset.mem_sdiff.mp hj).1
    have hj_not_UX : j ∉ UX := (Finset.mem_sdiff.mp hj).2
    have ha_nz : x j a.1 ≠ 0 := fun h0 => hjne (by simp [rankOne, xR, h0])
    have hb_nz : x j b.1 ≠ 0 := fun h0 => hjne (by simp [rankOne, xR, h0])
    -- Since a.1 ≠ b.1 are both in vecSupport (x j), card ≥ 2, and width ≤ 3 forces card = 2
    have hcard_x : (vecSupport (x j)).card = 2 := by
      have hge2 : 2 ≤ (vecSupport (x j)).card := by
        have hsub : ({a.1, b.1} : Finset ι₁) ⊆ vecSupport (x j) := by
          intro p hp
          simp only [Finset.mem_insert, Finset.mem_singleton] at hp
          rcases hp with rfl | rfl <;> exact mem_vecSupport.mpr (by assumption)
        have hc := Finset.card_le_card hsub
        rw [Finset.card_pair (Subtype.coe_ne_coe.mpr hab)] at hc
        exact hc
      have hy_pos : 1 ≤ (vecSupport (y j)).card := Finset.Nonempty.card_pos (hy_ne j hjK)
      have hw := hwidth j hjK
      omega
    have hjKX : j ∈ K_X := (hKX_def j).mpr ⟨hjK, hcard_x⟩
    -- Since j ∈ K_X and j ∉ UX = Unmarked ∩ K_X, we have j ∈ Marked = TX ∪ TY ∪ Extra
    have hjMarked : j ∈ Marked := by
      by_contra hnotM
      exact hj_not_UX (Finset.mem_inter.mpr ⟨Finset.mem_sdiff.mpr ⟨hjK, hnotM⟩, hjKX⟩)
    have hjSX : j ∈ SX := by
      rcases Finset.mem_union.mp hjMarked with hjT | hjE
      · rcases Finset.mem_union.mp hjT with hjTX | hjTY
        · exact Finset.mem_union_left _ hjTX
        · exfalso
          exact Finset.disjoint_left.mp hdisj_K hjKX (hTY_sub hjTY)
      · exact Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨hjE, hjKX⟩)
    exact Multiset.mem_map.mpr ⟨j, hjSX, hedgeX j hjKX a b hab ha_nz hb_nz⟩
  have hRY_supp : ∀ a b : VY, a ≠ b → RY a b ≠ 0 → s(a, b) ∈ SY.val.map edgeY := by
    intro a b hab hne
    have hex : ∃ j ∈ K \ UY, rankOne (yR j) a b ≠ 0 := by
      by_contra hall
      push Not at hall
      apply hne
      simp only [RY, Matrix.sum_apply]
      exact Finset.sum_eq_zero hall
    rcases hex with ⟨j, hj, hjne⟩
    have hjK : j ∈ K := (Finset.mem_sdiff.mp hj).1
    have hj_not_UY : j ∉ UY := (Finset.mem_sdiff.mp hj).2
    have ha_nz : y j a.1 ≠ 0 := fun h0 => hjne (by simp [rankOne, yR, h0])
    have hb_nz : y j b.1 ≠ 0 := fun h0 => hjne (by simp [rankOne, yR, h0])
    have hcard_y : (vecSupport (y j)).card = 2 := by
      have hge2 : 2 ≤ (vecSupport (y j)).card := by
        have hsub : ({a.1, b.1} : Finset ι₂) ⊆ vecSupport (y j) := by
          intro q hq
          simp only [Finset.mem_insert, Finset.mem_singleton] at hq
          rcases hq with rfl | rfl <;> exact mem_vecSupport.mpr (by assumption)
        have hc := Finset.card_le_card hsub
        rw [Finset.card_pair (Subtype.coe_ne_coe.mpr hab)] at hc
        exact hc
      have hx_pos : 1 ≤ (vecSupport (x j)).card := Finset.Nonempty.card_pos (hx_ne j hjK)
      have hw := hwidth j hjK
      omega
    have hjKY : j ∈ K_Y := (hKY_def j).mpr ⟨hjK, hcard_y⟩
    have hjMarked : j ∈ Marked := by
      by_contra hnotM
      exact hj_not_UY (Finset.mem_inter.mpr ⟨Finset.mem_sdiff.mpr ⟨hjK, hnotM⟩, hjKY⟩)
    have hjSY : j ∈ SY := by
      rcases Finset.mem_union.mp hjMarked with hjT | hjE
      · rcases Finset.mem_union.mp hjT with hjTX | hjTY
        · exfalso
          exact Finset.disjoint_left.mp hdisj_K (hTX_sub hjTX) hjKY
        · exact Finset.mem_union_left _ hjTY
      · exact Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨hjE, hjKY⟩)
    exact Multiset.mem_map.mpr ⟨j, hjSY, hedgeY j hjKY a b hab ha_nz hb_nz⟩
  -- Apply Lemma 1 to RX and RY
  have hRX_PSD : IsPSD RX := isPSD_sum _ _ fun j _ => isPSD_rankOne (xR j)
  have hRY_PSD : IsPSD RY := isPSD_sum _ _ fun j _ => isPSD_rankOne (yR j)
  have hRX_fact : HasWidthKFactorization 3 RX.rank RX :=
    sparse_elimination_lemma v RX (SX.val.map edgeX) rfl hRX_PSD hEX_conn hEX_card hRX_supp
  have hRY_fact : HasWidthKFactorization 3 RY.rank RY :=
    sparse_elimination_lemma w RY (SY.val.map edgeY) rfl hRY_PSD hEY_conn hEY_card hRY_supp
  -- Rank bound: RX.rank + RY.rank ≤ rank D ≤ min mK (v + w) = t
  let R_blk : Matrix (VX ⊕ VY) (VX ⊕ VY) 𝕜 := Matrix.fromBlocks RX 0 0 RY
  let Q_blk : Matrix (VX ⊕ VY) (VX ⊕ VY) 𝕜 := Matrix.fromBlocks QX 0 0 QY
  let D_blk : Matrix (VX ⊕ VY) (VX ⊕ VY) 𝕜 := Matrix.fromBlocks MX_sub 0 0 MY_sub
  have hD_eq_add : D_blk = R_blk + Q_blk := by
    simp [D_blk, R_blk, Q_blk, Matrix.fromBlocks_add, hMX_split, hMY_split]
  have hR_blk_PSD : IsPSD R_blk := by
    refine ⟨?_, fun z => ?_⟩
    · ext a b; cases a <;> cases b <;>
        simp [R_blk, Matrix.conjTranspose_apply, Matrix.fromBlocks]
      · exact congr_fun (congr_fun hRX_PSD.1 _) _
      · exact congr_fun (congr_fun hRY_PSD.1 _) _
    · have hq : star z ⬝ᵥ R_blk.mulVec z =
          star (z ∘ Sum.inl) ⬝ᵥ RX.mulVec (z ∘ Sum.inl) +
          star (z ∘ Sum.inr) ⬝ᵥ RY.mulVec (z ∘ Sum.inr) := by
        simp [dotProduct, Matrix.mulVec, Fintype.sum_sum_type, R_blk]
      rw [hq, map_add]
      exact add_nonneg (hRX_PSD.2 _) (hRY_PSD.2 _)
  have hQX_PSD : IsPSD QX := isPSD_sum _ _ fun j _ => isPSD_rankOne (xR j)
  have hQY_PSD : IsPSD QY := isPSD_sum _ _ fun j _ => isPSD_rankOne (yR j)
  have hQ_blk_PSD : IsPSD Q_blk := by
    refine ⟨?_, fun z => ?_⟩
    · ext a b; cases a <;> cases b <;>
        simp [Q_blk, Matrix.conjTranspose_apply, Matrix.fromBlocks]
      · exact congr_fun (congr_fun hQX_PSD.1 _) _
      · exact congr_fun (congr_fun hQY_PSD.1 _) _
    · have hq : star z ⬝ᵥ Q_blk.mulVec z =
          star (z ∘ Sum.inl) ⬝ᵥ QX.mulVec (z ∘ Sum.inl) +
          star (z ∘ Sum.inr) ⬝ᵥ QY.mulVec (z ∘ Sum.inr) := by
        simp [dotProduct, Matrix.mulVec, Fintype.sum_sum_type, Q_blk]
      rw [hq, map_add]
      exact add_nonneg (hQX_PSD.2 _) (hQY_PSD.2 _)
  have hD_fact_mK : D_blk.rank ≤ mK := by
    -- D_blk = ∑ j ∈ K, rankOne (Sum.elim (xR j) (yR j)) because cross sum vanishes!
    let eK : Fin mK ≃ {j // j ∈ K} := (Fintype.equivFinOfCardEq (Fintype.card_coe K)).symm
    have hD_sum : D_blk = ∑ i : Fin mK, rankOne (Sum.elim (xR (eK i).1) (yR (eK i).1)) := by
      ext a b
      rw [Matrix.sum_apply]
      have hreidx : ∑ i : Fin mK, rankOne (Sum.elim (xR (eK i).1) (yR (eK i).1)) a b =
          ∑ j ∈ K, rankOne (Sum.elim (xR j) (yR j)) a b := by
        rw [Equiv.sum_comp eK (fun j : {j // j ∈ K} => rankOne (Sum.elim (xR j.1) (yR j.1)) a b)]
        exact Finset.sum_coe_sort K (fun j => rankOne (Sum.elim (xR j) (yR j)) a b)
      rw [hreidx]
      cases a with
      | inl p =>
        cases b with
        | inl p' => simp [D_blk, MX_sub, Matrix.sum_apply, rankOne]
        | inr q' =>
          simp only [D_blk, Matrix.fromBlocks_apply₁₂, Matrix.zero_apply, rankOne_apply,
            Sum.elim_inl, Sum.elim_inr, xR, yR]
          exact (hcross p.1 q'.1).symm
      | inr q =>
        cases b with
        | inl p' =>
          simp only [D_blk, Matrix.fromBlocks_apply₂₁, Matrix.zero_apply, rankOne_apply,
            Sum.elim_inl, Sum.elim_inr, xR, yR]
          have hst := congr_arg star (hcross p'.1 q.1)
          simp only [star_sum, star_mul, star_star, star_zero] at hst
          exact hst.symm
        | inr q' => simp [D_blk, MY_sub, Matrix.sum_apply, rankOne]
    -- Use rank_le_of_hasWidthKFactorization with large width (v + w)
    have hD_wf : HasWidthKFactorization (v + w) mK D_blk := by
      refine ⟨fun i => Sum.elim (xR (eK i).1) (yR (eK i).1), fun i => ?_, hD_sum⟩
      calc
        (vecSupport _).card ≤ Fintype.card (VX ⊕ VY) := Finset.card_le_univ _
        _ = v + w := Fintype.card_sum
    exact rank_le_of_hasWidthKFactorization hD_wf
  have hD_le_vw : D_blk.rank ≤ v + w := by
    have := Matrix.rank_le_card_height D_blk
    rwa [Fintype.card_sum] at this
  have hrank_sum_le_t : RX.rank + RY.rank ≤ t := by
    calc
      RX.rank + RY.rank = R_blk.rank := (rank_fromBlocks_zero RX RY).symm
      _ ≤ (R_blk + Q_blk).rank := rank_le_of_add_isPSD hR_blk_PSD hQ_blk_PSD
      _ = D_blk.rank := by rw [← hD_eq_add]
      _ ≤ min mK (v + w) := le_min hD_fact_mK hD_le_vw
  -- Build factorizations for QX (length UX.card) and QY (length UY.card)
  have hQX_fact : HasWidthKFactorization 3 UX.card QX := by
    let eUX : Fin UX.card ≃ {j // j ∈ UX} := (Fintype.equivFinOfCardEq (Fintype.card_coe UX)).symm
    refine ⟨fun i => xR (eUX i).1, fun i => ?_, ?_⟩
    · have hjKX : (eUX i).1 ∈ K_X := (Finset.mem_inter.mp (eUX i).2).2
      have hcard2 : (vecSupport (x (eUX i).1)).card = 2 := ((hKX_def _).mp hjKX).2
      exact (card_vecSupport_restrict_le X _).trans (by omega)
    · dsimp only [QX]
      rw [Equiv.sum_comp eUX (fun j : {j // j ∈ UX} => rankOne (xR j.1)),
        Finset.sum_coe_sort UX (fun j => rankOne (xR j))]
  have hQY_fact : HasWidthKFactorization 3 UY.card QY := by
    let eUY : Fin UY.card ≃ {j // j ∈ UY} := (Fintype.equivFinOfCardEq (Fintype.card_coe UY)).symm
    refine ⟨fun i => yR (eUY i).1, fun i => ?_, ?_⟩
    · have hjKY : (eUY i).1 ∈ K_Y := (Finset.mem_inter.mp (eUY i).2).2
      have hcard2 : (vecSupport (y (eUY i).1)).card = 2 := ((hKY_def _).mp hjKY).2
      exact (card_vecSupport_restrict_le Y _).trans (by omega)
    · dsimp only [QY]
      rw [Equiv.sum_comp eUY (fun j : {j // j ∈ UY} => rankOne (yR j.1)),
        Finset.sum_coe_sort UY (fun j => rankOne (yR j))]
  have hMX_sub_fact : HasWidthKFactorization 3 (RX.rank + UX.card) MX_sub := by
    rw [hMX_split]; exact hasWidthKFactorization_add hRX_fact hQX_fact
  have hMY_sub_fact : HasWidthKFactorization 3 (RY.rank + UY.card) MY_sub := by
    rw [hMY_split]; exact hasWidthKFactorization_add hRY_fact hQY_fact
  -- Lift MX_sub and MY_sub back to ι₁ and ι₂
  have hMX_zero : ∀ p p', (p ∉ X ∨ p' ∉ X) → (∑ j ∈ K, rankOne (x j)) p p' = 0 := by
    intro p p' hnot
    rw [Matrix.sum_apply]
    refine Finset.sum_eq_zero fun j hj => ?_
    rcases hnot with hp | hp'
    · have h0 : x j p = 0 := by
        by_contra hnz; exact hp ((hX_def p).mpr ⟨j, hj, hnz⟩)
      simp [rankOne, h0]
    · have h0 : x j p' = 0 := by
        by_contra hnz; exact hp' ((hX_def p').mpr ⟨j, hj, hnz⟩)
      simp [rankOne, h0]
  have hMY_zero : ∀ q q', (q ∉ Y ∨ q' ∉ Y) → (∑ j ∈ K, rankOne (y j)) q q' = 0 := by
    intro q q' hnot
    rw [Matrix.sum_apply]
    refine Finset.sum_eq_zero fun j hj => ?_
    rcases hnot with hq | hq'
    · have h0 : y j q = 0 := by
        by_contra hnz; exact hq ((hY_def q).mpr ⟨j, hj, hnz⟩)
      simp [rankOne, h0]
    · have h0 : y j q' = 0 := by
        by_contra hnz; exact hq' ((hY_def q').mpr ⟨j, hj, hnz⟩)
      simp [rankOne, h0]
  have hMX_sub_eq : (∑ j ∈ K, rankOne (x j)).submatrix (Subtype.val : VX → ι₁) Subtype.val = MX_sub := by
    ext a b; simp [MX_sub, Matrix.submatrix_apply, Matrix.sum_apply, rankOne, xR]
  have hMY_sub_eq : (∑ j ∈ K, rankOne (y j)).submatrix (Subtype.val : VY → ι₂) Subtype.val = MY_sub := by
    ext a b; simp [MY_sub, Matrix.submatrix_apply, Matrix.sum_apply, rankOne, yR]
  refine ⟨RX.rank + UX.card, RY.rank + UY.card, ?_, ?_, ?_⟩
  · have ht_le_mK : t ≤ mK := min_le_left _ _
    omega
  · exact lift_width3_factorization_subtype X hMX_zero (hMX_sub_eq.symm ▸ hMX_sub_fact)
  · exact lift_width3_factorization_subtype Y hMY_zero (hMY_sub_eq.symm ▸ hMY_sub_fact)

/-! ### Step 1: Cross-Position Graph `H` & Main Separation Theorem -/

/-- **Main Constructive Separation Theorem.**
    Any width-3 factorization of `B ⊕ C` of length `m` over `𝕜 ∈ {ℝ, ℂ}` can be separated
    into pure width-3 factorizations of `B` and `C` of total length at most `m`. -/
theorem exists_separated_width3_factorization {ι₁ ι₂ : Type*}
    [Fintype ι₁] [Fintype ι₂] [DecidableEq ι₁] [DecidableEq ι₂]
    {B : Matrix ι₁ ι₁ 𝕜} {C : Matrix ι₂ ι₂ 𝕜} {m : ℕ}
    (h : HasWidthKFactorization 3 m (Matrix.fromBlocks B 0 0 C)) :
    ∃ m₁ m₂ : ℕ, m₁ + m₂ ≤ m ∧
      HasWidthKFactorization 3 m₁ B ∧
      HasWidthKFactorization 3 m₂ C := by
  classical
  rcases h with ⟨v, hv_supp, hsum⟩
  let x : Fin m → ι₁ → 𝕜 := fun j i => v j (Sum.inl i)
  let y : Fin m → ι₂ → 𝕜 := fun j i => v j (Sum.inr i)
  have hwidth_split : ∀ j : Fin m, (vecSupport (x j)).card + (vecSupport (y j)).card ≤ 3 := by
    intro j
    have heq : (vecSupport (v j)).card = (vecSupport (x j)).card + (vecSupport (y j)).card := by
      have h1 : vecSupport (v j) =
          (vecSupport (x j)).map ⟨Sum.inl, Sum.inl_injective⟩ ∪
          (vecSupport (y j)).map ⟨Sum.inr, Sum.inr_injective⟩ := by
        ext z
        cases z with
        | inl a => simp [x]
        | inr b => simp [y]
      have hdisj : Disjoint ((vecSupport (x j)).map ⟨Sum.inl, Sum.inl_injective⟩)
          ((vecSupport (y j)).map ⟨Sum.inr, Sum.inr_injective⟩) := by
        rw [Finset.disjoint_left]
        intro z hz1 hz2
        rcases Finset.mem_map.mp hz1 with ⟨a, _, rfl⟩
        rcases Finset.mem_map.mp hz2 with ⟨b, _, h⟩
        cases h
      rw [h1, Finset.card_union_of_disjoint hdisj, Finset.card_map, Finset.card_map]
    have := hv_supp j
    omega
  -- Partition Fin m into pure-left (P1), pure-right (P2), zero, and mixed (J)
  let P1 : Finset (Fin m) := Finset.univ.filter fun j => (vecSupport (x j)).Nonempty ∧ vecSupport (y j) = ∅
  let P2 : Finset (Fin m) := Finset.univ.filter fun j => vecSupport (x j) = ∅ ∧ (vecSupport (y j)).Nonempty
  let J : Finset (Fin m) := Finset.univ.filter fun j => (vecSupport (x j)).Nonempty ∧ (vecSupport (y j)).Nonempty
  have hdisj_P1_P2 : Disjoint P1 P2 := by
    rw [Finset.disjoint_left]; intro j h1 h2
    simp only [P1, P2, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
    exact h1.1.ne_empty h2.1
  have hdisj_P12_J : Disjoint (P1 ∪ P2) J := by
    rw [Finset.disjoint_left]; intro j h12 hJ
    simp only [P1, P2, J, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and] at h12 hJ
    rcases h12 with ⟨_, hy0⟩ | ⟨hx0, _⟩
    · exact hJ.2.ne_empty hy0
    · exact hJ.1.ne_empty hx0
  have hcard_part : P1.card + P2.card + J.card ≤ m := by
    rw [← Finset.card_union_of_disjoint hdisj_P1_P2, ← Finset.card_union_of_disjoint hdisj_P12_J]
    simpa using Finset.card_le_univ ((P1 ∪ P2) ∪ J)
  -- Block equations for B, C, and vanishing cross sum on J
  have hB_eq : B = ∑ j ∈ P1, rankOne (x j) + ∑ j ∈ J, rankOne (x j) := by
    have htot : B = ∑ j : Fin m, rankOne (x j) := by
      ext i i'
      have := congr_fun (congr_fun hsum (Sum.inl i)) (Sum.inl i')
      simpa [Matrix.fromBlocks, Matrix.sum_apply, rankOne, x] using this
    rw [htot, ← Finset.sum_union (Disjoint.mono_left Finset.subset_union_left hdisj_P12_J)]
    symm
    refine Finset.sum_subset (Finset.subset_univ _) fun j _ hj_not => ?_
    have hx_empty : vecSupport (x j) = ∅ := by
      by_contra hne
      have hxne : (vecSupport (x j)).Nonempty := Finset.nonempty_iff_ne_empty.mpr hne
      by_cases hy0 : vecSupport (y j) = ∅
      · exact hj_not (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxne, hy0⟩))
      · exact hj_not (Finset.mem_union_right _ (Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, hxne, Finset.nonempty_iff_ne_empty.mpr hy0⟩))
    ext i i'
    have h0 : x j i = 0 := by
      by_contra hnz; have : i ∈ vecSupport (x j) := mem_vecSupport.mpr hnz
      rw [hx_empty] at this; exact Finset.notMem_empty _ this
    simp [rankOne, h0]
  have hC_eq : C = ∑ j ∈ P2, rankOne (y j) + ∑ j ∈ J, rankOne (y j) := by
    have htot : C = ∑ j : Fin m, rankOne (y j) := by
      ext i i'
      have := congr_fun (congr_fun hsum (Sum.inr i)) (Sum.inr i')
      simpa [Matrix.fromBlocks, Matrix.sum_apply, rankOne, y] using this
    rw [htot, ← Finset.sum_union (Disjoint.mono_left Finset.subset_union_right hdisj_P12_J)]
    symm
    refine Finset.sum_subset (Finset.subset_univ _) fun j _ hj_not => ?_
    have hy_empty : vecSupport (y j) = ∅ := by
      by_contra hne
      have hyne : (vecSupport (y j)).Nonempty := Finset.nonempty_iff_ne_empty.mpr hne
      by_cases hx0 : vecSupport (x j) = ∅
      · exact hj_not (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx0, hyne⟩))
      · exact hj_not (Finset.mem_union_right _ (Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, Finset.nonempty_iff_ne_empty.mpr hx0, hyne⟩))
    ext i i'
    have h0 : y j i = 0 := by
      by_contra hnz; have : i ∈ vecSupport (y j) := mem_vecSupport.mpr hnz
      rw [hy_empty] at this; exact Finset.notMem_empty _ this
    simp [rankOne, h0]
  have hcross_J : ∀ p q, ∑ j ∈ J, x j p * star (y j q) = 0 := by
    intro p q
    have h0 : (∑ j : Fin m, x j p * star (y j q)) = 0 := by
      have := congr_fun (congr_fun hsum (Sum.inl p)) (Sum.inr q)
      simpa [Matrix.fromBlocks, Matrix.sum_apply, rankOne, x, y] using this.symm
    rw [← h0]
    refine Finset.sum_subset (Finset.subset_univ _) fun j _ hj_not => ?_
    by_cases hxp : x j p = 0
    · simp [hxp]
    · by_cases hyq : y j q = 0
      · simp [hyq]
      · exfalso
        exact hj_not (Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, ⟨p, mem_vecSupport.mpr hxp⟩, ⟨q, mem_vecSupport.mpr hyq⟩⟩)
  -- Factorizations for pure columns P1 and P2
  have hP1_fact : HasWidthKFactorization 3 P1.card (∑ j ∈ P1, rankOne (x j)) := by
    let eP1 : Fin P1.card ≃ {j // j ∈ P1} := (Fintype.equivFinOfCardEq (Fintype.card_coe P1)).symm
    refine ⟨fun i => x (eP1 i).1, fun i => by dsimp only; have := hwidth_split (eP1 i).1; omega, ?_⟩
    rw [Equiv.sum_comp eP1 (fun j : {j // j ∈ P1} => rankOne (x j.1)), Finset.sum_coe_sort P1 (fun j => rankOne (x j))]
  have hP2_fact : HasWidthKFactorization 3 P2.card (∑ j ∈ P2, rankOne (y j)) := by
    let eP2 : Fin P2.card ≃ {j // j ∈ P2} := (Fintype.equivFinOfCardEq (Fintype.card_coe P2)).symm
    refine ⟨fun i => y (eP2 i).1, fun i => by dsimp only; have := hwidth_split (eP2 i).1; omega, ?_⟩
    rw [Equiv.sum_comp eP2 (fun j : {j // j ∈ P2} => rankOne (y j.1)), Finset.sum_coe_sort P2 (fun j => rankOne (y j))]
  -- Now separate the mixed columns J via connected components of cross-position graph H
  suffices hJ_sep : ∃ r₁ r₂ : ℕ, r₁ + r₂ ≤ J.card ∧
      HasWidthKFactorization 3 r₁ (∑ j ∈ J, rankOne (x j)) ∧
      HasWidthKFactorization 3 r₂ (∑ j ∈ J, rankOne (y j)) by
    rcases hJ_sep with ⟨r₁, r₂, hr_le, hr₁, hr₂⟩
    refine ⟨P1.card + r₁, P2.card + r₂, by omega, ?_, ?_⟩
    · rw [hB_eq]; exact hasWidthKFactorization_add hP1_fact hr₁
    · rw [hC_eq]; exact hasWidthKFactorization_add hP2_fact hr₂
  -- Active cross-block positions
  let Pos := {pq : ι₁ × ι₂ // ∃ j ∈ J, x j pq.1 ≠ 0 ∧ y j pq.2 ≠ 0}
  -- Cross-position graph H on Pos
  let H : SimpleGraph Pos :=
    { Adj := fun a b => a ≠ b ∧ ∃ j ∈ J,
        x j a.1.1 ≠ 0 ∧ y j a.1.2 ≠ 0 ∧ x j b.1.1 ≠ 0 ∧ y j b.1.2 ≠ 0
      symm := ⟨fun a b ⟨hne, j, hj, ha1, ha2, hb1, hb2⟩ => ⟨hne.symm, j, hj, hb1, hb2, ha1, ha2⟩⟩
      loopless := ⟨fun _ ⟨hne, _⟩ => hne rfl⟩ }
  -- Every column j ∈ J has a well-defined connected component compOf j in H.ConnectedComponent
  have hj_pos_exists : ∀ j : {j // j ∈ J}, ∃ a : Pos, x j.1 a.1.1 ≠ 0 ∧ y j.1 a.1.2 ≠ 0 := by
    intro ⟨j, hj⟩
    have hmem := (Finset.mem_filter.mp hj).2
    rcases hmem.1 with ⟨p, hp⟩
    rcases hmem.2 with ⟨q, hq⟩
    exact ⟨⟨(p, q), j, hj, mem_vecSupport.mp hp, mem_vecSupport.mp hq⟩,
      mem_vecSupport.mp hp, mem_vecSupport.mp hq⟩
  let compOf : {j // j ∈ J} → H.ConnectedComponent := fun j =>
    H.connectedComponentMk (hj_pos_exists j).choose
  -- All cross-positions touched by column j lie in the SAME connected component compOf j
  have hj_comp_unique : ∀ (j : {j // j ∈ J}) (a : Pos),
      x j.1 a.1.1 ≠ 0 → y j.1 a.1.2 ≠ 0 → H.connectedComponentMk a = compOf j := by
    intro j a ha1 ha2
    set a₀ : Pos := (hj_pos_exists j).choose
    have ha₀ := (hj_pos_exists j).choose_spec
    by_cases heq : a = a₀
    · rw [heq]
    · exact SimpleGraph.ConnectedComponent.eq.mpr
        (SimpleGraph.Adj.reachable ⟨heq, j.1, j.2, ha1, ha2, ha₀.1, ha₀.2⟩)
  -- For each component c ∈ H.ConnectedComponent, define the column subset K(c) ⊆ J
  let K_of : H.ConnectedComponent → Finset (Fin m) := fun c =>
    J.filter fun j => ∃ hj : j ∈ J, compOf ⟨j, hj⟩ = c
  -- Partition property: J is the disjoint union of K_of c over all c ∈ Finset.univ
  have hK_disj : Set.PairwiseDisjoint (↑(Finset.univ : Finset H.ConnectedComponent)) K_of := by
    intro c₁ _ c₂ _ hne
    change Disjoint (K_of c₁) (K_of c₂)
    rw [Finset.disjoint_left]
    intro j hj₁ hj₂
    rcases (Finset.mem_filter.mp hj₁).2 with ⟨hj, hc₁⟩
    rcases (Finset.mem_filter.mp hj₂).2 with ⟨_, hc₂⟩
    exact hne (hc₁.symm.trans hc₂)
  have hK_union : (Finset.univ : Finset H.ConnectedComponent).biUnion K_of = J := by
    ext j
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, K_of, Finset.mem_filter]
    constructor
    · rintro ⟨_, hj, _⟩; exact hj
    · intro hj; exact ⟨compOf ⟨j, hj⟩, hj, hj, rfl⟩
  -- For each nonempty component K = K_of c, apply separate_connected_mixed_component
  have hcomp_sep : ∀ c : H.ConnectedComponent,
      ∃ r₁ r₂ : ℕ, r₁ + r₂ ≤ (K_of c).card ∧
        HasWidthKFactorization 3 r₁ (∑ j ∈ K_of c, rankOne (x j)) ∧
        HasWidthKFactorization 3 r₂ (∑ j ∈ K_of c, rankOne (y j)) := by
    intro c
    by_cases hne : (K_of c).Nonempty
    · set K := K_of c
      have hK_sub_J : K ⊆ J := Finset.filter_subset _ _
      -- 1. Zero cross sum within K
      have hK_cross : ∀ p q, ∑ j ∈ K, x j p * star (y j q) = 0 := by
        intro p q
        by_cases hact : ∃ j ∈ J, x j p ≠ 0 ∧ y j q ≠ 0
        · let a : Pos := ⟨(p, q), hact⟩
          by_cases hac : H.connectedComponentMk a = c
          · -- Every j ∈ J touching (p, q) belongs to K
            rw [← hcross_J p q]
            refine Finset.sum_subset hK_sub_J fun j hjJ hj_not_K => ?_
            by_cases hxp : x j p = 0
            · simp [hxp]
            · by_cases hyq : y j q = 0
              · simp [hyq]
              · exfalso
                have hc_eq : compOf ⟨j, hjJ⟩ = c := (hj_comp_unique ⟨j, hjJ⟩ a hxp hyq).symm.trans hac
                exact hj_not_K (Finset.mem_filter.mpr ⟨hjJ, hjJ, hc_eq⟩)
          · -- No j ∈ K touches (p, q)
            refine Finset.sum_eq_zero fun j hjK => ?_
            have hjJ : j ∈ J := hK_sub_J hjK
            rcases (Finset.mem_filter.mp hjK).2 with ⟨_, hcj⟩
            by_cases hxp : x j p = 0
            · simp [hxp]
            · by_cases hyq : y j q = 0
              · simp [hyq]
              · exfalso
                exact hac ((hj_comp_unique ⟨j, hjJ⟩ a hxp hyq).trans hcj)
        · push Not at hact
          refine Finset.sum_eq_zero fun j hjK => ?_
          by_cases hxp : x j p = 0
          · simp [hxp]
          · simp [hact j (hK_sub_J hjK) hxp]
      -- 2. Active coordinate sets X, Y
      let X : Finset ι₁ := Finset.univ.filter fun p => ∃ j ∈ K, x j p ≠ 0
      let Y : Finset ι₂ := Finset.univ.filter fun q => ∃ j ∈ K, y j q ≠ 0
      have hX_def : ∀ p, p ∈ X ↔ ∃ j ∈ K, x j p ≠ 0 := fun p => by simp [X]
      have hY_def : ∀ q, q ∈ Y ↔ ∃ j ∈ K, y j q ≠ 0 := fun q => by simp [Y]
      let K_X : Finset (Fin m) := K.filter fun j => (vecSupport (x j)).card = 2
      let K_Y : Finset (Fin m) := K.filter fun j => (vecSupport (y j)).card = 2
      -- Define edgeX j and edgeY j cleanly via Classical.choose on card = 2
      have hX_pair : ∀ j ∈ K_X, ∃ a b : {p // p ∈ X}, a ≠ b ∧
          vecSupport (x j) = {a.1, b.1} := by
        intro j hj
        have hjK : j ∈ K := (Finset.mem_filter.mp hj).1
        have hcard2 : (vecSupport (x j)).card = 2 := (Finset.mem_filter.mp hj).2
        rcases Finset.card_eq_two.mp hcard2 with ⟨p₁, p₂, hne12, hset⟩
        have hp₁ : p₁ ∈ X := (hX_def p₁).mpr ⟨j, hjK, mem_vecSupport.mp (by rw [hset]; simp)⟩
        have hp₂ : p₂ ∈ X := (hX_def p₂).mpr ⟨j, hjK, mem_vecSupport.mp (by rw [hset]; simp)⟩
        exact ⟨⟨p₁, hp₁⟩, ⟨p₂, hp₂⟩, fun h => hne12 (congr_arg Subtype.val h), hset⟩
      have hY_pair : ∀ j ∈ K_Y, ∃ a b : {q // q ∈ Y}, a ≠ b ∧
          vecSupport (y j) = {a.1, b.1} := by
        intro j hj
        have hjK : j ∈ K := (Finset.mem_filter.mp hj).1
        have hcard2 : (vecSupport (y j)).card = 2 := (Finset.mem_filter.mp hj).2
        rcases Finset.card_eq_two.mp hcard2 with ⟨q₁, q₂, hne12, hset⟩
        have hq₁ : q₁ ∈ Y := (hY_def q₁).mpr ⟨j, hjK, mem_vecSupport.mp (by rw [hset]; simp)⟩
        have hq₂ : q₂ ∈ Y := (hY_def q₂).mpr ⟨j, hjK, mem_vecSupport.mp (by rw [hset]; simp)⟩
        exact ⟨⟨q₁, hq₁⟩, ⟨q₂, hq₂⟩, fun h => hne12 (congr_arg Subtype.val h), hset⟩
      have hX_nonempty : Nonempty {p // p ∈ X} := by
        rcases hne with ⟨j, hjK⟩
        rcases (Finset.mem_filter.mp (hK_sub_J hjK)).2.1 with ⟨p, hp⟩
        exact ⟨⟨p, (hX_def p).mpr ⟨j, hjK, mem_vecSupport.mp hp⟩⟩⟩
      have hY_nonempty : Nonempty {q // q ∈ Y} := by
        rcases hne with ⟨j, hjK⟩
        rcases (Finset.mem_filter.mp (hK_sub_J hjK)).2.2 with ⟨q, hq⟩
        exact ⟨⟨q, (hY_def q).mpr ⟨j, hjK, mem_vecSupport.mp hq⟩⟩⟩
      let edgeX : Fin m → Sym2 {p // p ∈ X} := fun j =>
        if hj : j ∈ K_X then
          s((hX_pair j hj).choose, (hX_pair j hj).choose_spec.choose)
        else s(hX_nonempty.some, hX_nonempty.some)
      let edgeY : Fin m → Sym2 {q // q ∈ Y} := fun j =>
        if hj : j ∈ K_Y then
          s((hY_pair j hj).choose, (hY_pair j hj).choose_spec.choose)
        else s(hY_nonempty.some, hY_nonempty.some)
      have hedgeX : ∀ j ∈ K_X, ∀ a b : {p // p ∈ X}, a ≠ b → x j a.1 ≠ 0 → x j b.1 ≠ 0 →
          edgeX j = s(a, b) := by
        intro j hj a b hab ha hb
        dsimp only [edgeX]
        simp only [hj, ↓reduceDIte]
        set p₁ := (hX_pair j hj).choose
        set p₂ := (hX_pair j hj).choose_spec.choose
        have hp := (hX_pair j hj).choose_spec.choose_spec
        have ha_mem : a.1 ∈ ({p₁.1, p₂.1} : Finset ι₁) := hp.2 ▸ mem_vecSupport.mpr ha
        have hb_mem : b.1 ∈ ({p₁.1, p₂.1} : Finset ι₁) := hp.2 ▸ mem_vecSupport.mpr hb
        simp only [Finset.mem_insert, Finset.mem_singleton] at ha_mem hb_mem
        rcases ha_mem with ha1 | ha2 <;> rcases hb_mem with hb1 | hb2
        · exact absurd (Subtype.ext (ha1.trans hb1.symm)) hab
        · congr 1 <;> exact Subtype.ext (by symm; assumption)
        · rw [Sym2.eq_swap]; congr 1 <;> exact Subtype.ext (by symm; assumption)
        · exact absurd (Subtype.ext (ha2.trans hb2.symm)) hab
      have hedgeY : ∀ j ∈ K_Y, ∀ a b : {q // q ∈ Y}, a ≠ b → y j a.1 ≠ 0 → y j b.1 ≠ 0 →
          edgeY j = s(a, b) := by
        intro j hj a b hab ha hb
        dsimp only [edgeY]
        simp only [hj, ↓reduceDIte]
        set q₁ := (hY_pair j hj).choose
        set q₂ := (hY_pair j hj).choose_spec.choose
        have hq := (hY_pair j hj).choose_spec.choose_spec
        have ha_mem : a.1 ∈ ({q₁.1, q₂.1} : Finset ι₂) := hq.2 ▸ mem_vecSupport.mpr ha
        have hb_mem : b.1 ∈ ({q₁.1, q₂.1} : Finset ι₂) := hq.2 ▸ mem_vecSupport.mpr hb
        simp only [Finset.mem_insert, Finset.mem_singleton] at ha_mem hb_mem
        rcases ha_mem with ha1 | ha2 <;> rcases hb_mem with hb1 | hb2
        · exact absurd (Subtype.ext (ha1.trans hb1.symm)) hab
        · congr 1 <;> exact Subtype.ext (by symm; assumption)
        · rw [Sym2.eq_swap]; congr 1 <;> exact Subtype.ext (by symm; assumption)
        · exact absurd (Subtype.ext (ha2.trans hb2.symm)) hab
      -- 3. Project walks in H onto X and Y to prove G_X and G_Y are connected!
      have hconnX : (multisetGraph (K_X.val.map edgeX)).Connected := by
        have : Nonempty {p // p ∈ X} := hX_nonempty
        refine SimpleGraph.Connected.mk fun a b => ?_
        -- Pick positions posA, posB in component c with first coords a.1, b.1
        rcases (hX_def a.1).mp a.2 with ⟨ja, hjaK, hja_nz⟩
        rcases (Finset.mem_filter.mp (hK_sub_J hjaK)).2.2 with ⟨qa, hqa⟩
        let posA : Pos := ⟨(a.1, qa), ja, hK_sub_J hjaK, hja_nz, mem_vecSupport.mp hqa⟩
        rcases (hX_def b.1).mp b.2 with ⟨jb, hjbK, hjb_nz⟩
        rcases (Finset.mem_filter.mp (hK_sub_J hjbK)).2.2 with ⟨qb, hqb⟩
        let posB : Pos := ⟨(b.1, qb), jb, hK_sub_J hjbK, hjb_nz, mem_vecSupport.mp hqb⟩
        have hcompA : H.connectedComponentMk posA = c :=
          (hj_comp_unique ⟨ja, hK_sub_J hjaK⟩ posA hja_nz (mem_vecSupport.mp hqa)).trans
            (Finset.mem_filter.mp hjaK).2.choose_spec
        have hcompB : H.connectedComponentMk posB = c :=
          (hj_comp_unique ⟨jb, hK_sub_J hjbK⟩ posB hjb_nz (mem_vecSupport.mp hqb)).trans
            (Finset.mem_filter.mp hjbK).2.choose_spec
        have hreachH : H.Reachable posA posB :=
          SimpleGraph.ConnectedComponent.eq.mp (hcompA.trans hcompB.symm)
        obtain ⟨walk⟩ := hreachH
        -- Project walk onto first coordinate!
        suffices hproj : ∀ {u v : Pos} (w : H.Walk u v),
            H.connectedComponentMk u = c →
            ∀ (hu : u.1.1 ∈ X) (hv : v.1.1 ∈ X),
            (multisetGraph (K_X.val.map edgeX)).Reachable ⟨u.1.1, hu⟩ ⟨v.1.1, hv⟩ from
          hproj walk hcompA a.2 b.2
        intro u v walk
        induction walk with
        | nil => intro _ hu hv; exact SimpleGraph.Reachable.refl _
        | @cons u₁ u₂ u₃ hadj rest ihw =>
          intro hcu₁ hu₁ hu₃
          rcases hadj with ⟨_, j, hjJ, hu1x, hu1y, hu2x, hu2y⟩
          have hjK : j ∈ K := by
            have hc_j : compOf ⟨j, hjJ⟩ = c := (hj_comp_unique ⟨j, hjJ⟩ u₁ hu1x hu1y).symm.trans hcu₁
            exact Finset.mem_filter.mpr ⟨hjJ, hjJ, hc_j⟩
          have hu₂ : u₂.1.1 ∈ X := (hX_def u₂.1.1).mpr ⟨j, hjK, hu2x⟩
          have hcu₂ : H.connectedComponentMk u₂ = c :=
            (hj_comp_unique ⟨j, hjJ⟩ u₂ hu2x hu2y).trans (Finset.mem_filter.mp hjK).2.choose_spec
          have htail := ihw hcu₂ hu₂ hu₃
          by_cases heq12 : u₁.1.1 = u₂.1.1
          · have hsubeq : (⟨u₁.1.1, hu₁⟩ : {p // p ∈ X}) = ⟨u₂.1.1, hu₂⟩ := Subtype.ext heq12
            rwa [hsubeq]
          · have hcard2 : (vecSupport (x j)).card = 2 := by
              have hge2 : 2 ≤ (vecSupport (x j)).card := by
                have hsub : ({u₁.1.1, u₂.1.1} : Finset ι₁) ⊆ vecSupport (x j) := by
                  intro p hp; simp only [Finset.mem_insert, Finset.mem_singleton] at hp
                  rcases hp with rfl | rfl <;> exact mem_vecSupport.mpr (by assumption)
                have hc := Finset.card_le_card hsub
                rwa [Finset.card_pair heq12] at hc
              have hy_pos : 1 ≤ (vecSupport (y j)).card :=
                Finset.Nonempty.card_pos ⟨u₁.1.2, mem_vecSupport.mpr hu1y⟩
              have hw := hwidth_split j
              omega
            have hjKX : j ∈ K_X := Finset.mem_filter.mpr ⟨hjK, hcard2⟩
            have hstep : (multisetGraph (K_X.val.map edgeX)).Adj ⟨u₁.1.1, hu₁⟩ ⟨u₂.1.1, hu₂⟩ := by
              refine ⟨fun h => heq12 (congr_arg Subtype.val h), ?_⟩
              exact Multiset.mem_map.mpr
                ⟨j, hjKX, hedgeX j hjKX ⟨u₁.1.1, hu₁⟩ ⟨u₂.1.1, hu₂⟩
                  (fun h => heq12 (congr_arg Subtype.val h)) hu1x hu2x⟩
            exact (SimpleGraph.Adj.reachable hstep).trans htail
      have hconnY : (multisetGraph (K_Y.val.map edgeY)).Connected := by
        have : Nonempty {q // q ∈ Y} := hY_nonempty
        refine SimpleGraph.Connected.mk fun a b => ?_
        rcases (hY_def a.1).mp a.2 with ⟨ja, hjaK, hja_nz⟩
        rcases (Finset.mem_filter.mp (hK_sub_J hjaK)).2.1 with ⟨pa, hpa⟩
        let posA : Pos := ⟨(pa, a.1), ja, hK_sub_J hjaK, mem_vecSupport.mp hpa, hja_nz⟩
        rcases (hY_def b.1).mp b.2 with ⟨jb, hjbK, hjb_nz⟩
        rcases (Finset.mem_filter.mp (hK_sub_J hjbK)).2.1 with ⟨pb, hpb⟩
        let posB : Pos := ⟨(pb, b.1), jb, hK_sub_J hjbK, mem_vecSupport.mp hpb, hjb_nz⟩
        have hcompA : H.connectedComponentMk posA = c :=
          (hj_comp_unique ⟨ja, hK_sub_J hjaK⟩ posA (mem_vecSupport.mp hpa) hja_nz).trans
            (Finset.mem_filter.mp hjaK).2.choose_spec
        have hcompB : H.connectedComponentMk posB = c :=
          (hj_comp_unique ⟨jb, hK_sub_J hjbK⟩ posB (mem_vecSupport.mp hpb) hjb_nz).trans
            (Finset.mem_filter.mp hjbK).2.choose_spec
        have hreachH : H.Reachable posA posB :=
          SimpleGraph.ConnectedComponent.eq.mp (hcompA.trans hcompB.symm)
        obtain ⟨walk⟩ := hreachH
        suffices hproj : ∀ {u v : Pos} (w : H.Walk u v),
            H.connectedComponentMk u = c →
            ∀ (hu : u.1.2 ∈ Y) (hv : v.1.2 ∈ Y),
            (multisetGraph (K_Y.val.map edgeY)).Reachable ⟨u.1.2, hu⟩ ⟨v.1.2, hv⟩ from
          hproj walk hcompA a.2 b.2
        intro u v walk
        induction walk with
        | nil => intro _ hu hv; exact SimpleGraph.Reachable.refl _
        | @cons u₁ u₂ u₃ hadj rest ihw =>
          intro hcu₁ hu₁ hu₃
          rcases hadj with ⟨_, j, hjJ, hu1x, hu1y, hu2x, hu2y⟩
          have hjK : j ∈ K := by
            have hc_j : compOf ⟨j, hjJ⟩ = c := (hj_comp_unique ⟨j, hjJ⟩ u₁ hu1x hu1y).symm.trans hcu₁
            exact Finset.mem_filter.mpr ⟨hjJ, hjJ, hc_j⟩
          have hu₂ : u₂.1.2 ∈ Y := (hY_def u₂.1.2).mpr ⟨j, hjK, hu2y⟩
          have hcu₂ : H.connectedComponentMk u₂ = c :=
            (hj_comp_unique ⟨j, hjJ⟩ u₂ hu2x hu2y).trans (Finset.mem_filter.mp hjK).2.choose_spec
          have htail := ihw hcu₂ hu₂ hu₃
          by_cases heq12 : u₁.1.2 = u₂.1.2
          · have hsubeq : (⟨u₁.1.2, hu₁⟩ : {q // q ∈ Y}) = ⟨u₂.1.2, hu₂⟩ := Subtype.ext heq12
            rwa [hsubeq]
          · have hcard2 : (vecSupport (y j)).card = 2 := by
              have hge2 : 2 ≤ (vecSupport (y j)).card := by
                have hsub : ({u₁.1.2, u₂.1.2} : Finset ι₂) ⊆ vecSupport (y j) := by
                  intro q hq; simp only [Finset.mem_insert, Finset.mem_singleton] at hq
                  rcases hq with rfl | rfl <;> exact mem_vecSupport.mpr (by assumption)
                have hc := Finset.card_le_card hsub
                rwa [Finset.card_pair heq12] at hc
              have hx_pos : 1 ≤ (vecSupport (x j)).card :=
                Finset.Nonempty.card_pos ⟨u₁.1.1, mem_vecSupport.mpr hu1x⟩
              have hw := hwidth_split j
              omega
            have hjKY : j ∈ K_Y := Finset.mem_filter.mpr ⟨hjK, hcard2⟩
            have hstep : (multisetGraph (K_Y.val.map edgeY)).Adj ⟨u₁.1.2, hu₁⟩ ⟨u₂.1.2, hu₂⟩ := by
              refine ⟨fun h => heq12 (congr_arg Subtype.val h), ?_⟩
              exact Multiset.mem_map.mpr
                ⟨j, hjKY, hedgeY j hjKY ⟨u₁.1.2, hu₁⟩ ⟨u₂.1.2, hu₂⟩
                  (fun h => heq12 (congr_arg Subtype.val h)) hu1y hu2y⟩
            exact (SimpleGraph.Adj.reachable hstep).trans htail
      -- 4. Invoke separate_connected_mixed_component!
      exact separate_connected_mixed_component K x y hne
        (fun j _ => hwidth_split j)
        (fun j hj => (Finset.mem_filter.mp (hK_sub_J hj)).2.1)
        (fun j hj => (Finset.mem_filter.mp (hK_sub_J hj)).2.2)
        hK_cross X Y hX_def hY_def
        K_X edgeX (fun j => Finset.mem_filter) hedgeX hconnX
        K_Y edgeY (fun j => Finset.mem_filter) hedgeY hconnY
    · -- Empty component
      rw [Finset.not_nonempty_iff_eq_empty] at hne
      rw [hne]
      exact ⟨0, 0, by simp, by simpa using hasWidthKFactorization_zero 3,
        by simpa using hasWidthKFactorization_zero 3⟩
  -- Aggregate over all connected components of H by Finset induction
  have hagg : ∀ S : Finset H.ConnectedComponent,
      ∃ r₁ r₂ : ℕ, r₁ + r₂ ≤ (S.biUnion K_of).card ∧
        HasWidthKFactorization 3 r₁ (∑ c ∈ S, ∑ j ∈ K_of c, rankOne (x j)) ∧
        HasWidthKFactorization 3 r₂ (∑ c ∈ S, ∑ j ∈ K_of c, rankOne (y j)) := by
    intro S
    refine Finset.induction_on S ?_ ?_
    · exact ⟨0, 0, by simp, by simpa using hasWidthKFactorization_zero 3,
        by simpa using hasWidthKFactorization_zero 3⟩
    · intro c S hc ih
      rcases ih with ⟨r₁, r₂, hr_le, hr₁, hr₂⟩
      rcases hcomp_sep c with ⟨q₁, q₂, hq_le, hq₁, hq₂⟩
      have hdisj_cS : Disjoint (K_of c) (S.biUnion K_of) := by
        rw [Finset.disjoint_biUnion_right]
        intro c' hc'
        exact hK_disj (Finset.mem_univ c) (Finset.mem_univ c') (fun h => hc (h ▸ hc'))
      refine ⟨q₁ + r₁, q₂ + r₂, ?_, ?_, ?_⟩
      · rw [Finset.biUnion_insert, Finset.card_union_of_disjoint hdisj_cS]
        omega
      · rw [Finset.sum_insert hc]
        exact hasWidthKFactorization_add hq₁ hr₁
      · rw [Finset.sum_insert hc]
        exact hasWidthKFactorization_add hq₂ hr₂
  obtain ⟨r₁, r₂, hr_le, hr₁, hr₂⟩ := hagg Finset.univ
  rw [hK_union] at hr_le
  have hsumX : ∑ c : H.ConnectedComponent, ∑ j ∈ K_of c, rankOne (x j) = ∑ j ∈ J, rankOne (x j) := by
    rw [← Finset.sum_biUnion hK_disj, hK_union]
  have hsumY : ∑ c : H.ConnectedComponent, ∑ j ∈ K_of c, rankOne (y j) = ∑ j ∈ J, rankOne (y j) := by
    rw [← Finset.sum_biUnion hK_disj, hK_union]
  rw [hsumX] at hr₁
  rw [hsumY] at hr₂
  exact ⟨r₁, r₂, hr_le, hr₁, hr₂⟩

/-! ### Main Theorems: Direct-Sum Additivity of Factor-Width-3 Rank -/

/-- **Main Theorem (ENat form, over `𝕜 ∈ {ℝ, ℂ}`).**
    For all matrices `B, C` over `𝕜 ∈ {ℝ, ℂ}`,
    `frank_3(B ⊕ C) = frank_3(B) + frank_3(C)`. -/
theorem frank3_directSum {ι₁ ι₂ : Type*}
    [Fintype ι₁] [Fintype ι₂] [DecidableEq ι₁] [DecidableEq ι₂]
    (B : Matrix ι₁ ι₁ 𝕜) (C : Matrix ι₂ ι₂ 𝕜) :
    frank 3 (Matrix.fromBlocks B 0 0 C) = frank 3 B + frank 3 C := by
  apply le_antisymm (frank_fromBlocks_le 3 B C)
  refine le_sInf fun n hn => ?_
  rcases hn with ⟨m, rfl, hm⟩
  obtain ⟨m₁, m₂, hle, hB, hC⟩ := exists_separated_width3_factorization hm
  have h1 : frank 3 B ≤ (m₁ : ℕ∞) := sInf_le ⟨m₁, rfl, hB⟩
  have h2 : frank 3 C ≤ (m₂ : ℕ∞) := sInf_le ⟨m₂, rfl, hC⟩
  calc
    frank 3 B + frank 3 C ≤ (m₁ : ℕ∞) + (m₂ : ℕ∞) := add_le_add h1 h2
    _ = ((m₁ + m₂ : ℕ) : ℕ∞) := by push_cast; rfl
    _ ≤ (m : ℕ∞) := by exact_mod_cast hle

/-- **Main Theorem (Natural-number form, directly answering Shaked-Monderer LAA 2027 Question 2 for `k = 3`).**
    If `A = B ⊕ C` has factor width at most 3 over `𝕜 ∈ {ℝ, ℂ}`, then `B` and `C` also have
    factor width at most 3 and `frank_3(B ⊕ C) = frank_3(B) + frank_3(C)`. -/
theorem frankNat3_directSum {ι₁ ι₂ : Type*}
    [Fintype ι₁] [Fintype ι₂] [DecidableEq ι₁] [DecidableEq ι₂]
    (B : Matrix ι₁ ι₁ 𝕜) (C : Matrix ι₂ ι₂ 𝕜)
    (hBC : HasFactorWidthAtMost 3 (Matrix.fromBlocks B 0 0 C)) :
    frankNat 3 (Matrix.fromBlocks B 0 0 C) hBC =
      frankNat 3 B (let ⟨m, hm⟩ := hBC; ⟨m, hasWidthKFactorization_fromBlocks_left hm⟩) +
      frankNat 3 C (let ⟨m, hm⟩ := hBC; ⟨m, hasWidthKFactorization_fromBlocks_right hm⟩) := by
  have hB : HasFactorWidthAtMost 3 B := let ⟨m, hm⟩ := hBC; ⟨m, hasWidthKFactorization_fromBlocks_left hm⟩
  have hC : HasFactorWidthAtMost 3 C := let ⟨m, hm⟩ := hBC; ⟨m, hasWidthKFactorization_fromBlocks_right hm⟩
  have heq := frank3_directSum B C
  rw [frank_eq_coe_frankNat hBC, frank_eq_coe_frankNat hB, frank_eq_coe_frankNat hC] at heq
  exact_mod_cast heq

/-- Explicit real instantiation: `frank_3^ℝ(B ⊕ C) = frank_3^ℝ(B) + frank_3^ℝ(C)`. -/
theorem frank3_directSum_real {ι₁ ι₂ : Type*}
    [Fintype ι₁] [Fintype ι₂] [DecidableEq ι₁] [DecidableEq ι₂]
    (B : Matrix ι₁ ι₁ ℝ) (C : Matrix ι₂ ι₂ ℝ) :
    frank 3 (Matrix.fromBlocks B 0 0 C) = frank 3 B + frank 3 C :=
  frank3_directSum B C

/-- Explicit complex instantiation: `frank_3^ℂ(B ⊕ C) = frank_3^ℂ(B) + frank_3^ℂ(C)`. -/
theorem frank3_directSum_complex {ι₁ ι₂ : Type*}
    [Fintype ι₁] [Fintype ι₂] [DecidableEq ι₁] [DecidableEq ι₂]
    (B : Matrix ι₁ ι₁ ℂ) (C : Matrix ι₂ ι₂ ℂ) :
    frank 3 (Matrix.fromBlocks B 0 0 C) = frank 3 B + frank 3 C :=
  frank3_directSum B C

/-- **Corollary 1.2 (Arbitrary Finite Direct Sums over `𝕜 ∈ {ℝ, ℂ}`).**
    For any finite family of square matrices `B i` (`i : Fin s`), the block-diagonal direct sum
    satisfies `frank_3(⨁_i B_i) = ∑_i frank_3(B_i)`. -/
theorem frank3_blockDiagonal' :
    ∀ (s : ℕ) {ι : Fin s → Type*}
      [∀ i, Fintype (ι i)] [∀ i, DecidableEq (ι i)]
      (B : ∀ i : Fin s, Matrix (ι i) (ι i) 𝕜),
      frank 3 (Matrix.blockDiagonal' B) = ∑ i : Fin s, frank 3 (B i) := by
  intro s
  induction s with
  | zero =>
    intro ι _ _ B
    have h0 : Matrix.blockDiagonal' B = 0 := by
      ext ⟨i, _⟩
      exact Fin.elim0 i
    simp [h0, frank_zero]
  | succ s ih =>
    intro ι _ _ B
    let Bhead : Matrix (ι 0) (ι 0) 𝕜 := B 0
    let Btail : ∀ i : Fin s, Matrix (ι i.succ) (ι i.succ) 𝕜 := fun i => B i.succ
    let e : (Σ i : Fin (s + 1), ι i) ≃ (ι 0 ⊕ Σ i : Fin s, ι i.succ) :=
      { toFun := fun ⟨i, x⟩ =>
          Fin.cases (motive := fun k => ι k → ι 0 ⊕ Σ j : Fin s, ι j.succ)
            Sum.inl (fun j x' => Sum.inr ⟨j, x'⟩) i x
        invFun := Sum.elim (fun x => ⟨0, x⟩) (fun ⟨j, x⟩ => ⟨j.succ, x⟩)
        left_inv := fun ⟨i, x⟩ => by
          induction i using Fin.cases with
          | zero => rfl
          | succ j => rfl
        right_inv := fun y => by
          cases y with
          | inl x => rfl
          | inr p => cases p; rfl }
    have hsub : Matrix.blockDiagonal' B =
        (Matrix.fromBlocks Bhead 0 0 (Matrix.blockDiagonal' Btail)).submatrix e e := by
      ext ⟨i, x⟩ ⟨j, y⟩
      induction i using Fin.cases with
      | zero =>
        induction j using Fin.cases with
        | zero =>
          simp [e, Bhead, Matrix.blockDiagonal'_apply]
        | succ j' =>
          have hne : (0 : Fin (s + 1)) ≠ j'.succ := (Fin.succ_ne_zero j').symm
          simp [e, Matrix.blockDiagonal'_apply, hne]
      | succ i' =>
        induction j using Fin.cases with
        | zero =>
          have hne : i'.succ ≠ (0 : Fin (s + 1)) := Fin.succ_ne_zero i'
          simp [e, Matrix.blockDiagonal'_apply, hne]
        | succ j' =>
          by_cases hij : i' = j'
          · subst hij
            simp [e, Btail, Matrix.blockDiagonal'_apply]
          · have hne : i'.succ ≠ j'.succ := fun h => hij (Fin.succ_injective _ h)
            simp [e, Btail, Matrix.blockDiagonal'_apply, hij, hne]
    rw [hsub, frank_submatrix_equiv e, frank3_directSum, ih Btail, Fin.sum_univ_succ]

end FactorWidth3
