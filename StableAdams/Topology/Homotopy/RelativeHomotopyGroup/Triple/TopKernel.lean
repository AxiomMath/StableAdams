module

public import StableAdams.Topology.Homotopy.RelativeHomotopyGroup.Triple.Maps
public import StableAdams.Topology.Homotopy.RelativeHomotopyGroup.Triple.BoundaryFaces
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.Linter.Style
import StableAdams.Topology.Homotopy.RelativeHomotopyGroup.Triple.ZeroComposites

@[expose] public section

/-!
# The second interior kernel calculation of the nested triple

For an actual `N`-representative `F` of degree `n + 1`
and an `A`-valued homotopy `K` from its top cube `t_n(F)` to a cube `c` with whole range in
`B_A`, fixed at `a` on `∂Iⁿ`:

* `topBdry F c hc K hK`: the boundary prescription `h(s, inclToTop y) = K(s, y)`,
  `h(s, z) = b` on the jar, as an actual `C(I × ∂I^{n+1}, X)` (`topBdry_spec`: both formulas,
  starting at `F`, range in `A`, fixed jar);
* for every extension `E` of `(F, h)`: `topEnd` the `M`-representative `p(y) = E(1, y)`,
  `topHtpy` the whole relative `N`-homotopy `E` from `F` to `q_{n+1}(p)`, and
  `Q_{n+1}[p] = [F]` (`topEnd_spec`);
* `top_forward`: under compression for `L` and source extension for `X`, in every `n ≥ 0`,
  `Δ_n(x) = *_L → ∃ y, Q_{n+1}(y) = x`; `top_iff` the equivalence for `n = m + 1`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open scoped unitInterval Topology Topology.Homotopy StableAdams.CubicalRelativeHomotopy

universe u

noncomputable section

namespace StableAdams.GammaSpaceHomotopyTheory.SimplicialIndexBarEvaluation.NestedKernel

open StableAdams.CubicalRelativeHomotopy StableAdams.GammaSpaceHomotopyTheory.SignedWordHammockDiagram.Nested

section Top

variable {X : Type u} [TopologicalSpace X] (A B : Set X) (h : B ⊆ A) (b : B)

variable {A B h b} {n : ℕ} (F : RelGenLoop (n + 1) X A (aPt A B h b)) (c : C(I^Fin n, A))
  (hc : ∀ y, c y ∈ BA A B) (K : ContinuousMap.Homotopy (topCube A B h b F).val c)
  (hK : ∀ s, ∀ y ∈ ∂I^n, K (s, y) = aPt A B h b)

/-- The raw prescription on `I × I^{n+1}`. -/
def topFun (sy : I × (I^Fin (n + 1))) : X :=
  if (Cube.splitAtLast sy.2).1 = 1 then (K (sy.1, (Cube.splitAtLast sy.2).2) : X) else b.val

include hK in
lemma topFun_jar (s : I) {y : I^Fin (n + 1)} (hy : y ∈ (⊔I^(n + 1))) :
    topFun (b := b) F c K (s, y) = b.val := by
  unfold topFun
  split_ifs with h1
  · have hs : (Cube.splitAtLast y).2 ∈ ∂I^n := by
      rcases mem_jar_succ_iff.1 hy with h0 | hs
      · exact absurd (h1.symm.trans h0) one_ne_zero
      · exact hs
    simp only [hK s _ hs]
  · rfl

lemma topFun_top (s : I) {y : I^Fin (n + 1)} (hy : (Cube.splitAtLast y).1 = 1) :
    topFun (b := b) F c K (s, y) = (K (s, (Cube.splitAtLast y).2) : X) := by
  unfold topFun; rw [ite_eq_left hy]

include hK in
lemma continuousOn_topFun :
    ContinuousOn (topFun (b := b) F c K) {p | p.2 ∈ ∂I^(n + 1)} := by
  have hT : ContinuousOn (topFun (b := b) F c K) {p | (Cube.splitAtLast p.2).1 = 1} := by
    refine ContinuousOn.congr (f := fun p : I × (I^Fin (n + 1)) =>
      (K (p.1, (Cube.splitAtLast p.2).2) : X)) ?_ ?_
    · exact (continuous_subtype_val.comp (K.continuous.comp
        (continuous_fst.prodMk (continuous_splitSnd.comp continuous_snd)))).continuousOn
    · intro p hp; exact topFun_top F c K p.1 hp
  have hJ : ContinuousOn (topFun (b := b) F c K) {p | p.2 ∈ (⊔I^(n + 1))} := by
    refine ContinuousOn.congr (f := fun _ => b.val) continuousOn_const ?_
    intro p hp; exact topFun_jar F c K hK p.1 hp
  refine (hT.union_of_isClosed hJ ((isClosed_face 1).preimage continuous_snd)
    (isClosed_jar.preimage continuous_snd)).mono ?_
  intro p hp
  rcases Cube.mem_boundaryLid_or_mem_boundaryJar_of_mem_boundary p.2 hp with hl | hj
  · left; change (Cube.splitAtLast p.2).1 = 1; rw [Cube.splitAtLast_fst_eq]; exact hl
  · right; exact hj

/-- **The boundary prescription** `h : I × ∂I^{n+1} → X`. -/
def topBdry : C(I × (∂I^(n + 1)), X) :=
  boundaryMap (topFun (b := b) F c K) (continuousOn_topFun F c K hK)

include hc in
/-- Formulas: top face, jar, start at `F`, every-time range in `A`, and endpoint in `B`. -/
theorem topBdry_spec :
    (∀ s y, topBdry F c K hK (s, ⟨Cube.inclToTop y, Cube.inclToTop.mem_boundary y⟩) =
        (K (s, y) : X)) ∧
      (∀ s (z : ∂I^(n + 1)), z.val ∈ (⊔I^(n + 1)) → topBdry F c K hK (s, z) = b.val) ∧
      (∀ z : ∂I^(n + 1), topBdry F c K hK (0, z) = F.val z) ∧
      (∀ s (z : ∂I^(n + 1)), topBdry F c K hK (s, z) ∈ A) ∧
      (∀ z : ∂I^(n + 1), topBdry F c K hK (1, z) ∈ B) := by
  refine ⟨fun s y => ?_, fun s z hz => topFun_jar F c K hK s hz, fun z => ?_, fun s z => ?_,
    fun z => ?_⟩
  · change topFun F c K (s, Cube.inclToTop y) = _
    rw [topFun_top F c K s (by rw [Cube.splitAtLast_inclToTop_eq]), Cube.splitAtLast_inclToTop_eq]
  · change topFun F c K (0, z.val) = _
    by_cases h1 : (Cube.splitAtLast z.val).1 = 1
    · rw [topFun_top F c K 0 h1, K.apply_zero]
      change F.val (Cube.splitAtLast.symm (1, (Cube.splitAtLast z.val).2)) = F.val z.val
      rw [← h1, symm_split]
    · have hj : z.val ∈ (⊔I^(n + 1)) := by
        rcases Cube.mem_boundaryLid_or_mem_boundaryJar_of_mem_boundary z.val z.2 with hl | hj
        · exact absurd (by rw [Cube.splitAtLast_fst_eq]; exact hl) h1
        · exact hj
      rw [topFun_jar F c K hK 0 hj, F.property.2 _ hj]
  · change topFun F c K (s, z.val) ∈ A
    unfold topFun
    split_ifs
    · exact (K _).property
    · exact h b.property
  · change topFun F c K (1, z.val) ∈ B
    unfold topFun
    split_ifs
    · rw [K.apply_one]; exact hc _
    · exact b.property

variable (E : C(I × (I^Fin (n + 1)), X)) (hE0 : ∀ y, E (0, y) = F.val y)
  (hEh : ∀ s (z : ∂I^(n + 1)), E (s, z.val) = topBdry F c K hK (s, z))

include hc hEh in
/-- **The endpoint `M`-representative** `p(y) = E(1, y)`. -/
def topEnd : RelGenLoop (n + 1) X B b :=
  ⟨⟨fun y => E (1, y), E.continuous.comp (continuous_const.prodMk continuous_id)⟩,
    fun y hy => by
      change E (1, y) ∈ B
      rw [hEh 1 ⟨y, hy⟩]; exact (topBdry_spec F c hc K hK).2.2.2.2 ⟨y, hy⟩,
    fun y hy => by
      change E (1, y) = b.val
      rw [hEh 1 ⟨y, Cube.boundaryJar_subset_boundary _ hy⟩]
      exact (topBdry_spec F c hc K hK).2.1 1 _ hy⟩

include hE0 in
/-- **The whole relative `N`-homotopy** `E` from `F` to `q_{n+1}(p)`. -/
def topHtpy : ContinuousMap.HomotopyWith F.val
    (qRep A B h b (n + 1) (topEnd F c hc K hK E hEh)).val
    (fun k => k ∈ RelGenLoop (n + 1) X A (aPt A B h b)) where
  toFun := E
  continuous_toFun := E.continuous
  map_zero_left := hE0
  map_one_left _ := rfl
  prop' s := ⟨fun y hy => by
      change E (s, y) ∈ A
      rw [hEh s ⟨y, hy⟩]; exact (topBdry_spec F c hc K hK).2.2.2.1 s ⟨y, hy⟩,
    fun y hy => by
      change E (s, y) = b.val
      rw [hEh s ⟨y, Cube.boundaryJar_subset_boundary _ hy⟩]
      exact (topBdry_spec F c hc K hK).2.1 s _ hy⟩

/-- **Every extension gives a preimage**: the pointwise endpoint formula, `E` as a whole
relative `N`-homotopy from `F` to `q_{n+1}(p)`, and `Q_{n+1}[p] = [F]`. -/
theorem topEnd_spec :
    (∀ y, (topEnd F c hc K hK E hEh).val y = E (1, y)) ∧
      (∀ x, topHtpy F c hc K hK E hE0 hEh x = E x) ∧
      Qmap A B h b (n + 1) ⟦topEnd F c hc K hK E hEh⟧ = ⟦F⟧ :=
  ⟨fun _ => rfl, fun _ => rfl, by
    show (⟦qRep A B h b (n + 1) (topEnd F c hc K hK E hEh)⟧ : π_rel (n + 1) X A _) = ⟦F⟧
    exact Quotient.sound (RelGenLoop.Homotopic.symm ⟨topHtpy F c hc K hK E hE0 hEh⟩)⟩

end Top

section TopExact

variable {X : Type u} [TopologicalSpace X] (A B : Set X) (h : B ⊆ A) (b : B)

/-- **Forward implication, every `n ≥ 0`**: under the full compression implication for
`L = (A, B_A, b_A)` and the source-boundary extension property for `X` in positive dimensions,
`Δ_n(x) = *_L` implies `x ∈ image Q_{n+1}`. -/
theorem top_forward (hL : Compression (BA A B) (bA A B h b))
    (hX : ∀ m, 0 < m → SourceExt X m) (n : ℕ) (x : π_rel (n + 1) X A (aPt A B h b))
    (hx : Delta A B h b n x = ⟦RelGenLoop.const⟧) :
    ∃ y, Qmap A B h b (n + 1) y = x := by
  induction x using Quotient.inductionOn with
  | h F =>
    obtain ⟨c, hc, ⟨K⟩⟩ := hL n (deltaRep A B h b F) hx
    have hK : ∀ s, ∀ y ∈ ∂I^n, K.toHomotopy (s, y) = aPt A B h b := fun s y hy => by
      change K (s, y) = _
      rw [K.eq_fst s hy]; exact (topCube A B h b F).property y hy
    obtain ⟨E, hE0, hEh⟩ := hX (n + 1) n.succ_pos F.val (topBdry F c K.toHomotopy hK)
      (topBdry_spec F c hc K.toHomotopy hK).2.2.1
    exact ⟨_, (topEnd_spec F c hc K.toHomotopy hK E hE0 hEh).2.2⟩

/-- **The equivalence for `n = m + 1 ≥ 1`**: `Δ_n(x) = *_L ↔ ∃ y, Q_{n+1}(y) = x`. -/
theorem top_iff (hL : Compression (BA A B) (bA A B h b))
    (hX : ∀ m, 0 < m → SourceExt X m) (m : ℕ) (x : π_rel (m + 1 + 1) X A (aPt A B h b)) :
    Delta A B h b (m + 1) x = ⟦RelGenLoop.const⟧ ↔ ∃ y, Qmap A B h b (m + 1 + 1) y = x :=
  ⟨top_forward A B h b hL hX (m + 1) x, by
    rintro ⟨y, rfl⟩; exact StableAdams.GammaSpaceHomotopyTheory.TwoSidedGrothendieckInvariance.NestedZero.DQ_eq_const A B h b m y⟩

end TopExact

end StableAdams.GammaSpaceHomotopyTheory.SimplicialIndexBarEvaluation.NestedKernel

end
