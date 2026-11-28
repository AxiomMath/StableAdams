module

public import Mathlib.Analysis.CStarAlgebra.Classes
public import Mathlib.Topology.Homotopy.Lifting
public import StableAdams.AlgebraicTopology.SimplicialSet.Homology.FieldCohomology
import Mathlib.Algebra.Order.Star.Real
import Mathlib.RingTheory.WittVector.IsPoly
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.Linter.Style
import Mathlib.Tactic.ReduceModChar
import StableAdams.AlgebraicGeometry.EtaleHomotopy.AnalyticComparison.Descent.Realization
import StableAdams.Topology.Homotopy.HomotopyGroup.BasepointChange
import StableAdams.Topology.Homotopy.WeakHomotopyEquivalence.CubeLiftingProperty
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Coverings of punctured star-shaped regions shrink to punctured discs

Let `K ⊆ ℂ` be star-convex about `a`, and let `p : E → K ∖ {a}` be a covering map. Lifting the radial shrink of
`K ∖ {a}` towards `a` (Mathlib's homotopy lifting for coverings) shows:

* **`shrinkHomotopyEquiv`**: the inclusion of `p⁻¹ {z | ‖z - a‖ < ρ}` into `E` is a homotopy equivalence;
* **`Hmap_bijective_shrink`**: hence it induces a bijection on every `ConstCoh` group.
-/

noncomputable section

open Set Topology unitInterval CategoryTheory StableAdams.EtaleHomotopyType

namespace StableAdams.AlgebraicPermutativeCategories.HigherKilling

variable {K : Set ℂ} {a : ℂ} (hK : StarConvex ℝ a K) {η : ℝ} (hη : 0 < η)

/-- The shrinking factor. -/
def shrinkFac (η : ℝ) (a : ℂ) (t : ℝ) (z : ℂ) : ℝ := 1 - t + t * min 1 (η / ‖z - a‖)

include hη in
lemma shrinkFac_pos {t : ℝ} (_ht0 : 0 ≤ t) (ht1 : t ≤ 1) {z : ℂ} (hz : z ≠ a) : 0 < shrinkFac η a t z := by
  have hn : 0 < ‖z - a‖ := norm_pos_iff.2 (sub_ne_zero.2 hz)
  have hm : 0 < min 1 (η / ‖z - a‖) := lt_min one_pos (div_pos hη hn)
  have hm1 : min 1 (η / ‖z - a‖) ≤ 1 := min_le_left _ _
  unfold shrinkFac; nlinarith

lemma shrinkFac_le_one {t : ℝ} (ht0 : 0 ≤ t) (z : ℂ) : shrinkFac η a t z ≤ 1 := by
  have hm1 : min 1 (η / ‖z - a‖) ≤ 1 := min_le_left _ _
  unfold shrinkFac; nlinarith

/-- The shrunk point. -/
def shrinkPt (η : ℝ) (a : ℂ) (t : ℝ) (z : ℂ) : ℂ := a + (shrinkFac η a t z : ℂ) * (z - a)

include hK hη in
lemma shrinkPt_mem {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) {z : ℂ} (hz : z ∈ K \ {a}) :
    shrinkPt η a t z ∈ K \ {a} := by
  have hza : z ≠ a := hz.2
  have hpos := shrinkFac_pos hη ht0 ht1 hza
  have hle := shrinkFac_le_one (η := η) (a := a) ht0 z
  refine ⟨?_, fun h => ?_⟩
  · have := hK hz.1 (sub_nonneg.2 hle) hpos.le (by ring)
    convert this using 1
    simp only [shrinkPt, Complex.real_smul, Complex.ofReal_sub, Complex.ofReal_one]
    ring
  · rw [Set.mem_singleton_iff, shrinkPt, add_eq_left] at h
    rcases mul_eq_zero.1 h with h | h
    · exact hpos.ne' (Complex.ofReal_eq_zero.1 h)
    · exact hza (sub_eq_zero.1 h)

include hη in
lemma norm_shrinkPt {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) {z : ℂ} (hz : z ≠ a) :
    ‖shrinkPt η a t z - a‖ = shrinkFac η a t z * ‖z - a‖ := by
  have hpos := shrinkFac_pos hη ht0 ht1 hz
  rw [shrinkPt, add_sub_cancel_left, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hpos]

include hη in
lemma norm_shrinkPt_le {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) {z : ℂ} (hz : z ≠ a) :
    ‖shrinkPt η a t z - a‖ ≤ ‖z - a‖ := by
  rw [norm_shrinkPt hη ht0 ht1 hz]
  exact mul_le_of_le_one_left (norm_nonneg _) (shrinkFac_le_one ht0 z)

include hη in
lemma norm_shrinkPt_one {z : ℂ} (hz : z ≠ a) : ‖shrinkPt η a 1 z - a‖ ≤ η := by
  have hn : 0 < ‖z - a‖ := norm_pos_iff.2 (sub_ne_zero.2 hz)
  rw [norm_shrinkPt hη zero_le_one le_rfl hz, shrinkFac]
  simp only [sub_self, zero_add, one_mul]
  calc min 1 (η / ‖z - a‖) * ‖z - a‖ ≤ η / ‖z - a‖ * ‖z - a‖ :=
        mul_le_mul_of_nonneg_right (min_le_right _ _) hn.le
    _ = η := div_mul_cancel₀ η hn.ne'

lemma shrinkPt_zero (z : ℂ) : shrinkPt η a 0 z = z := by simp [shrinkPt, shrinkFac]

lemma continuous_shrinkFac :
    Continuous fun x : I × (K \ {a} : Set ℂ) => shrinkFac η a x.1 x.2.1 := by
  have hn : Continuous fun x : I × (K \ {a} : Set ℂ) => ‖x.2.1 - a‖ :=
    (continuous_subtype_val.comp continuous_snd).sub continuous_const |>.norm
  have hne : ∀ x : I × (K \ {a} : Set ℂ), ‖x.2.1 - a‖ ≠ 0 := fun x =>
    (norm_pos_iff.2 (sub_ne_zero.2 x.2.2.2)).ne'
  have ht : Continuous fun x : I × (K \ {a} : Set ℂ) => (x.1 : ℝ) := continuous_subtype_val.comp continuous_fst
  exact (continuous_const.sub ht).add (ht.mul (continuous_const.min (continuous_const.div hn hne)))

/-- **The radial shrink** of `K ∖ {a}`, as a homotopy parameterised by `I`. -/
def shrinkMap : C(I × (K \ {a} : Set ℂ), (K \ {a} : Set ℂ)) where
  toFun x := ⟨shrinkPt η a x.1 x.2.1, shrinkPt_mem hK hη x.1.2.1 x.1.2.2 x.2.2⟩
  continuous_toFun := by
    refine Continuous.subtype_mk ?_ _
    exact continuous_const.add ((Complex.continuous_ofReal.comp continuous_shrinkFac).mul
      ((continuous_subtype_val.comp continuous_snd).sub continuous_const))

variable {E : Type} [TopologicalSpace E] {p : E → (K \ {a} : Set ℂ)} (hp : IsCoveringMap p)

/-- The lifted shrink. -/
def liftShrink : C(I × E, E) :=
  hp.liftHomotopy ((shrinkMap hK hη).comp (ContinuousMap.prodMap (ContinuousMap.id I) ⟨p, hp.continuous⟩))
    (ContinuousMap.id E) fun e => Subtype.ext (shrinkPt_zero (p e).1)

lemma liftShrink_lifts (t : I) (e : E) : (p (liftShrink hK hη hp (t, e))).1 = shrinkPt η a t (p e).1 := by
  have := congrFun (hp.liftHomotopy_lifts
    ((shrinkMap hK hη).comp (ContinuousMap.prodMap (ContinuousMap.id I) ⟨p, hp.continuous⟩))
    (ContinuousMap.id E) fun e => Subtype.ext (shrinkPt_zero (p e).1)) (t, e)
  exact congrArg Subtype.val this

lemma liftShrink_zero (e : E) : liftShrink hK hη hp (0, e) = e :=
  hp.liftHomotopy_zero _ _ _ e

/-- The part of `E` over the punctured disc of radius `ρ`. -/
def shrinkSub (p : E → (K \ {a} : Set ℂ)) (ρ : ℝ) : Set E := {e | ‖(p e).1 - a‖ < ρ}

variable {ρ : ℝ} (hηρ : η < ρ)

include hηρ in
lemma liftShrink_one_mem (e : E) : liftShrink hK hη hp (1, e) ∈ shrinkSub p ρ := by
  show ‖(p _).1 - a‖ < ρ
  rw [liftShrink_lifts]
  exact lt_of_le_of_lt (norm_shrinkPt_one hη (p e).2.2) hηρ

lemma liftShrink_mem {e : E} (he : e ∈ shrinkSub p ρ) (t : I) : liftShrink hK hη hp (t, e) ∈ shrinkSub p ρ := by
  show ‖(p _).1 - a‖ < ρ
  rw [liftShrink_lifts]
  exact lt_of_le_of_lt (norm_shrinkPt_le hη t.2.1 t.2.2 (p e).2.2) he

/-- **The part over a small punctured disc is a homotopy equivalent subspace.** -/
def shrinkHomotopyEquiv : ContinuousMap.HomotopyEquiv (shrinkSub p ρ) E where
  toFun := ⟨Subtype.val, continuous_subtype_val⟩
  invFun := ⟨fun e => ⟨liftShrink hK hη hp (1, e), liftShrink_one_mem hK hη hp hηρ e⟩,
    ((liftShrink hK hη hp).continuous.comp (continuous_const.prodMk continuous_id)).subtype_mk _⟩
  left_inv := by
    refine ⟨ContinuousMap.Homotopy.symm ?_⟩
    exact
      { toFun := fun x => ⟨liftShrink hK hη hp (x.1, x.2.1), liftShrink_mem hK hη hp x.2.2 x.1⟩
        continuous_toFun := ((liftShrink hK hη hp).continuous.comp
          (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))).subtype_mk _
        map_zero_left := fun x => Subtype.ext (liftShrink_zero hK hη hp x.1)
        map_one_left := fun x => rfl }
  right_inv := by
    refine ⟨ContinuousMap.Homotopy.symm ?_⟩
    exact
      { toFun := fun x => liftShrink hK hη hp x
        continuous_toFun := (liftShrink hK hη hp).continuous
        map_zero_left := fun x => liftShrink_zero hK hη hp x
        map_one_left := fun x => rfl }

variable (k : Type) [Field k]

include hK hη hp hηρ in
/-- **The inclusion of the part over a small punctured disc is a `ConstCoh` isomorphism** in every degree. -/
theorem Hmap_bijective_shrink (n : ℕ) :
    Function.Bijective (ConstCoh.Hmap k (TopCat.toSSet.map
      (TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩ : TopCat.of (shrinkSub p ρ) ⟶ TopCat.of E)) n) := by
  have hc := StableAdams.ArithmeticFractureSquare.Serre.isCubicalWeakEquivalence_of_homotopyEquiv (shrinkHomotopyEquiv hK hη hp hηρ)
  have hw := (StableAdams.SimplicialSpaceRealization.isWeak_iff_cubical _).2 hc
  exact ConstCoh.Hmap_bijective_of_isWeakEquivalence k _
    (AnalyticMiddle.sing_weq (TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩ :
      TopCat.of (shrinkSub p ρ) ⟶ TopCat.of E) hw) n

end StableAdams.AlgebraicPermutativeCategories.HigherKilling
