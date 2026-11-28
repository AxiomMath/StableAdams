module

public import StableAdams.Topology.Homotopy.RelativeHomotopyGroup.Triple.BoundaryFaces
public import StableAdams.Topology.Homotopy.RelativeHomotopyGroup.Triple.Maps
import Mathlib.Tactic.Linter.Style
import StableAdams.Topology.Homotopy.RelativeHomotopyGroup.Triple.ZeroComposites

@[expose] public section

/-!
# The middle kernel calculation of the nested triple

For `B ⊆ A ⊆ X : Type u`, `b ∈ B` and the literal
pairs `L = (A, B_A, b_A)`, `M = (X, B, b)`, `N = (X, A, a)`:

* `liftRep p g hg H`: for an actual `M`-representative `p`, a continuous `g` with whole range in
  `A` and a homotopy `H` from `p` to `g` rel `∂I^d`, the specified `L`-representative
  `r(y) = ⟨g(y), _⟩`; `liftHtpy`: the same joint map `H` as a relative `M`-homotopy from `p` to
  `i_d(r)`; `liftRep_spec`: the boundary/jar fields and `I_d[r] = [p]` (every degree, no
  compression used);
* `middle_iff`: under the supplied compression implication for `N`, for `d = m + 1`,
  `Q_d(x) = *_N ↔ ∃ y, I_d(y) = x`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open scoped unitInterval Topology Topology.Homotopy StableAdams.CubicalRelativeHomotopy

universe u

noncomputable section

namespace StableAdams.GammaSpaceHomotopyTheory.SimplicialIndexBarEvaluation.NestedKernel

open StableAdams.CubicalRelativeHomotopy StableAdams.GammaSpaceHomotopyTheory.SignedWordHammockDiagram.Nested

section Middle

variable {X : Type u} [TopologicalSpace X] (A B : Set X) (h : B ⊆ A) (b : B)

/-- The specified `L`-representative `r(y) = ⟨g(y), g(y) ∈ A⟩`. -/
def liftRep {d : ℕ} (p : RelGenLoop d X B b) (g : C(I^Fin d, X)) (hg : ∀ y, g y ∈ A)
    (H : ContinuousMap.HomotopyRel p.val g (∂I^d)) : RelGenLoop d A (BA A B) (bA A B h b) :=
  ⟨⟨fun y => ⟨g y, hg y⟩, g.continuous.subtype_mk _⟩,
    fun y hy => by
      change g y ∈ B
      rw [← H.fst_eq_snd hy]; exact p.property.1 y hy,
    fun y hy => Subtype.ext (by
      change g y = b.val
      rw [← H.fst_eq_snd (Cube.boundaryJar_subset_boundary d hy)]; exact p.property.2 y hy)⟩

/-- The same joint map `H`, as a relative `M`-homotopy from `p` to `i_d(r)`. -/
def liftHtpy {d : ℕ} (p : RelGenLoop d X B b) (g : C(I^Fin d, X)) (hg : ∀ y, g y ∈ A)
    (H : ContinuousMap.HomotopyRel p.val g (∂I^d)) :
    ContinuousMap.HomotopyWith p.val (iRep A B h b d (liftRep A B h b p g hg H)).val
      (fun k => k ∈ RelGenLoop d X B b) where
  toFun := H
  continuous_toFun := H.continuous
  map_zero_left := H.apply_zero
  map_one_left := H.apply_one
  prop' t := ⟨fun y hy => by
      change H (t, y) ∈ B
      rw [H.eq_fst t hy]; exact p.property.1 y hy,
    fun y hy => by
      change H (t, y) = b.val
      rw [H.eq_fst t (Cube.boundaryJar_subset_boundary d hy)]; exact p.property.2 y hy⟩

/-- **The representative construction** (every degree, no compression): the pointwise formula,
both small-pair fields, `H` as the relative `M`-homotopy, and `I_d[r] = [p]`. -/
theorem liftRep_spec {d : ℕ} (p : RelGenLoop d X B b) (g : C(I^Fin d, X)) (hg : ∀ y, g y ∈ A)
    (H : ContinuousMap.HomotopyRel p.val g (∂I^d)) :
    (∀ y, (liftRep A B h b p g hg H).val y = ⟨g y, hg y⟩) ∧
      (∀ y ∈ ∂I^d, (liftRep A B h b p g hg H).val y ∈ BA A B) ∧
      (∀ y ∈ ⊔I^d, (liftRep A B h b p g hg H).val y = (bA A B h b).val) ∧
      (∀ y, (iRep A B h b d (liftRep A B h b p g hg H)).val y = g y) ∧
      (∀ x, liftHtpy A B h b p g hg H x = H x) ∧
      Imap A B h b d ⟦liftRep A B h b p g hg H⟧ = ⟦p⟧ :=
  ⟨fun _ => rfl, (liftRep A B h b p g hg H).property.1, (liftRep A B h b p g hg H).property.2,
    fun _ => rfl, fun _ => rfl, by
      show (⟦iRep A B h b d (liftRep A B h b p g hg H)⟧ : π_rel d X B b) = ⟦p⟧
      exact Quotient.sound (RelGenLoop.Homotopic.symm ⟨liftHtpy A B h b p g hg H⟩)⟩

/-- **Middle kernel = image**, pointwise, in every positive degree `d = m + 1`, under the
supplied compression implication for `N = (X, A, a)`. -/
theorem middle_iff (hc : Compression A (aPt A B h b)) (m : ℕ) (x : π_rel (m + 1) X B b) :
    Qmap A B h b (m + 1) x = ⟦RelGenLoop.const⟧ ↔ ∃ y, Imap A B h b (m + 1) y = x := by
  constructor
  · induction x using Quotient.inductionOn with
    | h p =>
      intro hx
      obtain ⟨g, hg, ⟨H⟩⟩ := hc (m + 1) (qRep A B h b (m + 1) p) hx
      exact ⟨_, (liftRep_spec A B h b p g hg H).2.2.2.2.2⟩
  · rintro ⟨y, rfl⟩
    exact StableAdams.GammaSpaceHomotopyTheory.TwoSidedGrothendieckInvariance.NestedZero.QI_eq_const A B h b m y

end Middle

end StableAdams.GammaSpaceHomotopyTheory.SimplicialIndexBarEvaluation.NestedKernel

end
