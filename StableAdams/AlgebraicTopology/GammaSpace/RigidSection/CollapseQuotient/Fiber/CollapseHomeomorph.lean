module

public import StableAdams.AlgebraicTopology.SimplicialSet.Realization.SingularCounit.CollapsedFiniteUnion
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory Limits Topology StableAdams.ArithmeticFractureSquare.NDR StableAdams.SimplicialSpaceRealization
open StableAdams.ArithmeticFractureSquare.StrictFibreGluing

noncomputable section
universe u

namespace StableAdams.ArithmeticFractureSquare.CanonicalFibreSource

variable {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
  (e : X ≃ₜ Y) (A : Set X) (B : Set Y) (h : ∀ x, x ∈ A ↔ e x ∈ B)

def collapseHomeoMap : C(pushP (collapseAttach X A), pushP (collapseAttach Y B)) :=
  ⟨Pushout.desc (fun x => Pushout.inB (collapseAttach Y B) (e x))
    (Pushout.inX (collapseAttach Y B)) (fun x =>
      Pushout.inB_eq_inX (f := collapseAttach Y B) ⟨e x.1, (h x.1).1 x.2⟩),
    Pushout.continuous_of ((Pushout.inB _).continuous.comp e.continuous)
      (Pushout.inX _).continuous⟩

theorem collapseHomeoMap_left (x : X) :
    collapseHomeoMap e A B h (Pushout.inB _ x) = Pushout.inB _ (e x) := rfl

theorem collapseHomeoMap_point (x : PUnit.{u + 1}) :
    collapseHomeoMap e A B h (Pushout.inX _ x) = Pushout.inX _ x := rfl

include h in
theorem inverse_carrier (y : Y) : y ∈ B ↔ e.symm y ∈ A := by
  rw [h, Homeomorph.apply_symm_apply]

def collapseHomeo : pushP (collapseAttach X A) ≃ₜ pushP (collapseAttach Y B) where
  toFun := collapseHomeoMap e A B h
  invFun := collapseHomeoMap e.symm B A (inverse_carrier e A B h)
  left_inv z := by
    induction z using Pushout.ind with
    | hB x => change Pushout.inB _ (e.symm (e x)) = _; rw [Homeomorph.symm_apply_apply]
    | hX x => rfl
  right_inv z := by
    induction z using Pushout.ind with
    | hB y => change Pushout.inB _ (e (e.symm y)) = _; rw [Homeomorph.apply_symm_apply]
    | hX x => rfl
  continuous_toFun := (collapseHomeoMap e A B h).continuous
  continuous_invFun := (collapseHomeoMap e.symm B A (inverse_carrier e A B h)).continuous

theorem collapseHomeo_left (x : X) :
    collapseHomeo e A B h (Pushout.inB _ x) = Pushout.inB _ (e x) := rfl

theorem collapseHomeo_point (x : PUnit.{u + 1}) :
    collapseHomeo e A B h (Pushout.inX _ x) = Pushout.inX _ x := rfl

end StableAdams.ArithmeticFractureSquare.CanonicalFibreSource
