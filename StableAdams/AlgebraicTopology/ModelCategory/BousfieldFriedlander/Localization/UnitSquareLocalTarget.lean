module

public import StableAdams.AlgebraicTopology.ModelCategory.BousfieldFriedlander.Localization.PullbackResolution
import StableAdams.AlgebraicTopology.HomotopyLimit.HomotopyPullback.RightProper
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Unit squares over a target with weak unit

Generic ingredient of `sequential-spectra-stable-model` (fibrant-object clause), in the setting
`PuncturedCellRetraction.QLocalData` on a right proper model category: for `f : X ⟶ Y` with `η_Y` a weak
equivalence, the unit square of `f` is homotopy cartesian iff `η_X` is a weak equivalence
(`isHomotopyCartesian_unit_square_iff`).

Proof: compute the derived pullback with the chosen factorization `Q f = p ∘ j`
(`isHomotopyCartesian_iff_of_factorization`); the projection `Y ×_{QY} Z → Z` is the base change
of the weak map `η_Y` along the fibration `p`, hence weak by right properness, and the comparison
composed with it is `j ∘ η_X`; conclude by two-out-of-three.
-/

open CategoryTheory Limits MorphismProperty HomotopicalAlgebra

universe v u

namespace StableAdams.GammaSpaceHomotopyTheory.SequentialStableModelStructure

open StableAdams.GammaSpaceHomotopyTheory.ProperModelDerivedPullback StableAdams.GammaSpaceHomotopyTheory.PuncturedCellRetraction StableAdams.GammaSpaceHomotopyTheory.DegreewiseHammockComparison

variable {C : Type u} [Category.{v} C] [ModelCategory C] [IsLeftProper C] [IsRightProper C]
  (D : QLocalData C)

/-- **Unit squares over a target with weak unit.** If `η_Y` is weak then the unit square of
`f : X ⟶ Y` is homotopy cartesian iff `η_X` is weak. -/
theorem isHomotopyCartesian_unit_square_iff {X Y : C} (f : X ⟶ Y)
    (hY : WeakEquivalence (D.η.app Y)) :
    D.IsHomotopyCartesian (D.η.app Y) (D.Q.map f) f (D.η.app X) (unit_square D f) ↔
      WeakEquivalence (D.η.app X) := by
  let fu := D.factTrivCof.factorizationData (D.Q.map f)
  have : WeakEquivalence fu.i := (weakEquivalence_iff _).2 fu.hi.2
  have : Fibration fu.p := (fibration_iff _).2 fu.hp
  rw [QLocalData.IsHomotopyCartesian, isHomotopyCartesian_iff_of_factorization D.factTrivCof
    (D.η.app Y) (D.Q.map f) f (D.η.app X) (unit_square D f) fu.i fu.p fu.fac]
  have hsnd : WeakEquivalence (pullback.snd (D.η.app Y) fu.p) :=
    IsRightProper.weakEquivalence_of_isPullback (IsPullback.of_hasPullback (D.η.app Y) fu.p)
  rw [← weakEquivalence_postcomp_iff _ (pullback.snd (D.η.app Y) fu.p), pullback.lift_snd,
    weakEquivalence_postcomp_iff]

end StableAdams.GammaSpaceHomotopyTheory.SequentialStableModelStructure
