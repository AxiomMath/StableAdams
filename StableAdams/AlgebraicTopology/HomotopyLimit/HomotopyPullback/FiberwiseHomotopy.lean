module

public import StableAdams.AlgebraicTopology.HomotopyLimit.HomotopyPullback.Basic
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Homotopy cartesian squares through the comparison map

Convention `StableAdams.GammaSpaceHomotopyTheory.ProperModelDerivedPullback.sSetFact`.

`isHC_iff_weq`: a square `pa : P ⟶ A`, `pb : P ⟶ B`, `a : A ⟶ D`, `b : B ⟶ D` is homotopy cartesian
iff its comparison `P ⟶ A ×_D B^f` to the selected Kan replacement of `b` is a weak equivalence.
-/

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory Simplicial HomotopicalAlgebra

noncomputable section

namespace StableAdams.SectionedFibrationClassification.FracQ

universe u

attribute [local instance] StableAdams.GammaSpaceHomotopyTheory.KanQuillen.modelCategory

open StableAdams.GammaSpaceHomotopyTheory.ProperModelDerivedPullback

theorem isHC_iff_weq {A B D P : SSet.{u}} (a : A ⟶ D) (b : B ⟶ D) (pa : P ⟶ A) (pb : P ⟶ B)
    (w : pa ≫ a = pb ≫ b) :
    IsHomotopyCartesian sSetFact a b pa pb w ↔ StableAdams.GammaSpaceHomotopyTheory.SSetW.IsWeakEquivalence (comparison sSetFact a b pa pb w) := by
  rw [IsHomotopyCartesian, ← StableAdams.GammaSpaceHomotopyTheory.KanQuillen.weakEquivalence_iff, weakEquivalence_iff]

end StableAdams.SectionedFibrationClassification.FracQ
