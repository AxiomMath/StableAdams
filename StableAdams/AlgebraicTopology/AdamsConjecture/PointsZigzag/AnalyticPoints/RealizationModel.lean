module

public import StableAdams.AlgebraicTopology.AdamsConjecture.EtaleComparison.FunctorialDiagram
import StableAdams.AlgebraicTopology.AdamsConjecture.DiskModel.TopologicalSection.Basic
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# From the levelwise analytic model to the realization model

On the locally-finite-type domain, two analytic models of a simplicial `ℂ`-scheme `X` are in play:

* the levelwise diagonal singular model `diag Sing X^{an}` (`diagF C = ι ⋙ (singBisimp ⋙ diag) ⋙ C ⋙ ULift`, the
  `ℂ`-form of the analytic model `E0an`);
* the realization model `Sing |X^{an}|` (`singularAnalyticRealization C`, the source of `zigzag2` and `κ₂`).

`cNat C : diagF C ⟶ singularAnalyticRealization C` is the comparison `AnalyticMiddle.cMap` (the
adjoint of `qZ`), natural by `cMap_natural`, pushed through `C ⋙ ULift`. When the analytic
simplicial space `X^{an}` is CGWH and proper (the exact hypotheses of `isWeak_qZ`), `cMap X` is a
weak equivalence (`weq_cMap`).
-/

open CategoryTheory Limits Opposite Simplicial StableAdams.GammaSpaceHomotopyTheory StableAdams.ConnectiveComplexKTheory.GammaSpaceRigidSections AlgebraicGeometry
open StableAdams.AlgebraicPermutativeCategories StableAdams.AlgebraicPermutativeCategories.FullDomain StableAdams.AlgebraicPermutativeCategories.GradedPermCat StableAdams.AlgebraicPermutativeCategories.EtGamma
open StableAdams.EtaleHomotopyType StableAdams.EtaleHomotopyType.RigidNerveEtaleComparison StableAdams.EtaleHomotopyType.AnalyticMiddle

noncomputable section

namespace StableAdams.ArithmeticFractureSquare.PointNerve

set_option maxHeartbeats 4000000

/-- The levelwise analytic diagonal singular model, on the locally-finite-type domain. -/
abbrev diagF (C : SSet.{0} ⥤ SSet.{0}) : LFTSimp ⥤ SSet.{1} :=
  IsLFT.ι ⋙ (singBisimp ⋙ bisimplicialDiag) ⋙ C ⋙ SSet.uliftFunctor.{1, 0}

/-- **The comparison `diag Sing X^{an} ⟶ Sing |X^{an}|`, as a transformation of the models.** -/
def cNat (C : SSet.{0} ⥤ SSet.{0}) : diagF C ⟶ singularAnalyticRealization C where
  app A := SSet.uliftFunctor.{1, 0}.map (C.map (cMap A.obj))
  naturality {A B} f := by
    have h : (singBisimp ⋙ bisimplicialDiag).map f.hom ≫ cMap B.obj =
        cMap A.obj ≫ TopCat.toSSet.map (TopCat.ofHom (StableAdams.SimplicialSpaceRealization.map (Functor.whiskerRight f.hom ptFunctor))) :=
      (cMap_natural (X := B.obj) f.hom).symm
    exact ((C ⋙ SSet.uliftFunctor.{1, 0}).map_comp _ _).symm.trans
      ((congrArg (C ⋙ SSet.uliftFunctor.{1, 0}).map h).trans ((C ⋙ SSet.uliftFunctor.{1, 0}).map_comp _ _))

/-- **`cMap` is a weak equivalence** for a CGWH proper analytic simplicial space. -/
theorem weq_cMap (X : SimplicialObject (Over SpecC)) (hZ : StableAdams.SimplicialSpaceRealization.IsCGWHSimplicial (Zan X))
    (hP : StableAdams.SimplicialSpaceRealization.IsProperSimplicialSpace (Zan X)) : SSetW.IsWeakEquivalence (cMap X) :=
  StableAdams.ArithmeticFractureSquare.ModP.Et.weq_mayLeg (Zan X) (StableAdams.SimplicialSpaceRealization.isWeak_qZ hZ hP)

variable (p : ℕ) [Fact p.Prime]

end StableAdams.ArithmeticFractureSquare.PointNerve
