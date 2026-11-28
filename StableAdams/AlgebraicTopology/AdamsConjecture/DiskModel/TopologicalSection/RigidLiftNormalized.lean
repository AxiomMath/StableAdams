module

public import StableAdams.AlgebraicTopology.AdamsConjecture.DiskModel.ArithmeticInputs.RealizedMayModel
public import StableAdams.AlgebraicTopology.AdamsConjecture.DiskModel.TopologicalSection.GammaNaturality
import Mathlib.Tactic.TypeStar
import StableAdams.AlgebraicTopology.AdamsConjecture.DiskModel.TopologicalSection.RigidLiftMayMap
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory Simplicial StableAdams.GammaSpaceHomotopyTheory StableAdams.ConnectiveComplexKTheory.GammaSpaceRigidSections StableAdams.AlgebraicPermutativeCategories StableAdams.AlgebraicPermutativeCategories.FullDomain
  StableAdams.AlgebraicPermutativeCategories.GradedPermCat StableAdams.AlgebraicPermutativeCategories.EtGamma
open StableAdams.EtaleHomotopyType StableAdams.EtaleHomotopyType.RigidNerveEtaleComparison AnalyticMiddle StableAdams.GammaSpaceHomotopyTheory.Bisimplicial StableAdams.SectionedFibrationClassification
  StableAdams.SectionedFibrationClassification.RigidSubset
open StableAdams.ConnectiveComplexKTheory.AlgebraMay StableAdams.ConnectiveComplexKTheory.AlgebraMay.RealizedMay StableAdams.ConnectiveComplexKTheory.AlgebraMay.RealizedPointed
  StableAdams.ConnectiveComplexKTheory.AlgebraMay.RealizedReset

/-!
# `glMayToGU` is natural for the actual rigid lifts of `glDiskRigidSections (singularAnalyticRealization 𝟭)` between positive grades

* `collapseIso_inv_map`, `sq2` (generic);
* `glDiskRigidSections_lift_eq`: the actual lift of `glDiskRigidSections (singularAnalyticRealization 𝟭)` is the collapse of the universe-one lift `liftP` of `WtopGL`;
* **`glMayToGU_lift`**: for `I` and `d_* I` positive, `glMayToGU` carries the actual lift `X.lift d I U` to the
  universe-one singular nerve of realized pointed May functor `realFdS`, followed by the grading cast.
-/

noncomputable section

namespace StableAdams.ArithmeticFractureSquare.ModP.Et

/-- The collapse identification is natural for collapse maps (generic). -/
theorem collapseIso_inv_map {c c' : Prop} (h : c → c') (hc : ¬ c) (hc' : ¬ c') {X Y : SSet.{1}} (f : X ⟶ Y) :
    (collapseIsoOfNot hc X).inv ≫ StableAdams.AlgebraicPermutativeCategories.FullDomain.collapseMap h f = f ≫ (collapseIsoOfNot hc' Y).inv := rfl

/-- Pasting (generic). -/
theorem sq2 {𝒞 : Type*} [Category 𝒞] {A' A C C' B E : 𝒞} {a : A' ⟶ A} {c₁ : A ⟶ C} {L : C ⟶ C'}
    {M : A ⟶ E} {c₂ : E ⟶ C'} {b : A' ⟶ B} {k : B ⟶ E} (h₁ : c₁ ≫ L = M ≫ c₂) (h₂ : a ≫ M = b ≫ k) :
    (a ≫ c₁) ≫ L = b ≫ k ≫ c₂ := by
  rw [Category.assoc, h₁, ← Category.assoc, h₂, Category.assoc]

set_option maxHeartbeats 0 in
/-- **The actual lift of `glDiskRigidSections (singularAnalyticRealization 𝟭)`** is the collapse of the universe-one lift of `WtopGL`. -/
theorem glDiskRigidSections_lift_eq (eT : Vtx (singularAnalyticRealization (𝟭 SSet.{0}))) {m n : ℕ} (d : FinPt.of m ⟶ FinPt.of n) (I : Vec m)
    (U : RS m) :
    (glDiskRigidSections (singularAnalyticRealization (𝟭 SSet.{0})) eT).X.lift d I U =
      StableAdams.AlgebraicPermutativeCategories.FullDomain.collapseMap (fun h => (congrArg (MonoidGamma.push d) h).trans (push_zv d))
        (SSet.uliftFunctor.{1, 0}.map
          (liftP lftC Wtop (lft_hR fixedDGL goodFactors_DGL) (basepointFixed_DGL specC) d I U)) := rfl

set_option maxHeartbeats 0 in
/-- **`glMayToGU` is natural for the actual rigid lifts** between positive grades. -/
theorem glMayToGU_lift (eT : Vtx (singularAnalyticRealization (𝟭 SSet.{0}))) {m n : ℕ} (d : FinPt.of m ⟶ FinPt.of n) (I : Vec m)
    (U : RS m) (hc : ¬ I = zv (StableAdams.GammaSpaceHomotopyTheory.FinPt.of m))
    (hc' : ¬ MonoidGamma.push d I = zv (StableAdams.GammaSpaceHomotopyTheory.FinPt.of n)) :
    glMayToGU U hc ≫ (glDiskRigidSections (singularAnalyticRealization (𝟭 SSet.{0})) eT).X.lift d I U =
      SSet.uliftFunctor.{1, 0}.map (diag.map (StableAdams.SimplicialSpaceRealization.singMap (fdJ (vecI I) (toPtMap d) (nz U.carrier)).nerveMap) ≫
        eqToHom (by rw [vecI_push d I, nz_imageRS d I U])) ≫ glMayToGU (imageRS d I U) hc' := by
  have h2 : SSet.uliftFunctor.{1, 0}.map (glMayToTop m I U) ≫ SSet.uliftFunctor.{1, 0}.map
        (liftP lftC Wtop (lft_hR fixedDGL goodFactors_DGL) (basepointFixed_DGL specC) d I U) =
      SSet.uliftFunctor.{1, 0}.map (diag.map (StableAdams.SimplicialSpaceRealization.singMap (fdJ (vecI I) (toPtMap d) (nz U.carrier)).nerveMap) ≫
        eqToHom (by rw [vecI_push d I, nz_imageRS d I U])) ≫
        SSet.uliftFunctor.{1, 0}.map (glMayToTop n (MonoidGamma.push d I) (imageRS d I U)) := by
    rw [← Functor.map_comp, ← Functor.map_comp, glMayToTop_lift, Category.assoc]
  rw [glDiskRigidSections_lift_eq]
  exact sq2 (collapseIso_inv_map _ hc hc' _) h2

end StableAdams.ArithmeticFractureSquare.ModP.Et
