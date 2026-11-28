module

public import StableAdams.AlgebraicTopology.AdamsConjecture.DiskModel.SegalProjection.InsideSupport
public import StableAdams.AlgebraicTopology.AdamsConjecture.FractureSquare.SectionedFibration.FiberType.TopologicalGL
import StableAdams.AlgebraicTopology.AdamsConjecture.DiskModel.TopologicalSection.RigidLiftNormalized
import StableAdams.Tactic.Extensions

@[expose] public section

attribute [local irreducible] StableAdams.AlgebraicPermutativeCategories.bisimplicialDiag StableAdams.SectionedFibrationClassification.ContArrowCat.internalNerve TopCat.toSSet StableAdams.SectionedFibrationClassification.ContArrowFunctor.nerveMap StableAdams.AlgebraicPermutativeCategories.realizedData StableAdams.AlgebraicPermutativeCategories.BlockPres.oIFiber

open CategoryTheory Simplicial StableAdams.GammaSpaceHomotopyTheory StableAdams.ConnectiveComplexKTheory StableAdams.ConnectiveComplexKTheory.GammaSpaceRigidSections StableAdams.AlgebraicPermutativeCategories StableAdams.AlgebraicPermutativeCategories.FullDomain
  StableAdams.AlgebraicPermutativeCategories.GradedPermCat StableAdams.SectionedFibrationClassification StableAdams.SectionedFibrationClassification.RigidSubset
open StableAdams.ConnectiveComplexKTheory.AlgebraMay StableAdams.ConnectiveComplexKTheory.AlgebraMay.RealizedMay StableAdams.ConnectiveComplexKTheory.AlgebraMay.RealizedPointed
  StableAdams.ConnectiveComplexKTheory.AlgebraMay.RealizedReset StableAdams.ConnectiveComplexKTheory.GammaBar
open StableAdams.ArithmeticFractureSquare.ModP.Et StableAdams.ArithmeticFractureSquare.DiskSphere StableAdams.GammaSpaceHomotopyTheory.Bisimplicial StableAdams.ArithmeticFractureSquare.FdCoord

open StableAdams.ArithmeticFractureSquare.RigidReedyU.GLTop StableAdams.EtaleHomotopyType StableAdams.EtaleHomotopyType.RigidNerveEtaleComparison AnalyticMiddle

/-!
# The comparison zigzag `E(I, S) ← glMayU S → GU(WtopGL)(S)` at the Segal projections

For the Segal projection `d_s = FinPt.proj n s : 𝐧 → 𝟏`:

* `mayProjU`: the common middle map, the realized `realFdS` for `d_s` on `glMayU` (transported along
  `vecI_push`, `nz_imageRS`);
* **`mayCmp_proj_sq`** (for `s ∈ S`): the D-side comparison `glMayU → E(I, S)` intertwines `mayProjU` with the
  singleton projection `rigidProjGL` (`cmpDH_proj_nerve`);
* **`glMayGU_proj_sq`** (positive source and pushed grade): `glMayToGU` intertwines `mayProjU` with the actual Γ-lift
  of `glDiskRigidSections (singularAnalyticRealization 𝟭)` along `d_s` (`glMayToGU_lift`).

Both horizontal legs are weak equivalences (`weq_glMayU_rigidGL`; `weq_glMayToGU` at a positive grade),
so these are the squares through
which clause (2) of the sectioned fibration conditions moves from the actual bundle to the topological `GL(𝒟)` object.
-/

noncomputable section
namespace StableAdams.ArithmeticFractureSquare.FdCoord

variable {n : ℕ} (I : Vec n) (U : RS n) (s : Fin n)

/-- The common middle map of the projection zigzag: the realized `realFdS` for `d_s` on `glMayU`. -/
abbrev mayProjU : glMayU (I := I) U ⟶
    glMayU (I := MonoidGamma.push (FinPt.proj n s) I) (imageRS (FinPt.proj n s) I U) :=
  SSet.uliftFunctor.{1, 0}.map (fdJ (vecI I) (toPtMap (FinPt.proj n s)) (nz U.carrier)).singNerveMap ≫
    SSet.uliftFunctor.{1, 0}.map (eqToHom (congrArg ContArrowCat.singNerve (actJ_proj_eq I U s)))

/-- **The rigid side of the projection zigzag**: `glMayU S → E(I, S)` intertwines `mayProjU` with the
singleton projection `d_s` (for `s ∈ S`). -/
theorem mayCmp_proj_sq (hs : s ∈ nz U.carrier) :
    mayCmpU I U ≫ SSet.uliftFunctor.{1, 0}.map (rigidProjGL (I := Iv I) (Sv U) s) =
      mayProjU I U s ≫ mayCmpU (MonoidGamma.push (FinPt.proj n s) I) (imageRS (FinPt.proj n s) I U) ≫
        SSet.uliftFunctor.{1, 0}.map (eqToHom (congrArg ContArrowCat.singNerve (rigidGL_proj_eq I U s hs))) := by
  have e := congrArg (SSet.uliftFunctor.{1, 0}.map) (cmpDH_proj_nerve I U s hs)
  simp only [Functor.map_comp] at e
  exact e.symm.trans (Category.assoc _ _ _).symm

/-- **The `GL^{top}` side of the projection zigzag**: `glMayToGU` intertwines `mayProjU` with the actual Γ-lift
`glDiskRigidSections (singularAnalyticRealization 𝟭)` along `d_s` (positive source and pushed grade). -/
theorem glMayGU_proj_sq (eT : Vtx (singularAnalyticRealization (𝟭 SSet.{0}))) (hc : ¬ I = zv (StableAdams.GammaSpaceHomotopyTheory.FinPt.of n))
    (hc' : ¬ MonoidGamma.push (FinPt.proj n s) I = zv (StableAdams.GammaSpaceHomotopyTheory.FinPt.of 1)) :
    glMayToGU U hc ≫ (glDiskRigidSections (singularAnalyticRealization (𝟭 SSet.{0})) eT).X.lift (FinPt.proj n s) I U =
      mayProjU I U s ≫ glMayToGU (imageRS (FinPt.proj n s) I U) hc' := by
  have h := glMayToGU_lift eT (FinPt.proj n s) I U hc hc'
  erw [Functor.map_comp] at h
  exact h

end StableAdams.ArithmeticFractureSquare.FdCoord
