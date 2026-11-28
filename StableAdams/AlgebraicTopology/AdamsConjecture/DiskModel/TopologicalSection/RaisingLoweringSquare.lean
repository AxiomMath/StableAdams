module

public import StableAdams.AlgebraicTopology.AdamsConjecture.DiskModel.TopologicalSection.RaisingLoweringMap
public import StableAdams.AlgebraicTopology.AdamsConjecture.DiskModel.TopologicalSection.SectionFunctor
public import StableAdams.AlgebraicTopology.AdamsConjecture.DiskModel.TopologicalSection.SectionFunctorRaisingLowering
public import StableAdams.Tactic.Extensions

@[expose] public section

attribute [local irreducible] StableAdams.AlgebraicPermutativeCategories.bisimplicialDiag

/-!
# The assembled raising/lowering squares stated with `topGLMayIso`

`topGLMayIso_glIsoW`: the identification `topGLMayIso` is, definitionally, the natively typed
identification `glIsoW`; hence **`topGLMayIso_raise_sq`**, **`topGLMayIso_lower_sq`**: the actual
raising/lowering maps of the topological `GL(𝒟)` sections correspond under `topGLMayIso` to `Sing Q`
of the nerves of the realized `realRaise` / `realLower`.
-/

open CategoryTheory Limits Opposite Simplicial StableAdams.GammaSpaceHomotopyTheory StableAdams.ConnectiveComplexKTheory.GammaSpaceRigidSections AlgebraicGeometry MonoidalCategory
open StableAdams.AlgebraicPermutativeCategories StableAdams.AlgebraicPermutativeCategories.FullDomain StableAdams.AlgebraicPermutativeCategories.GradedPermCat StableAdams.AlgebraicPermutativeCategories.EtGamma
open StableAdams.EtaleHomotopyType StableAdams.EtaleHomotopyType.RigidNerveEtaleComparison AnalyticMiddle StableAdams.GammaSpaceHomotopyTheory.Bisimplicial
open StableAdams.ArithmeticFractureSquare.ModP.Et.Straighten StableAdams.ArithmeticFractureSquare.ModP
 StableAdams.ArithmeticFractureSquare.PathModels
open CategoryTheory Simplicial StableAdams.GammaSpaceHomotopyTheory StableAdams.ConnectiveComplexKTheory.GammaSpaceRigidSections StableAdams.AlgebraicPermutativeCategories StableAdams.AlgebraicPermutativeCategories.FullDomain
  StableAdams.AlgebraicPermutativeCategories.GradedPermCat
open StableAdams.EtaleHomotopyType AnalyticMiddle StableAdams.ArithmeticFractureSquare.CompactTest StableAdams.ArithmeticFractureSquare.CWHEP StableAdams.GammaSpaceHomotopyTheory.Bisimplicial
open StableAdams.ConnectiveComplexKTheory.AlgebraMay StableAdams.ConnectiveComplexKTheory.AlgebraMay.RealizedMay StableAdams.ConnectiveComplexKTheory.AlgebraMay.RealizedPointed
  StableAdams.ConnectiveComplexKTheory.AlgebraMay.RealizedReset StableAdams.SectionedFibrationClassification StableAdams.SectionedFibrationClassification.RigidSubset

noncomputable section

namespace StableAdams.ArithmeticFractureSquare.ModP.Et

variable {n : ℕ} (I : Vec n)

theorem topGLMayIso_glIsoW (S : RS n) : topGLMayIso n I S = glIsoW I S := rfl

/-- **The assembled raising square of `topGLMayIso`.** -/
theorem topGLMayIso_raise_sq {S T : RS n} (h : S.carrier ⊆ T.carrier) :
    (WtopGL n I).map (incl h) ≫ (topGLMayIso n I T).hom =
      (topGLMayIso n I S).hom ≫ TopCat.toSSet.map (TopCat.ofHom (raiseΦ I h)) := by
  rw [topGLMayIso_glIsoW, topGLMayIso_glIsoW]
  exact WtopGL_raise_sq I h

/-- **The assembled lowering square of `topGLMayIso`.** -/
theorem topGLMayIso_lower_sq {S T : RS n} (h : T.carrier ⊆ S.carrier) :
    (WtopGL n I).map (retr h) ≫ (topGLMayIso n I T).hom =
      (topGLMayIso n I S).hom ≫ TopCat.toSSet.map (TopCat.ofHom (lowerΦ I h)) := by
  rw [topGLMayIso_glIsoW, topGLMayIso_glIsoW]
  exact WtopGL_lower_sq I h

end StableAdams.ArithmeticFractureSquare.ModP.Et
