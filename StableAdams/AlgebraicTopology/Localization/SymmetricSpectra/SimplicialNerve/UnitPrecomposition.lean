module

public import StableAdams.AlgebraicTopology.Spectra.Symmetric.ModelStructure.LeftBousfieldLocalization
import StableAdams.AlgebraicTopology.SimplicialCategory.MappingComplexEdge
import StableAdams.AlgebraicTopology.Localization.SymmetricSpectra.LocalSphere
import StableAdams.AlgebraicTopology.Spectra.Symmetric.SequentialComparison.LeftAdjoint
import StableAdams.Tactic.Extensions

@[expose] public section

attribute [local irreducible] StableAdams.SectionedFibrationClassification.SymSp.RelSmash.relMonoidal StableAdams.SmashingLocalization.symSimplicial CategoryTheory.eHomEquiv

open CategoryTheory Limits MonoidalCategory MorphismProperty Opposite Simplicial SimplicialCategory
open StableAdams.AlgebraicPermutativeCategories.SimplicialSymmetricSpectra StableAdams.GammaSpaceHomotopyTheory StableAdams.SectionedFibrationClassification.SymSp StableAdams.SmashingLocalization

noncomputable section
namespace StableAdams.EvenPicardSpectrum.MayRectification

attribute [local instance] symSimplicial

private abbrev S := Lfree 0

/-- Precomposition with the actual central unit at the source. -/
abbrev centralNativeSourcePre (p : ℕ) (E Z : SymmetricSpectrum) :
    sHom (Lc p E) Z ⟶ sHom E Z :=
  ((sHomFunctor SymmetricSpectrum).map (centralUnit p E).op).app Z

private theorem centralVertex_square (p : ℕ) {A B : SymmetricSpectrum} (f : A ⟶ B) :
    eHomEquiv SSet.{0} ((LcFun p).map f) ≫ centralNativeSourcePre p A (Lc p B) =
      eHomEquiv SSet.{0} f ≫ ((sHomFunctor SymmetricSpectrum).obj (op A)).map (centralUnit p B) := by
  let f' : Lc p A ⟶ Lc p B := (LcFun p).map f
  have h : centralUnit p A ≫ f' = f ≫ centralUnit p B := ((centralUnitN p).naturality f).symm
  exact (MappingComplexComponents.eHomEquiv_comp_whiskerRight (centralUnit p A) f').trans
    ((congrArg (eHomEquiv SSet.{0}) h).trans
      (MappingComplexComponents.eHomEquiv_comp_whiskerLeft f (centralUnit p B)).symm)

end StableAdams.EvenPicardSpectrum.MayRectification
