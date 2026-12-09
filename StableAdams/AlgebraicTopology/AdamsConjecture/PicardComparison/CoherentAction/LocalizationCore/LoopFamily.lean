module

public import StableAdams.AlgebraicTopology.SphericalFibration.SelfEquivalence.LocalizedSuspensionSpectrum.Automorphism.Factorization
public import StableAdams.AlgebraicTopology.SimplicialNerve.EndomorphismBar.AutomorphismCoreAdjoint
import all StableAdams.AlgebraicTopology.SphericalFibration.SelfEquivalence.LocalizedSuspensionSpectrum.Automorphism.Factorization
import all StableAdams.AlgebraicTopology.SimplicialNerve.EndomorphismBar.AutomorphismCoreAdjoint
import StableAdams.AlgebraicTopology.SimplicialCategory.BifibrantComparison.Basic
import StableAdams.AlgebraicTopology.SimplicialNerve.Horn.InnerFiller

@[expose] public section

open CategoryTheory MonoidalCategory Simplicial Opposite SSet
open StableAdams.SectionedFibrationClassification StableAdams.SectionedFibrationClassification.Binerve StableAdams.SectionedFibrationClassification.FreeChain StableAdams.SectionedFibrationClassification.StrPrism
open StableAdams.SectionedFibrationClassification.Core StableAdams.SectionedFibrationClassification.MappingSpace StableAdams.SectionedFibrationClassification.CoherentMapRes
open StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.SimplicialModelFunctionComplex StableAdams.SmashingLocalization StableAdams.SectionedFibrationClassification.SymSp
open StableAdams.ConnectiveComplexKTheory.SymStab (centralModelStructure)
open StableAdams.PLocalStableAdamsConjecture.CoherentEndBar

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace StableAdams.EvenPicardSpectrum.MayRectification
open private Y from StableAdams.AlgebraicTopology.SphericalFibration.SelfEquivalence.LocalizedSuspensionSpectrum.Automorphism.Factorization
open private j I z x from StableAdams.AlgebraicTopology.SimplicialNerve.EndomorphismBar.AutomorphismCoreAdjoint
attribute [local instance] symSimplicial

private abbrev O (p : ℕ) := UniverseGeneralHammockComparison.HamEnrU.ULiftEnr (NativeCentralBifSpectrum p)

private instance kan (p : ℕ) (A B : O p) : KanComplex (Hm A B) :=
  letI := centralModelStructure p
  BifibrantLocalizationComparison.kan_UF (centralSMD p) A B

private instance qcat (p : ℕ) : (hcNerve.{1,1} (O p)).Quasicategory :=
  letI := centralModelStructure p
  CoherentHorn.hcNerve_quasicategory (O := O p) (BifibrantLocalizationComparison.kan_UF (centralSMD p))

variable (X : PtSSet.{1}) [∀ U : SimplexCategoryᵒᵖ, Small.{0} ((PtSSet.toSSet.obj X).obj U)]

def nativePositiveCentralCoreLoopFamily (p m : ℕ) :=
  letI := centralModelStructure p
  let B : O p := Y X p m
  letI := kan p B B
  letI := qcat p
  nativePositiveCentralEnrichedEndAutFactor X p m ≫
    (endHomIsoOneString (endAutObj B)).hom ≫ endSuspAdj (endAutObj B) (j B)

theorem nativePositiveCentralCoreLoopFamily_ambient (p m : ℕ) :
    letI := centralModelStructure p
    let B : O p := Y X p m
    letI := kan p B B
    letI := qcat p
    nativePositiveCentralCoreLoopFamily X p m ≫ fmapPost (I (O := O p)) (z B) (z B) ≫
      eqToHom (congrArg (fun t => FMap t t) (endAutBarToCore_ambient_vertex B)) =
        nativePositiveCentralEnrichedSingMap X p m ≫ cMap (x B) (x B) := by
  letI := centralModelStructure p
  let B : O p := Y X p m
  letI := kan p B B
  letI := qcat p
  unfold nativePositiveCentralCoreLoopFamily
  dsimp only
  simp only [Category.assoc]
  rw [endAutCoreMap_fmap, ← Category.assoc, nativePositiveCentralEnrichedEndAutFactor_ι]

end StableAdams.EvenPicardSpectrum.MayRectification
