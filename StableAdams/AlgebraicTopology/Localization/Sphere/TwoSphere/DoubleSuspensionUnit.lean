module

public import StableAdams.AlgebraicTopology.Localization.Sphere.TwoSphere.SingularDiskQuotient
public import StableAdams.AlgebraicTopology.Spectra.CWSkeleton.CellSphere
public import StableAdams.AlgebraicTopology.Localization.Spectra.SuspensionSpectrum
public import StableAdams.AlgebraicTopology.Spectra.Homology.LongExactSequence.Boundary
public import StableAdams.AlgebraicTopology.Localization.StableHomotopyCategory.SphereCompact
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory MonoidalCategory Simplicial
open StableAdams.SectionedFibrationClassification StableAdams.AlgebraicPermutativeCategories.SimplicialSymmetricSpectra StableAdams.RetractiveCofiber.OrdinarySpanFibre
open StableAdams.ArithmeticFractureSquare.Serre StableAdams.ArithmeticFractureSquare.CWCat StableAdams.ArithmeticFractureSquare.SphereDegreeGen
open StableAdams.ArithmeticFractureSquare.ClassicalAdams.Stable StableAdams.ConnectiveComplexKTheory.SymStab.SphereRot
open StableAdams.ConnectiveComplexKTheory.CWTransport StableAdams.ConnectiveComplexKTheory.SingularSmash
open StableAdams.AlgebraicPermutativeCategories.KuSpectrumComparison StableAdams.AlgebraicPermutativeCategories.CoefProduct.Ho
open StableAdams.AlgebraicPermutativeCategories.CoefProduct.CofBdry StableAdams.PLocalPicardGroup.InvertibleSpectra
open StableAdams.SymmetricMonoidalLocalization.DerivedSymmetric StableAdams.SymmetricMonoidalLocalization.CentralMonoidal
open StableAdams.SectionedFibrationClassification.SymSp StableAdams.MonoidalStableHomotopyCategory

noncomputable section

namespace StableAdams.LocalizedTwoSphere.TwoSphereAdamsDegree

def theta2Degree (prime : ℕ) :
    (sigmaP prime).obj originalSphere ≅ (toP prime).obj (hoD.S (2 : ℤ)) :=
  (fzC ⋙ obPF prime).mapIso singSphereDisk ≪≫ (cellDegreeHP 1 prime).symm

def suspUnit2H : ob (SA (SA (𝟙_ CofSp))) ≅ hoD.S (2 : ℤ) :=
  suspH (SA (𝟙_ CofSp)) ≪≫
    whiskerLeftIso hoD.L (suspH (𝟙_ CofSp) ≪≫ whiskerLeftIso hoD.L εH.symm)

def theta2 (prime : ℕ) :
    (sigmaP prime).obj originalSphere ≅ obP prime (SA (SA (𝟙_ CofSp))) :=
  theta2Degree prime ≪≫
    ((toP prime).mapIso suspUnit2H.symm : (toP prime).obj (hoD.S (2 : ℤ)) ≅
      (toP prime).obj (ob (SA (SA (𝟙_ CofSp))))) ≪≫
    ((facP prime).app (SA (SA (𝟙_ CofSp))) :
      (toP prime).obj (ob (SA (SA (𝟙_ CofSp)))) ≅ obP prime (SA (SA (𝟙_ CofSp))))

end StableAdams.LocalizedTwoSphere.TwoSphereAdamsDegree
