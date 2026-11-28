module

public import StableAdams.AlgebraicTopology.Spectra.Homology.LongExactSequence.Boundary
public import StableAdams.AlgebraicTopology.Picard.InvertibleSpectra.SphereHomology
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Stable homotopy groups along stable equivalences and suspension

All groups are the true (derived) stable homotopy groups `π_n = trueGroups n` of the native model.

* `trueE`, `qTrueE`: `π_n` of a stable equivalence, and of the replacement arrow `QX ⟶ X`, as
  additive equivalences;
* **`suspTrueEquiv`**: `π_n(ΣA) ≃+ π_{n-1}(A)` for the actual internal suspension of a cofibrant `A`
  (`suspH`, `Φ0`, `σ`).
-/

open CategoryTheory Limits MonoidalCategory MorphismProperty HomotopicalAlgebra MonObj

set_option backward.isDefEq.respectTransparency false

attribute [-instance] CategoryTheory.catToReflQuiver

noncomputable section

namespace StableAdams.PLocalPicardGroup.InvertibleSpectra

open StableAdams.AlgebraicPermutativeCategories.SimplicialSymmetricSpectra StableAdams.SectionedFibrationClassification.SymStab StableAdams.ConnectiveComplexKTheory.SymStab StableAdams.ConnectiveComplexKTheory.ModStab
open StableAdams.MonoidalStableHomotopyCategory StableAdams.SectionedFibrationClassification.CWedge StableAdams.SymmetricMonoidalLocalization.CentralMonoidal
open StableAdams.SymmetricMonoidalLocalization.DerivedSymmetric StableAdams.AlgebraicPermutativeCategories.CoefProduct StableAdams.AlgebraicPermutativeCategories.CoefProduct.Ho
open StableAdams.SectionedFibrationClassification.SymSp StableAdams.SectionedFibrationClassification.SymSp.ProjLevel StableAdams.AlgebraicPermutativeCategories.CoefProduct.CofBdry StableAdams.IntervalObjectMappingCone
open StableAdams.GammaSpaceHomotopyTheory.Spectrum (stableN0 stableS0)

/-- True groups of a stable equivalence, additively. -/
def trueE (n : ℤ) {X Y : SymmetricSpectrum} (w : X ⟶ Y) (hw : WOmega w) :
    ((trueGroups n).obj X : Type) ≃+ ((trueGroups n).obj Y : Type) :=
  AddEquiv.ofBijective ((trueGroups n).map w).hom (Hom.trueGroups_bij w hw n)

/-- `π_n(QX) ≃+ π_n X` along the replacement arrow. -/
def qTrueE (n : ℤ) (X : SymmetricSpectrum) :
    ((trueGroups n).obj (cofRep.obj X) : Type) ≃+ ((trueGroups n).obj X : Type) :=
  trueE n (cofRepπ.app X) (q_WOmega X)

/-- **`π_n(ΣA) ≃+ π_{n-1}(A)`** for the actual internal suspension of a cofibrant `A`. -/
def suspTrueEquiv (n : ℤ) (A : CofSp) :
    ((trueGroups (n + 1)).obj (SA A).obj : Type) ≃+ ((trueGroups n).obj A.obj : Type) :=
  (((Φ0 (n + 1) (SA A)).symm.trans (pE (n + 1) (suspH A))).trans (σE n (ob A)).symm).trans (Φ0 n A)

end StableAdams.PLocalPicardGroup.InvertibleSpectra
