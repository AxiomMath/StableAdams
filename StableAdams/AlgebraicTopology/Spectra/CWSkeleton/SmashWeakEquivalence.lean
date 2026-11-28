module

public import StableAdams.AlgebraicTopology.Spectra.Homology.ExternalProduct.HomotopyGroups
public import StableAdams.AlgebraicTopology.Spectra.Homology.ExternalProduct.Biadditive
public import StableAdams.AlgebraicTopology.Spectra.Symmetric.Free.LevelEquivalence
public import StableAdams.AlgebraicTopology.Spectra.Symmetric.StableEquivalence.CofibrantDetection
public import StableAdams.AlgebraicTopology.Spectra.Symmetric.StableModelStructure.Basic
public import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Smashing with the free spectrum of a weak equivalence

* **`smash_WOmega`**: for cofibrant `E` and a pointed weak equivalence `f` of simplicial sets,
  `E ◁ F₀ f` is a stable equivalence;
* `sub_Phi`: `π_q X` vanishes iff the homotopy group `(trueGroups q).obj X` does.
-/

open CategoryTheory Limits MonoidalCategory Simplicial Topology Set
open StableAdams.AlgebraicPermutativeCategories.SimplicialSymmetricSpectra StableAdams.SectionedFibrationClassification.SymSp StableAdams.SymmetricMonoidalLocalization.DerivedSymmetric
open HomotopicalAlgebra StableAdams.SectionedFibrationClassification.SymStab
open StableAdams.AlgebraicPermutativeCategories.CoefProduct StableAdams.AlgebraicPermutativeCategories.CoefProduct.Ho
open scoped ZeroObject
open StableAdams.IntervalObjectMappingCone StableAdams.MonoidalStableHomotopyCategory StableAdams.SectionedFibrationClassification.CWedge

attribute [-instance] CategoryTheory.catToReflQuiver

noncomputable section

namespace StableAdams.ConnectiveComplexKTheory.CWTransport

section Transfer

/-- `E ◁ F₀ f` is a stable equivalence for a pointed weak equivalence `f`. -/
theorem smash_WOmega (E : CofSp) {K L : PointedSSet.{0}} (f : K ⟶ L) (w : StableAdams.GammaSpaceHomotopyTheory.SSetW.IsWeakEquivalence f.right) :
    WOmega (E.obj ◁ (freeSpectrum 0).map f) :=
  StableAdams.ConnectiveComplexKTheory.SymStab.whiskerLeft_WOmega_of_cof E.property _ (free_cof_initial 0 K) (free_cof_initial 0 L)
    (levelW_le_WOmega _ (StableAdams.ConnectiveComplexKTheory.SymStab.freeMap_levelW_of_weak 0 _ w))

theorem sub_Phi (q : ℤ) (X : CofSp) : Subsingleton (piH q (ob X)) ↔ Subsingleton ((trueGroups q).obj X.obj) :=
  (Φ0 q X).toEquiv.subsingleton_congr

end Transfer

end StableAdams.ConnectiveComplexKTheory.CWTransport
