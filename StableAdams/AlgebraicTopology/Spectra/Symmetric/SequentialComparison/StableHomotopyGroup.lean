module

public import Mathlib.CategoryTheory.Sites.LocalSite
public import StableAdams.AlgebraicTopology.Spectra.Sequential.StableHomotopyGroup.Product.Finite
public import StableAdams.AlgebraicTopology.Spectra.Symmetric.SequentialComparison.LeftAdjoint
public import StableAdams.AlgebraicTopology.Spectra.Symmetric.StableModelStructure.Defs
import StableAdams.AlgebraicTopology.Spectra.Symmetric.SequentialComparison.DerivedUnitCounit
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The all-integer stable-group comparison of `V ⊣ U`

For a sequential spectrum `X` and a stable fibrant replacement `j : V X ⟶ L` (`L` `J`-fibrant, so `U L` is a
level-Kan `Ω`-spectrum), the specified comparison of sequential stable homotopy groups

  `unitGroupMap j q := π_q^{seq}(η_X ≫ U j) : π_q X ⟶ π_q (U L)`,   `q : ℤ`,

* is an isomorphism for every integer `q` when `X` is strictly cofibrant and `j ∈ W_Ω`
  (`unitGroupMap_isIso`, from the derived unit; `unitGroupIso`);
* is natural in maps of replacements (`unitGroupMap_natural`).
-/

open CategoryTheory Limits

noncomputable section

namespace StableAdams.ConnectiveComplexKTheory.SymStab.VUGroups

open StableAdams.SectionedFibrationClassification.SymSp StableAdams.SectionedFibrationClassification.SymSp.VEnr StableAdams.SectionedFibrationClassification.SymStab
open StableAdams.GammaSpaceHomotopyTheory (Spectrum PtSSet)
open StableAdams.GammaSpaceHomotopyTheory.Spectrum (stableHomotopyGroupMap stableDiagramMap levelHom stableN0 stableS0 suspHom)
open StableAdams.AlgebraicPermutativeCategories.SimplicialSymmetricSpectra (SymmetricSpectrum)
open StableAdams.ConnectiveComplexKTheory.SymStab

attribute [-instance] CategoryTheory.catToReflQuiver

/-- **The stable-group comparison of the replacement unit** `π_q(η ≫ U j)`. -/
def unitGroupMap {X : Spectrum.{0}} {L : SymmetricSpectrum} (j : forgetSeqLeft.obj X ⟶ L) (q : ℤ) :
    X.stableHomotopyGroup q ⟶ (forgetSeq.obj L).stableHomotopyGroup q :=
  stableHomotopyGroupMap (forgetSeqAdj.unit.app X ≫ forgetSeq.map j) q

/-- **For every integer `q` the comparison is an isomorphism** (strictly cofibrant `X`, `j ∈ W_Ω`). -/
theorem unitGroupMap_isIso {X : Spectrum.{0}} (hX : Spectrum.IsStrictCofibration (initial.to X))
    {L : SymmetricSpectrum} (hL : J.rlp (terminal.from L)) (j : forgetSeqLeft.obj X ⟶ L) (hj : WOmega j)
    (q : ℤ) : IsIso (unitGroupMap j q) :=
  (UnitAsm.derivedUnit_iff X hL j hj).1 (VUEquiv.derivedUnit_cofibrant hX) q

/-- The group isomorphism `π_q X ≅ π_q (U L)`. -/
def unitGroupIso {X : Spectrum.{0}} (hX : Spectrum.IsStrictCofibration (initial.to X))
    {L : SymmetricSpectrum} (hL : J.rlp (terminal.from L)) (j : forgetSeqLeft.obj X ⟶ L) (hj : WOmega j)
    (q : ℤ) : X.stableHomotopyGroup q ≅ (forgetSeq.obj L).stableHomotopyGroup q :=
  @asIso _ _ _ _ (unitGroupMap j q) (unitGroupMap_isIso hX hL j hj q)

/-- **Naturality** in maps of replacements. -/
theorem unitGroupMap_natural {X X' : Spectrum.{0}} (f : X ⟶ X') {L L' : SymmetricSpectrum}
    (j : forgetSeqLeft.obj X ⟶ L) (j' : forgetSeqLeft.obj X' ⟶ L') (g : L ⟶ L')
    (hsq : j ≫ g = forgetSeqLeft.map f ≫ j') (q : ℤ) :
    unitGroupMap j q ≫ stableHomotopyGroupMap (forgetSeq.map g) q = stableHomotopyGroupMap f q ≫ unitGroupMap j' q := by
  rw [unitGroupMap, unitGroupMap, ← StableAdams.GammaSpaceHomotopyTheory.Spectrum.stableHomotopyGroupMap_comp,
    ← StableAdams.GammaSpaceHomotopyTheory.Spectrum.stableHomotopyGroupMap_comp]
  congr 1
  rw [Category.assoc, ← Functor.map_comp, hsq, Functor.map_comp, ← Category.assoc, ← Category.assoc]
  congr 1
  exact (forgetSeqAdj.unit.naturality f).symm

end StableAdams.ConnectiveComplexKTheory.SymStab.VUGroups
