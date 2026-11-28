module

public import Mathlib.CategoryTheory.Sites.LocalSite
public import StableAdams.AlgebraicTopology.Spectra.Symmetric.SequentialComparison.LeftAdjoint
public import StableAdams.AlgebraicTopology.Spectra.Symmetric.StableModelStructure.Defs
import StableAdams.AlgebraicTopology.Spectra.Symmetric.SequentialComparison.StableQuillenAdjunction
import StableAdams.AlgebraicTopology.Spectra.Symmetric.StableEquivalence.TwoOutOfThree
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Invariance of the derived unit of `V ⊣ U`

For a map `f : X ⟶ X'` of sequential spectra and stable fibrant replacements `j : V X ⟶ L`,
`j' : V X' ⟶ L'` (`W_Ω`, `J`-fibrant targets):

* `fibrantReplacement_map_exists`: if `j` is a `J`-cofibration, a comparison `g : L ⟶ L'` with
  `j ≫ g = V f ≫ j'` exists;
* **`derivedUnit_iff_of_square`**: if `f` is a Bousfield–Friedlander stable weak equivalence and `V f ∈ W_Ω`,
  then the derived unit `η_X ≫ U j` is stable weak iff `η_{X'} ≫ U j'` is (naturality of the actual unit
  `forgetSeqAdj.unit`, detection by `U` between fibrant objects, and two-out-of-three);
* `derivedUnit_iff_of_replacements`: the special case `f = 𝟙`, i.e. independence of the chosen fibrant
  replacement.
-/

open CategoryTheory Limits MorphismProperty

namespace StableAdams.ConnectiveComplexKTheory.SymStab

open StableAdams.AlgebraicPermutativeCategories.SimplicialSymmetricSpectra StableAdams.SectionedFibrationClassification.SymSp StableAdams.SectionedFibrationClassification.SymSp.ProjLevel StableAdams.SectionedFibrationClassification.SymSp.Inj
open StableAdams.SectionedFibrationClassification.SymStab

noncomputable section

attribute [-instance] CategoryTheory.catToReflQuiver

/-- A comparison of fibrant replacements exists when the source replacement is a `J`-cofibration. -/
theorem fibrantReplacement_map_exists {X X' : StableAdams.GammaSpaceHomotopyTheory.Spectrum.{0}} (f : X ⟶ X')
    {L L' : SymmetricSpectrum} (hL' : J.rlp (terminal.from L'))
    (j : forgetSeqLeft.obj X ⟶ L) (hj : J.rlp.llp j) (j' : forgetSeqLeft.obj X' ⟶ L') :
    ∃ g : L ⟶ L', j ≫ g = forgetSeqLeft.map f ≫ j' := by
  have := hj _ hL'
  have sq : CommSq (forgetSeqLeft.map f ≫ j') j (terminal.from L') (terminal.from L) :=
    ⟨terminal.hom_ext _ _⟩
  exact ⟨sq.lift, sq.fac_left⟩

/-- **Invariance of the derived unit** along stable weak maps `f` with `V f ∈ W_Ω`. -/
theorem derivedUnit_iff_of_square {X X' : StableAdams.GammaSpaceHomotopyTheory.Spectrum.{0}} (f : X ⟶ X')
    (hf : StableAdams.GammaSpaceHomotopyTheory.Spectrum.IsStableWeakEquivalence f) (hVf : WOmega (forgetSeqLeft.map f))
    {L L' : SymmetricSpectrum} (hL : J.rlp (terminal.from L)) (hL' : J.rlp (terminal.from L'))
    (j : forgetSeqLeft.obj X ⟶ L) (j' : forgetSeqLeft.obj X' ⟶ L') (hj : WOmega j) (hj' : WOmega j')
    (g : L ⟶ L') (hsq : j ≫ g = forgetSeqLeft.map f ≫ j') :
    StableAdams.GammaSpaceHomotopyTheory.Spectrum.IsStableWeakEquivalence (forgetSeqAdj.unit.app X ≫ forgetSeq.map j) ↔
      StableAdams.GammaSpaceHomotopyTheory.Spectrum.IsStableWeakEquivalence (forgetSeqAdj.unit.app X' ≫ forgetSeq.map j') := by
  have hg : WOmega g :=
    WOmega.of_precomp j g hj (by rw [hsq]; exact WOmega.comp_mem _ _ hVf hj')
  have hUg := (WOmega_iff_U_stable_of_fibrant g hL hL').1 hg
  have e : (forgetSeqAdj.unit.app X ≫ forgetSeq.map j) ≫ forgetSeq.map g =
      f ≫ (forgetSeqAdj.unit.app X' ≫ forgetSeq.map j') := by
    rw [Category.assoc, ← Functor.map_comp, hsq, Functor.map_comp, ← Category.assoc,
      ← Category.assoc]
    congr 1
    exact (forgetSeqAdj.unit.naturality f).symm
  constructor
  · intro h
    exact StableAdams.GammaSpaceHomotopyTheory.Spectrum.IsStableWeakEquivalence.of_comp_right hf (e ▸ h.comp hUg)
  · intro h
    exact StableAdams.GammaSpaceHomotopyTheory.Spectrum.IsStableWeakEquivalence.of_comp_left hUg (e ▸ hf.comp h)

/-- The derived unit does not depend on the chosen stable fibrant replacement. -/
theorem derivedUnit_iff_of_replacements (X : StableAdams.GammaSpaceHomotopyTheory.Spectrum.{0}) {L L' : SymmetricSpectrum}
    (hL : J.rlp (terminal.from L)) (hL' : J.rlp (terminal.from L'))
    (j : forgetSeqLeft.obj X ⟶ L) (j' : forgetSeqLeft.obj X ⟶ L') (hj : WOmega j) (hj' : WOmega j')
    (g : L ⟶ L') (hsq : j ≫ g = j') :
    StableAdams.GammaSpaceHomotopyTheory.Spectrum.IsStableWeakEquivalence (forgetSeqAdj.unit.app X ≫ forgetSeq.map j) ↔
      StableAdams.GammaSpaceHomotopyTheory.Spectrum.IsStableWeakEquivalence (forgetSeqAdj.unit.app X ≫ forgetSeq.map j') :=
  derivedUnit_iff_of_square (𝟙 X) (StableAdams.GammaSpaceHomotopyTheory.Spectrum.isStableWeakEquivalence_id X)
    (by rw [CategoryTheory.Functor.map_id]; exact WOmega.id_mem _) hL hL' j j' hj hj' g
    (by rw [CategoryTheory.Functor.map_id, Category.id_comp]; exact hsq)

end

end StableAdams.ConnectiveComplexKTheory.SymStab
