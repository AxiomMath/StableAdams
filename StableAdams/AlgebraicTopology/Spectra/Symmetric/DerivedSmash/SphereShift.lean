module

public import StableAdams.AlgebraicTopology.Spectra.Symmetric.DerivedSmash.Cofibrant
public import StableAdams.AlgebraicTopology.Spectra.Symmetric.FilteredColimit.HomotopyColimit
public import StableAdams.AlgebraicTopology.Spectra.Symmetric.StableModelStructure.Defs
public import Mathlib.Tactic.Lemma
public import StableAdams.AlgebraicTopology.Spectra.Symmetric.MonoidAxiom.Stable
public import StableAdams.AlgebraicTopology.Spectra.Symmetric.StableEquivalence.TwoOutOfThree
public import StableAdams.AlgebraicTopology.Spectra.Symmetric.StableModelStructure.Basic
public import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Cofibrant replacement, `F₀C` and `F₁S⁰`

On the relative category `(SymmetricSpectrum, W_Ω)` with the functorial projective cofibrant
replacement `Q = cofRep`, `q = cofRepπ : Q ⟶ 𝟭` (Matrix, small object argument for `I`): `Q X`
is cofibrant (`isCof_Q`) and `q` is a stable weak equivalence (`q_WOmega`). `F0C` and `F1S` are
the free spectra `F₀C` and `F₁S⁰`.
-/

open CategoryTheory Limits MonoidalCategory MorphismProperty

set_option linter.style.haveILetI false

noncomputable section

namespace StableAdams.SymmetricMonoidalLocalization.DerivedSymmetric

open StableAdams.AlgebraicPermutativeCategories.SimplicialSymmetricSpectra StableAdams.SectionedFibrationClassification.SymSp StableAdams.SectionedFibrationClassification.SymSp.ProjLevel StableAdams.SectionedFibrationClassification.SymStab
 StableAdams.ConnectiveComplexKTheory.SymStab StableAdams.SymmetricMonoidalLocalization.StableMonoid

instance : WOmega.IsMultiplicative := WOmega.isMultiplicative

/-- The cofibrant replacement `Q`. -/
abbrev Q : SymmetricSpectrum ⥤ SymmetricSpectrum := cofRep

lemma isCof_Q (X : SymmetricSpectrum) : IsCof (Q.obj X) := cofRep_cofibrant X

lemma q_WOmega (X : SymmetricSpectrum) : WOmega (cofRepπ.app X) :=
  levelW_le_WOmega _ (levelW_of_rlp_genI _ (cofRepπ_rlp X))

/-- `F₀C`. -/
abbrev F0C : SymmetricSpectrum := (freeSpectrum 0).obj PointedSSet.circle

/-- `F₁S⁰`. -/
abbrev F1S : SymmetricSpectrum := (freeSpectrum 1).obj (𝟙_ PointedSSet.{0})

lemma tl_map (A : SymmetricSpectrum) {X Y : SymmetricSpectrum} (g : X ⟶ Y) :
    (tensorLeft A).map g = A ◁ g := rfl

end StableAdams.SymmetricMonoidalLocalization.DerivedSymmetric

end
