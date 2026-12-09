module

public import StableAdams.AlgebraicTopology.Quasicategory.SymmetricMonoidal.Localization.CofibrantSymmetricSpectra
public import StableAdams.AlgebraicTopology.Spectra.Symmetric.Module.Basic
public import StableAdams.AlgebraicTopology.Spectra.Symmetric.StableModelStructure.Monoidal.Flat
public import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The underlying derived free module is the derived smash product

For an arbitrary monoid `K` (no cofibrancy or flatness of `K`), with the functorial projective cofibrant
replacement `Q = cofRep`, `q = cofRepπ`:

* **`smashCompare_WOmega`**: `q_K ▷ QX : QK ⊗ QX ⟶ K ⊗ QX` is a stable equivalence (flatness of the cofibrant
  `QX`, `whiskerRight_WOmega_of_cof'`); its target is the underlying spectrum of the free module on `QX`
  (`derivedFreeUnderlying`, by definition) and its source is the derived smash `derivedSmashCof K X = QK ⊗ QX`
  of cofibrant spectra;
* **`whiskerLeft_WOmega_of_cof_arbitrary`**: `K ◁ c` is a stable equivalence for every stable equivalence `c`
  between cofibrant spectra, for arbitrary `K` (the naturality square with `q_K`).
-/

open CategoryTheory Limits MonoidalCategory MorphismProperty HomotopicalAlgebra MonObj

noncomputable section

namespace StableAdams.ConnectiveComplexKTheory.ModStab

open StableAdams.AlgebraicPermutativeCategories.SimplicialSymmetricSpectra StableAdams.SectionedFibrationClassification.SymSp StableAdams.SectionedFibrationClassification.SymStab StableAdams.ConnectiveComplexKTheory.SymStab
open StableAdams.SymmetricMonoidalLocalization.DerivedSymmetric StableAdams.SymmetricMonoidalLocalization.CentralMonoidal

variable (K : SymmetricSpectrum) [MonObj K]

/-- The underlying spectrum of the derived free module on `X`: `U (K ⊗ QX)`. -/
abbrev derivedFreeUnderlying (X : SymmetricSpectrum) : SymmetricSpectrum :=
  (fgK K).obj ((frK K).obj (cofRep.obj X))

theorem derivedFreeUnderlying_eq (X : SymmetricSpectrum) : derivedFreeUnderlying K X = K ⊗ cofRep.obj X := rfl

/-- The derived smash `QK ⊗ QX`, an object of cofibrant spectra. -/
abbrev derivedSmashCof (X : SymmetricSpectrum) : CofSp := QcF.obj K ⊗ QcF.obj X

omit [MonObj K] in
theorem derivedSmashCof_obj (X : SymmetricSpectrum) :
    (derivedSmashCof K X).obj = cofRep.obj K ⊗ cofRep.obj X := rfl

/-- The comparison `q_K ▷ QX : QK ⊗ QX ⟶ K ⊗ QX`. -/
abbrev smashCompare (X : SymmetricSpectrum) : (derivedSmashCof K X).obj ⟶ derivedFreeUnderlying K X :=
  cofRepπ.app K ▷ cofRep.obj X

/-- **The comparison is a stable equivalence** (no hypothesis on `K`). -/
theorem smashCompare_WOmega (X : SymmetricSpectrum) : WOmega (smashCompare K X) :=
  whiskerRight_WOmega_of_cof' (cofRep_cofibrant X) _ (q_WOmega K)

omit [MonObj K] in
/-- **`K ◁ -` preserves stable equivalences between cofibrant spectra**, for arbitrary `K`. -/
theorem whiskerLeft_WOmega_of_cof_arbitrary {C C' : SymmetricSpectrum} (hC : genI.rlp.llp (initial.to C))
    (hC' : genI.rlp.llp (initial.to C')) (c : C ⟶ C') (hc : WOmega c) : WOmega (K ◁ c) := by
  have h1 : WOmega (cofRep.obj K ◁ c) := whiskerLeft_WOmega_of_cof' (cofRep_cofibrant K) c hc
  have h2 : WOmega (cofRepπ.app K ▷ C) := whiskerRight_WOmega_of_cof' hC _ (q_WOmega K)
  have h3 : WOmega (cofRepπ.app K ▷ C') := whiskerRight_WOmega_of_cof' hC' _ (q_WOmega K)
  have sq : cofRepπ.app K ▷ C ≫ K ◁ c = cofRep.obj K ◁ c ≫ cofRepπ.app K ▷ C' :=
    (whisker_exchange _ _).symm
  have h4 : WOmega (cofRepπ.app K ▷ C ≫ K ◁ c) := by rw [sq]; exact WOmega.comp_mem _ _ h1 h3
  exact WOmega.of_precomp _ _ h2 h4

end StableAdams.ConnectiveComplexKTheory.ModStab
