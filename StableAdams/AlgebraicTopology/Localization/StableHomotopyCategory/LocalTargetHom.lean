module

public import Mathlib.AlgebraicTopology.ModelCategory.PathObject
public import StableAdams.AlgebraicTopology.Spectra.Symmetric.StableEquivalence.Cofiber.StableFibrationComparison
public import Mathlib.AlgebraicTopology.ModelCategory.FundamentalLemma
public import StableAdams.AlgebraicTopology.Spectra.Symmetric.ModelStructure.LeftBousfieldLocalization
public import StableAdams.AlgebraicTopology.Localization.SymmetricSpectra.LocalEquivalenceOfFibrant
public import StableAdams.AlgebraicTopology.Spectra.Symmetric.StableModelStructure.Basic
public import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Maps into `p`-local targets: agreement `p`-locally implies agreement stably

Let `A` be a cofibrant spectrum and `L` a `J_p`-fibrant (`p`-local) spectrum. In the stable model
structure (weak equivalences `W_Ω`) and the central model structure (weak equivalences `W_{J_p}`) they are
cofibrant and fibrant, so by the fundamental lemma of homotopical algebra both localizations compute maps
`A ⟶ L` modulo homotopy.

* **`stable_eq_of_central_eq`**: if two maps `A ⟶ L` agree in the `W_{J_p}`-localization they agree in the
  `W_Ω`-localization (a good central path object of `L` is a stable path object, because a `W_{J_p}`-map between
  `J_p`-fibrant spectra is a level equivalence, `levelW_of_WJp_of_rlp_terminal`);
* `Ls_map_surjective`, `Lp_map_surjective`: every morphism `Ls A ⟶ Ls L` (for `J`-fibrant `L`),
  resp. `Lp A ⟶ Lp L`, of the localization is the image of a map `A ⟶ L` of spectra.
-/

open CategoryTheory Limits MonoidalCategory MorphismProperty HomotopicalAlgebra

set_option backward.isDefEq.respectTransparency false

set_option linter.style.haveILetI false

noncomputable section

namespace StableAdams.PLocalPicardGroup.InvertibleSpectra

open StableAdams.AlgebraicPermutativeCategories.SimplicialSymmetricSpectra StableAdams.SectionedFibrationClassification.SymStab StableAdams.ConnectiveComplexKTheory.SymStab
open StableAdams.SectionedFibrationClassification.SymSp
open StableAdams.SmashingLocalization

variable (p : ℕ)

/-- The weak equivalences of the stable model structure. -/
theorem stable_weq : (letI := stableModelStructure; weakEquivalences SymmetricSpectrum) = WOmega :=
  (identity_left_localizations 0).2.1.2.1

/-- The weak equivalences of the central model structure. -/
theorem central_weq : (letI := centralModelStructure p; weakEquivalences SymmetricSpectrum) = WJp p :=
  (identity_left_localizations p).2.1.2.2.1

theorem stable_cof : (letI := stableModelStructure; cofibrations SymmetricSpectrum) = genI.rlp.llp :=
  (identity_left_localizations 0).1.2.1

theorem central_cof : (letI := centralModelStructure p; cofibrations SymmetricSpectrum) = genI.rlp.llp :=
  (identity_left_localizations p).1.2.2

theorem stable_fib : (letI := stableModelStructure; fibrations SymmetricSpectrum) = J.rlp :=
  (identity_left_localizations 0).2.2.1.2.1

theorem central_fib : (letI := centralModelStructure p; fibrations SymmetricSpectrum) = (Jp p).rlp :=
  (identity_left_localizations p).2.2.1.2.2.1

/-- The stable localization functor. -/
abbrev Ls : SymmetricSpectrum ⥤ WOmega.Localization := WOmega.Q

/-- The central (`p`-local) localization functor. -/
abbrev Lp : SymmetricSpectrum ⥤ (WJp p).Localization := (WJp p).Q

theorem Ls_isLocalization :
    letI := stableModelStructure; Ls.IsLocalization (weakEquivalences SymmetricSpectrum) := by
  letI := stableModelStructure
  rw [stable_weq]
  infer_instance

theorem Lp_isLocalization :
    letI := centralModelStructure p; (Lp p).IsLocalization (weakEquivalences SymmetricSpectrum) := by
  letI := centralModelStructure p
  rw [central_weq]
  infer_instance

variable {p}

/-- A central homotopy, as model-independent data: a pre-path object of `L` with `J_p`-fibrant middle object and
`W_{J_p}` diagonal, and a right homotopy `f ≃ g` through it. -/
theorem central_pathData {A L : SymmetricSpectrum} (hA : genI.rlp.llp (initial.to A))
    (hL : (Jp p).rlp (terminal.from L)) {f g : A ⟶ L} (h : (Lp p).map f = (Lp p).map g) :
    ∃ (P : PrepathObject L) (k : A ⟶ P.P), k ≫ P.p₀ = f ∧ k ≫ P.p₁ = g ∧ WJp p P.ι ∧
      (Jp p).rlp (terminal.from P.P) := by
  letI := centralModelStructure p
  haveI := Lp_isLocalization p
  haveI : IsCofibrant A := (isCofibrant_iff A).2 ((cofibration_iff _).2 (by rw [central_cof]; exact hA))
  haveI : IsFibrant L := (isFibrant_iff L).2 ((fibration_iff _).2 (by rw [central_fib]; exact hL))
  obtain ⟨P, hP, ⟨hfg⟩⟩ := ((RightHomotopyRel.iff_map_eq (Lp p) A L).2 h).exists_good_pathObject
  have hPf : (Jp p).rlp (terminal.from P.P) := by
    have := (fibration_iff _).1 ((isFibrant_iff P.P).1 inferInstance)
    rwa [central_fib] at this
  have hιw : WJp p P.ι := by
    have := (weakEquivalence_iff P.ι).1 P.weakEquivalence_ι
    rwa [central_weq] at this
  exact ⟨P.toPrepathObject, hfg.h, hfg.h₀, hfg.h₁, hιw, hPf⟩

/-- **Agreement in the `p`-local localization implies agreement in the stable localization**, for maps from a
cofibrant spectrum into a `J_p`-fibrant spectrum. -/
theorem stable_eq_of_central_eq {A L : SymmetricSpectrum} (hA : genI.rlp.llp (initial.to A))
    (hL : (Jp p).rlp (terminal.from L)) {f g : A ⟶ L} (h : (Lp p).map f = (Lp p).map g) :
    Ls.map f = Ls.map g := by
  obtain ⟨P, k, hk0, hk1, hιw, hPf⟩ := central_pathData hA hL h
  have hιs : WOmega P.ι := levelW_le_WOmega _ (levelW_of_WJp_of_rlp_terminal p _ hιw hL hPf)
  letI := stableModelStructure
  haveI := Ls_isLocalization
  haveI : IsCofibrant A := (isCofibrant_iff A).2 ((cofibration_iff _).2 (by rw [stable_cof]; exact hA))
  haveI : IsFibrant L := (isFibrant_iff L).2 ((fibration_iff _).2 (by
    rw [stable_fib]; exact MorphismProperty.antitone_rlp (J_le_Jp' p) _ hL))
  let P' : PathObject L :=
    { toPrepathObject := P
      weakEquivalence_ι := (weakEquivalence_iff _).2 (by rw [stable_weq]; exact hιs) }
  have hr : RightHomotopyRel f g := ⟨P', ⟨{ h := k, h₀ := hk0, h₁ := hk1 }⟩⟩
  exact (RightHomotopyRel.iff_map_eq Ls A L).1 hr

/-- Every stable homotopy class from a cofibrant into a `J`-fibrant spectrum is represented by a map. -/
theorem Ls_map_surjective {A L : SymmetricSpectrum} (hA : genI.rlp.llp (initial.to A))
    (hL : J.rlp (terminal.from L)) : Function.Surjective (Ls.map : (A ⟶ L) → (Ls.obj A ⟶ Ls.obj L)) := by
  letI := stableModelStructure
  haveI := Ls_isLocalization
  haveI : IsCofibrant A := (isCofibrant_iff A).2 ((cofibration_iff _).2 (by rw [stable_cof]; exact hA))
  haveI : IsFibrant L := (isFibrant_iff L).2 ((fibration_iff _).2 (by rw [stable_fib]; exact hL))
  exact map_surjective_of_isLocalization Ls A L

/-- Every `p`-local homotopy class from a cofibrant into a `J_p`-fibrant spectrum is represented by a map. -/
theorem Lp_map_surjective {A L : SymmetricSpectrum} (hA : genI.rlp.llp (initial.to A))
    (hL : (Jp p).rlp (terminal.from L)) :
    Function.Surjective ((Lp p).map : (A ⟶ L) → ((Lp p).obj A ⟶ (Lp p).obj L)) := by
  letI := centralModelStructure p
  haveI := Lp_isLocalization p
  haveI : IsCofibrant A := (isCofibrant_iff A).2 ((cofibration_iff _).2 (by rw [central_cof]; exact hA))
  haveI : IsFibrant L := (isFibrant_iff L).2 ((fibration_iff _).2 (by rw [central_fib]; exact hL))
  exact map_surjective_of_isLocalization (Lp p) A L

end StableAdams.PLocalPicardGroup.InvertibleSpectra
