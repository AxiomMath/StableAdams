module

public import Mathlib.CategoryTheory.Sites.LocalSite
public import StableAdams.AlgebraicTopology.Spectra.Symmetric.InjectiveLevelModel.Generators
public import StableAdams.AlgebraicTopology.Spectra.Symmetric.StableModelStructure.Defs
import Mathlib.Tactic.Lemma
import StableAdams.AlgebraicTopology.Spectra.Symmetric.StableEquivalence.FibrantObjects
import StableAdams.AlgebraicTopology.Spectra.Symmetric.StableModelStructure.JCofibration
import StableAdams.AlgebraicTopology.Spectra.Symmetric.StableEquivalence.TwoOutOfThree
import StableAdams.AlgebraicTopology.Spectra.Symmetric.InjectiveLevelModel.CountableLifting
import StableAdams.AlgebraicTopology.Spectra.Symmetric.InjectiveLevelModel.ModelStructure
import StableAdams.AlgebraicTopology.Spectra.Symmetric.StableModelStructure.Fibration.DetectionFibrantTarget
import StableAdams.AlgebraicTopology.Spectra.Symmetric.StableModelStructure.Basic
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The functorial injective `Ω`-spectrum replacement and detection of `W_Ω`

* `termArrow X = (X ⟶ *)`; `jRep = J`-fibrant replacement (functorial small object factorization for
  `J`), `omegaRep = ` injective replacement of `jRep` (functorial factorization for `injJ`), with units
  `jRepη`, `omegaRepη : 𝟭 ⟶ omegaRep`.
* `omegaRep X` is injective-fibrant, level-Kan, an `Ω`-spectrum and `J`-fibrant; `omegaRepη_X ∈ W_Ω`
  (a `J`-cofibration followed by a level trivial monomorphism).
* **`WOmega_iff_WOmega_omegaRep`**: `f ∈ W_Ω ↔ omegaRep f ∈ W_Ω`;
  **`WOmega_iff_piSeq_omegaRep`**: `↔ omegaRep f` induces isomorphisms on all naive groups `π_q^{seq}`
  (the "true" stable homotopy groups `π_q^{seq} ∘ omegaRep` detect `W_Ω`; no semistability).
-/

open CategoryTheory Limits Opposite MorphismProperty

namespace StableAdams.ConnectiveComplexKTheory.SymStab

open StableAdams.AlgebraicPermutativeCategories.SimplicialSymmetricSpectra StableAdams.SectionedFibrationClassification.SymSp StableAdams.SectionedFibrationClassification.SymSp.ProjLevel StableAdams.SectionedFibrationClassification.SymSp.Inj
open StableAdams.SectionedFibrationClassification.SymStab

noncomputable section

/-- `X ↦ (X ⟶ *)`. -/
def termArrow : SymmetricSpectrum ⥤ CategoryTheory.Arrow SymmetricSpectrum where
  obj X := CategoryTheory.Arrow.mk (terminal.from X)
  map g := CategoryTheory.Arrow.homMk g (𝟙 _) (terminal.hom_ext _ _)
  map_id _ := by ext <;> rfl
  map_comp _ _ := by ext <;> simp

abbrev fJt : FunctorialFactorizationData J.rlp.llp J.rlp := functorialFactorizationData _ _
abbrev fInj : FunctorialFactorizationData injJ.rlp.llp injJ.rlp := functorialFactorizationData _ _

/-- The functorial `J`-fibrant replacement. -/
def jRep : SymmetricSpectrum ⥤ SymmetricSpectrum := termArrow ⋙ fJt.Z
def jRepη : 𝟭 SymmetricSpectrum ⟶ jRep := Functor.whiskerLeft termArrow fJt.i

/-- The functorial injective `Ω`-spectrum replacement. -/
def omegaRep : SymmetricSpectrum ⥤ SymmetricSpectrum := jRep ⋙ termArrow ⋙ fInj.Z
def omegaRepι : jRep ⟶ omegaRep := Functor.whiskerLeft (jRep ⋙ termArrow) fInj.i
def omegaRepη : 𝟭 SymmetricSpectrum ⟶ omegaRep := jRepη ≫ omegaRepι

theorem jRep_rlp (X : SymmetricSpectrum) : J.rlp (terminal.from (jRep.obj X)) := by
  have e : terminal.from (jRep.obj X) = fJt.p.app (termArrow.obj X) := terminal.hom_ext _ _
  rw [e]; exact fJt.hp _

theorem jRepη_llp (X : SymmetricSpectrum) : J.rlp.llp (jRepη.app X) := fJt.hi _

theorem omegaRepι_levelTrivMono (X : SymmetricSpectrum) : levelTrivMono (omegaRepι.app X) :=
  injJ_cof_levelTrivMono _ (fInj.hi _)

theorem omegaRep_injFib (X : SymmetricSpectrum) : IsInjectiveFibrant (omegaRep.obj X) := by
  have e : terminal.from (omegaRep.obj X) = fInj.p.app (termArrow.obj (jRep.obj X)) :=
    terminal.hom_ext _ _
  change injFib (terminal.from (omegaRep.obj X))
  rw [e]; exact levelTrivMono_rlp_of_injJ _ (fInj.hp _)

theorem omegaRep_levelKan (X : SymmetricSpectrum) : IsLevelKan (omegaRep.obj X) :=
  (omegaRep_injFib X).isLevelKan

theorem omegaRep_omega (X : SymmetricSpectrum) : IsOmegaSpectrum (omegaRep.obj X) := by
  obtain ⟨hK, hΩ⟩ := (rlp_genJ_terminal_iff_omega _).1 (jRep_rlp X)
  exact (isOmegaSpectrum_iff_of_levelW (omegaRepι.app X) (omegaRepι_levelTrivMono X).2 hK
    (omegaRep_levelKan X)).1 hΩ

theorem omegaRep_rlp (X : SymmetricSpectrum) : J.rlp (terminal.from (omegaRep.obj X)) :=
  (rlp_genJ_terminal_iff_omega _).2 ⟨omegaRep_levelKan X, omegaRep_omega X⟩

/-- **The replacement unit is a stable equivalence.** -/
theorem omegaRepη_WOmega (X : SymmetricSpectrum) : WOmega (omegaRepη.app X) :=
  WOmega.comp_mem _ _ (llp_rlp_genJ_le_WOmega _ (jRepη_llp X))
    (levelW_le_WOmega _ (omegaRepι_levelTrivMono X).2)

lemma omegaRepη_natural {X Y : SymmetricSpectrum} (f : X ⟶ Y) :
    f ≫ omegaRepη.app Y = omegaRepη.app X ≫ omegaRep.map f := omegaRepη.naturality f

/-- **`W_Ω` is detected by the replacement**: `f ∈ W_Ω ↔ omegaRep f ∈ W_Ω`. -/
theorem WOmega_iff_WOmega_omegaRep {X Y : SymmetricSpectrum} (f : X ⟶ Y) :
    WOmega f ↔ WOmega (omegaRep.map f) := by
  have e := omegaRepη_natural f
  constructor
  · intro hf
    refine WOmega.of_precomp _ _ (omegaRepη_WOmega X) ?_
    rw [← e]; exact WOmega.comp_mem _ _ hf (omegaRepη_WOmega Y)
  · intro hf
    refine WOmega.of_postcomp _ _ (omegaRepη_WOmega Y) ?_
    rw [e]; exact WOmega.comp_mem _ _ (omegaRepη_WOmega X) hf

/-- **The true stable homotopy groups `π_q^{seq} ∘ omegaRep` detect `W_Ω`.** -/
theorem WOmega_iff_piSeq_omegaRep {X Y : SymmetricSpectrum} (f : X ⟶ Y) :
    WOmega f ↔ ∀ q : ℤ, IsIso ((piSeq q).map (omegaRep.map f)) :=
  (WOmega_iff_WOmega_omegaRep f).trans
    (WOmega_iff_piSeq_of_rlp_terminal _ (omegaRep_rlp X) (omegaRep_rlp Y))

end

end StableAdams.ConnectiveComplexKTheory.SymStab
