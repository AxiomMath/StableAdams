module

public import StableAdams.AlgebraicTopology.Localization.SymmetricSpectra.LocalSphere
import StableAdams.AlgebraicTopology.Localization.SymmetricSpectra.FirstFactorScalar
import StableAdams.AlgebraicTopology.Spectra.Symmetric.StableEquivalence.FibrantObjects
import StableAdams.AlgebraicTopology.Localization.SymmetricSpectra.LocalEquivalenceOfFibrant
import StableAdams.AlgebraicTopology.Spectra.Symmetric.Free.SuspensionShift.CircleInverse
import StableAdams.AlgebraicTopology.Spectra.Symmetric.StableModelStructure.Factorization
import StableAdams.AlgebraicTopology.Spectra.Symmetric.StableModelStructure.Monoidal.StablePushoutProduct
import StableAdams.AlgebraicTopology.Spectra.Symmetric.StableModelStructure.Monoidal.PushoutProductAxiom
import StableAdams.AlgebraicTopology.Localization.SymmetricSpectra.LocalEquivalenceOfCofibrant
import StableAdams.AlgebraicTopology.Spectra.Symmetric.StableEquivalence.TwoOutOfThree
import StableAdams.AlgebraicTopology.Spectra.Symmetric.StableModelStructure.Basic
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Smashing locality: local spectra are the `R`-local ones

`R = Lc p 𝟙` (retained reflection of the sphere), `η = centralUnit p 𝟙 : 𝟙 ⟶ R`, `ω = omegaRep`.

* `WOmega_of_WJp_of_local`: a `p`-local equivalence whose source and target have `J_p`-fibrant `ω`-representatives
  is a stable equivalence (no cofibrancy needed);
* `omegaRep_local_of_rlp_Jp`: a `J_p`-fibrant spectrum has a `J_p`-fibrant `ω`-representative;
* `unitX X : X ⟶ R ∧ X` (`λ⁻¹ ≫ η ▷ X`), a `p`-local equivalence for cofibrant `X` (`unitX_WJp`);
  **`local_iff_unitX_WOmega`**: for cofibrant `X`, `ω X` is `J_p`-fibrant iff `unitX X` is a
  stable equivalence (the local spectra are exactly the `R`-local ones).
-/

open CategoryTheory Limits MonoidalCategory MonoidalClosed Opposite HomotopicalAlgebra

noncomputable section

namespace StableAdams.SmashingLocalization

open StableAdams.AlgebraicPermutativeCategories.SimplicialSymmetricSpectra StableAdams.SectionedFibrationClassification.SymSp StableAdams.SectionedFibrationClassification.SymSp.ProjLevel StableAdams.SectionedFibrationClassification.SymStab
  StableAdams.ConnectiveComplexKTheory.SymStab StableAdams.GammaSpaceHomotopyTheory.SSetW

/-- **A `p`-local equivalence between spectra with local `ω`-representatives is a stable equivalence.** -/
theorem WOmega_of_WJp_of_local (p : ℕ) {A B : SymmetricSpectrum} (f : A ⟶ B) (hf : WJp p f)
    (hA : (Jp p).rlp (terminal.from (omegaRep.obj A))) (hB : (Jp p).rlp (terminal.from (omegaRep.obj B))) :
    WOmega f := by
  have sq : f ≫ omegaRepη.app B = omegaRepη.app A ≫ omegaRep.map f := omegaRepη_natural f
  have h1 : WJp p (omegaRepη.app A ≫ omegaRep.map f) := by
    rw [← sq]; exact (WJp p).comp_mem _ _ hf (WOmega_le_WJp p _ (omegaRepη_WOmega B))
  have h2 : WJp p (omegaRep.map f) := (WJp p).of_precomp _ _ (WOmega_le_WJp p _ (omegaRepη_WOmega A)) h1
  exact (WOmega_iff_WOmega_omegaRep f).2 (levelW_le_WOmega _ (levelW_of_WJp_of_rlp_terminal p _ h2 hA hB))

/-- A `J_p`-fibrant spectrum has a `J_p`-fibrant `ω`-representative. -/
theorem omegaRep_local_of_rlp_Jp (p : ℕ) {E : SymmetricSpectrum} (hE : (Jp p).rlp (terminal.from E)) :
    (Jp p).rlp (terminal.from (omegaRep.obj E)) := by
  have hJ : J.rlp (terminal.from E) := rlp_J_of_rlp_Jp p hE
  have w : levelW (omegaRepη.app E) := levelW_of_WOmega_of_rlp_terminal _ (omegaRepη_WOmega E) hJ (omegaRep_rlp E)
  exact (rlp_genJp_terminal_iff_of_levelW p (omegaRepη.app E) w (levelKan_of_rlp_J hJ) (omegaRep_levelKan E)).1 hE

/-- `X ≅ 𝕊 ∧ X ⟶ R ∧ X`. -/
def unitX (p : ℕ) (X : SymmetricSpectrum) : X ⟶ Rp p ⊗ X :=
  (λ_ X).inv ≫ centralUnit p (𝟙_ SymmetricSpectrum) ▷ X

theorem unitX_WJp (p : ℕ) {X : SymmetricSpectrum} (hX : genI.rlp.llp (initial.to X)) : WJp p (unitX p X) :=
  (WJp p).comp_mem _ _ (WOmega_le_WJp p _ (WOmega.of_iso (λ_ X).symm))
    (whiskerRight_WJp_of_cof p hX (centralUnit p _) unit_cof (Rp_cof p) (centralUnit_WJp p _))

/-- **Local spectra are exactly the `R`-local ones**: for cofibrant `X`, `ω X` is `J_p`-fibrant iff the unit
`X ⟶ R ∧ X` is a stable equivalence. -/
theorem local_iff_unitX_WOmega (p : ℕ) {X : SymmetricSpectrum} (hX : genI.rlp.llp (initial.to X)) :
    (Jp p).rlp (terminal.from (omegaRep.obj X)) ↔ WOmega (unitX p X) := by
  have hRX : (Jp p).rlp (terminal.from (omegaRep.obj (Rp p ⊗ X))) :=
    smash_local_rep_rlp_Jp p (Rp_cof p) (Rp_local p) hX (omegaRepη.app _) (omegaRepη_WOmega _) (omegaRep_rlp _)
  constructor
  · intro h
    exact WOmega_of_WJp_of_local p _ (unitX_WJp p hX) h hRX
  · intro h
    exact (rlp_genJp_terminal_iff_of_levelW p _ (levelW_omegaRep_map _ h) (omegaRep_levelKan _)
      (omegaRep_levelKan _)).2 hRX

end StableAdams.SmashingLocalization
