module

public import StableAdams.AlgebraicTopology.Localization.SymmetricSpectra.LocalSphere
import StableAdams.AlgebraicTopology.Localization.SymmetricSpectra.Smashing
import StableAdams.AlgebraicTopology.Localization.SymmetricSpectra.ProductComparison
import StableAdams.AlgebraicTopology.Localization.SymmetricSpectra.FirstFactorScalar
import StableAdams.AlgebraicTopology.Localization.SymmetricSpectra.LocalEquivalenceOfFibrant
import StableAdams.AlgebraicTopology.Spectra.Symmetric.Free.SuspensionShift.CircleInverse
import StableAdams.AlgebraicTopology.Localization.SymmetricSpectra.LocalEquivalenceOfCofibrant
import StableAdams.AlgebraicTopology.Spectra.Symmetric.StableEquivalence.TwoOutOfThree
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# `p`-local equivalences are the `R ∧ᴸ -`-equivalences

`R = Lc p 𝟙`, `Q` the functorial cofibrant replacement, `ω = omegaRep`.

* **`WJp_iff_smash_WOmega`**: for every map `f` of symmetric spectra, `f` is a `p`-local equivalence iff
  `R ◁ Q f : R ∧ Q E ⟶ R ∧ Q E'` is a stable equivalence;
* `smash_omega_local`: for cofibrant `Y`, `ω(R ∧ Y)` is `J_p`-fibrant.
-/

open CategoryTheory Limits MonoidalCategory MonoidalClosed Opposite

noncomputable section

namespace StableAdams.SmashingLocalization

open StableAdams.AlgebraicPermutativeCategories.SimplicialSymmetricSpectra StableAdams.SectionedFibrationClassification.SymSp StableAdams.SectionedFibrationClassification.SymSp.ProjLevel StableAdams.SectionedFibrationClassification.SymStab
  StableAdams.ConnectiveComplexKTheory.SymStab StableAdams.GammaSpaceHomotopyTheory.SSetW

theorem smash_omega_local (p : ℕ) {Y : SymmetricSpectrum} (hY : genI.rlp.llp (initial.to Y)) :
    (Jp p).rlp (terminal.from (omegaRep.obj (Rp p ⊗ Y))) :=
  smash_local_rep_rlp_Jp p (Rp_cof p) (Rp_local p) hY (omegaRepη.app _) (omegaRepη_WOmega _) (omegaRep_rlp _)

/-- **`p`-local equivalences are exactly the maps inverted by `R ∧ᴸ -`.** -/
theorem WJp_iff_smash_WOmega (p : ℕ) {E E' : SymmetricSpectrum} (f : E ⟶ E') :
    WJp p f ↔ WOmega (Rp p ◁ Q.map f) := by
  constructor
  · intro hf
    exact WOmega_of_WJp_of_local p _ (whiskerLeft_WJp_of_cof p (Rp_cof p) _ (Q_cof E) (Q_cof E') (Q_map_WJp p f hf))
      (smash_omega_local p (Q_cof E)) (smash_omega_local p (Q_cof E'))
  · intro h
    have sq : Q.map f ≫ unitX p (Q.obj E') = unitX p (Q.obj E) ≫ Rp p ◁ Q.map f := (smashUnit p).naturality f
    have h1 : WJp p (unitX p (Q.obj E) ≫ Rp p ◁ Q.map f) :=
      (WJp p).comp_mem _ _ (unitX_WJp p (Q_cof E)) (WOmega_le_WJp p _ h)
    rw [← sq] at h1
    have hQ : WJp p (Q.map f) := (WJp p).of_postcomp _ _ (unitX_WJp p (Q_cof E')) h1
    have sq' : Q.map f ≫ qN.app E' = qN.app E ≫ f := qN.naturality f
    have h2 : WJp p (qN.app E ≫ f) := by
      rw [← sq']; exact (WJp p).comp_mem _ _ hQ (levelW_le_WJp p _ (qN_levelW E'))
    exact (WJp p).of_precomp _ _ (levelW_le_WJp p _ (qN_levelW E)) h2

end StableAdams.SmashingLocalization
