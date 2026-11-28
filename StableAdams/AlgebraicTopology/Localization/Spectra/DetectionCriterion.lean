module

public import StableAdams.AlgebraicTopology.Localization.Spectra.ReplacementAdditive
public import StableAdams.RingTheory.Localization.Int.AtPrime
public import StableAdams.AlgebraicTopology.Spectra.Symmetric.StableEquivalence.OmegaSpectrumReplacement
import StableAdams.AlgebraicTopology.Localization.Spectra.Telescope.HomotopyGroup
import StableAdams.AlgebraicTopology.Localization.SymmetricSpectra.LocalEquivalenceOfFibrant
import StableAdams.AlgebraicTopology.Spectra.Symmetric.StableEquivalence.TwoOutOfThree
import StableAdams.AlgebraicTopology.Spectra.Symmetric.StableModelStructure.Basic
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The central replacement localizes the true stable groups at `(p)`

`S = (Ideal.span {p}).primeCompl`; the true stable groups are `π_q ∘ U ∘ jRep`.

* `jRep_bij_of_WJp_fib`: a `p`-local equivalence between `J_p`-fibrant spectra is bijective on
  every true stable group;
* **`jo_true_loc`**: for cofibrant `Y`, the central replacement `jo : Y ⟶ L Y` induces the localization at
  `(p)` on true stable groups (`tel_isLocalizedModule'`, `T_jpFibrant`, `φ0_WJp`).
-/

open CategoryTheory Limits MorphismProperty HomotopicalAlgebra StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.MonoidGamma
  StableAdams.SectionedFibrationClassification.SymSp StableAdams.SectionedFibrationClassification.SymStab StableAdams.ConnectiveComplexKTheory.SymStab StableAdams.AlgebraicPermutativeCategories.SimplicialSymmetricSpectra
  StableAdams.SectionedFibrationClassification.SymSp.ProjLevel

noncomputable section

namespace StableAdams.AlgebraicPermutativeCategories.RankLocal.LocCrit

open StableSum TelStage TelColim

/-! ### The central replacement on true stable groups -/

section Spec

variable (p : ℕ) [Fact p.Prime]

/-- `S = (Ideal.span {p}).primeCompl`. -/
abbrev Sp : Submonoid ℤ := (Ideal.span {(p : ℤ)}).primeCompl

/-- A map on true stable groups, as a `ℤ`-linear map. -/
abbrev tl (q : ℤ) {A B : SymmetricSpectrum} (f : A ⟶ B) :
    (piSeq q).obj (jRep.obj A) →ₗ[ℤ] (piSeq q).obj (jRep.obj B) :=
  ((piSeq q).map (jRep.map f)).hom.toIntLinearMap

omit [Fact p.Prime] in
theorem jRep_bij_of_WJp_fib {A B : SymmetricSpectrum} (f : A ⟶ B) (hf : WJp p f)
    (hA : (Jp p).rlp (terminal.from A)) (hB : (Jp p).rlp (terminal.from B)) (q : ℤ) :
    Function.Bijective ((piSeq q).map (jRep.map f)) :=
  jbij_of_WOmega _ (levelW_le_WOmega _ ((WJp_iff_levelW_of_rlp_terminal p f hA hB).1 hf)) q

/-- **The central replacement induces the localization at `(p)` on true stable groups.** -/
theorem jo_true_loc {Y : SymmetricSpectrum} (hY : genI.rlp.llp (initial.to Y)) (q : ℤ) :
    IsLocalizedModule (Sp p) (tl q (jo p Y)) := by
  obtain ⟨ψ, hψ⟩ := exists_ext p (jo p Y) (jo_mem p Y) (T_jpFibrant p hY) (φ p hY 0)
  have hψW : WJp p ψ := (WJp p).of_precomp _ _ (jo_WJp p Y) (by rw [hψ]; exact φ0_WJp p hY)
  have hb := jRep_bij_of_WJp_fib p ψ hψW (Lo_fib p Y) (T_jpFibrant p hY) q
  let e := LinearEquiv.ofBijective (tl q ψ) hb
  have := tel_isLocalizedModule' p hY q
  have key : tl q (jo p Y) = e.symm.toLinearMap ∘ₗ
      (((piSeq q).map (jRep.map (φ p hY 0))).hom.toIntLinearMap.comp
        (eqv p hY q 0).toAddMonoidHom.toIntLinearMap) := by
    ext x
    apply e.injective
    rw [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply]
    change (piSeq q).map (jRep.map ψ) ((piSeq q).map (jRep.map (jo p Y)) x) =
      (piSeq q).map (jRep.map (φ p hY 0)) x
    rw [← ConcreteCategory.comp_apply, ← Functor.map_comp, ← Functor.map_comp, hψ]
    rfl
  rw [key]
  infer_instance

end Spec

end StableAdams.AlgebraicPermutativeCategories.RankLocal.LocCrit
