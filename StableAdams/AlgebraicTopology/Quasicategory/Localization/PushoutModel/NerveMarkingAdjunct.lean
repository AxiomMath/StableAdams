module

public import StableAdams.AlgebraicTopology.Quasicategory.Localization.PushoutModel.NerveMarking
import Mathlib.Tactic.Lemma
import StableAdams.AlgebraicTopology.Quasicategory.CategoricalEquivalence.JClassCoherentNerve
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The adjunct of `σ_C` carries `𝔖 N W` into `R_• W`

For `X : Cat.{u, u}`, `W` multiplicative, and the marking `markN X W` (`𝔖 N W ⊆ 𝔖 N C`):

* `rigS_iW_sigma`: `𝔖(iW) ⋙ σ_C = σ_W ⋙ R(incl)` for the adjuncts of `σ` (from the naturality
  `sigma_natural` of `σ` in `C ⊇ W`);
* `markF_markN`: `σ_C`'s adjunct carries `𝔖 N W` into `R_• W` (via `rigS_iW_sigma` and
  `rMap_markW`).
-/

open CategoryTheory Simplicial Opposite SimplicialCategory

universe u

noncomputable section

namespace StableAdams.GammaSpaceHomotopyTheory.RigidificationFreePair

open StableAdams.SectionedFibrationClassification.Binerve (T lid lcomp)
open StableAdams.GammaSpaceHomotopyTheory.RigidificationAdjunction StableAdams.GammaSpaceHomotopyTheory.InnerHornRigidification StableAdams.GammaSpaceHomotopyTheory.RigidificationNormalForm StableAdams.GammaSpaceHomotopyTheory.LocalizationPushoutModel StableAdams.GammaSpaceHomotopyTheory.PushoutModelStrictComparison
  StableAdams.GammaSpaceHomotopyTheory.FreeResolutionCoherentNerve.CohSrc StableAdams.GammaSpaceHomotopyTheory.FreeResolutionCoherentNerve.FreeResSC StableAdams.GammaSpaceHomotopyTheory.DegreewiseStandardLocalization.StdLoc
  StableAdams.GammaSpaceHomotopyTheory.StandardLocalizationComparison.SLocU StableAdams.GammaSpaceHomotopyTheory.StandardLocalizationComparison.StdLocNat StableAdams.GammaSpaceHomotopyTheory.DegreewiseHammockComparison.Hammock

variable (X : Cat.{u, u}) (W : MorphismProperty X) [W.IsMultiplicative]

/-- The inclusion `W ⊆ C` as a morphism of `Cat`. -/
abbrev wInclC : WC X W ⟶ X := (wIncl X W).toCatHom

lemma allIn_of {C : Type u} [Category.{u} C] (V : MorphismProperty C) (hV : ∀ {a b : C} (f : a ⟶ b), V f)
    {x : DegreewiseHammockComparison.FreeCat.NonId C} {y : DegreewiseHammockComparison.FreeCat.NonId C} (p : Quiver.Path x y) :
    DegreewiseHammockComparison.FreeCat.AllIn V p := by
  induction p with
  | nil => trivial
  | cons p e ih => exact ⟨ih, hV _⟩

lemma mark_top (k : ℕ) : ∀ {a b : DegreewiseHammockComparison.FreeCat.Fpow k (WC X W)} (f : a ⟶ b),
    SignedWordHammockDiagram.FreeCat.mark (⊤ : MorphismProperty (WC X W)) k f := by
  induction k with
  | zero => intro _ _ _; trivial
  | succ k ihk => intro _ _ f; exact allIn_of _ (fun g => ihk g) f

lemma rMap_markW : MarkF (markR (WC X W) ⊤) (markR X W) (rMap (wInclC X W)) :=
  rMap_mark (⊤ : MorphismProperty (WC X W)) W (wInclC X W) fun _ _ f _ => f.2

/-- `𝔖(iW) ⋙ σ_C = σ_W ⋙ R(incl)`. -/
lemma rigS_iW_sigma : (rigS (iW X W)).comp SSet.{u} (AdjunctDwyerKanEquivalence.sigmaAdj X) =
    (AdjunctDwyerKanEquivalence.sigmaAdj (WC X W)).comp SSet.{u} (rMap (wInclC X W)) := by
  apply eqS_of_eta
  rw [eta_hcF_rigS, AdjunctDwyerKanEquivalence.eta_hcF_extS]
  change iW X W ≫ sigma X = eta _ ≫ nhcMap ((AdjunctDwyerKanEquivalence.sigmaAdj (WC X W)).comp SSet.{u}
    (rMap (wInclC X W)))
  rw [nhcMap_comp]
  refine (sigma_natural (wInclC X W)).trans ?_
  exact (congrArg (· ≫ nhcMap (rMap (wInclC X W))) (AdjunctDwyerKanEquivalence.eta_hcF_extS (sigma (WC X W)))).symm

/-- **`σ_C` carries `𝔖 N W` into `R_• W`.** -/
theorem markF_markN : MarkF (markN X W) (markR X W) (AdjunctDwyerKanEquivalence.sigmaAdj X) := by
  intro q x y f hf
  obtain ⟨x0⟩ := x
  obtain ⟨y0⟩ := y
  obtain ⟨x', rfl⟩ := iW_surj0 X W x0
  obtain ⟨y', rfl⟩ := iW_surj0 X W y0
  obtain ⟨w, hw⟩ := markLq_lift (i := iW X W) (q := q)
    (f : mkO (nerve X) q ((iW X W).app _ x') ⟶ mkO (nerve X) q ((iW X W).app _ y')) hf
  change (markR X W).U q (((AdjunctDwyerKanEquivalence.sigmaAdj X).map _ _).app (op ⦋q⦌) f)
  rw [← hw]
  have e := eq_of_heq (fmap_heq_of_eq (rigS_iW_sigma X W) (ForgetEnrichment.of SSet.{u} (Rig.mk x'))
    (ForgetEnrichment.of SSet.{u} (Rig.mk y')) (m := op ⦋q⦌) w)
  change (markR X W).U q (((rigS (iW X W)).comp SSet.{u} (AdjunctDwyerKanEquivalence.sigmaAdj X)).map
    (ForgetEnrichment.of SSet.{u} (Rig.mk x')) (ForgetEnrichment.of SSet.{u} (Rig.mk y'))
    |>.app (op ⦋q⦌) w)
  rw [e]
  exact rMap_markW X W q _ (mark_top X W (q + 1) _)

end StableAdams.GammaSpaceHomotopyTheory.RigidificationFreePair
