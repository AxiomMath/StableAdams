module

public import StableAdams.AlgebraicTopology.Spectra.FiniteCell.StableHomotopyGroupEquiv
public import StableAdams.AlgebraicTopology.Spectra.Homology.LongExactSequence.BoundaryNaturality
public import StableAdams.AlgebraicTopology.EilenbergMacLane.SymmetricSpectrum.PLocalUnit
import Mathlib.Algebra.Category.Grp.Zero
import StableAdams.AlgebraicTopology.Spectra.Homology.LongExactSequence.TensoredPuppeExactness
import StableAdams.AlgebraicTopology.EilenbergMacLane.SymmetricSpectrum.PiZero.PLocalSphere
import StableAdams.AlgebraicTopology.Picard.InvertibleSpectra.SphereShift
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The actual `p`-local unit `S_(p) ⟶ HR` and its cofiber

Let `R = ℤ_(p)` and `u : S_(p) ⟶ HR` the `p`-local unit (`localizedCoefficientUnit`), and let
`D = C(Qu)` be its actual derived mapping cone (`qcof u`).

* **`suspTrueEquiv_natural`**: the identification `π_{n+1}(ΣA) ≃+ π_n A` of the internal suspension of a cofibrant
  spectrum is natural for the actual suspension `suspMap` of every map (`suspH_natural`, `Φ0_natural`);
* **`unit_trueZero_bijective`**: `u` is an isomorphism on `π₀` (`localizedCoefficientUnit_truePiZero`);
* `HR_true_subsingleton`: `π_q HR = 0` for `q ≠ 0` (`coefficientTruePi_isZero`);
* `unitCofiber`: the derived cofiber `D = qcof u`.
-/

open CategoryTheory Limits MonoidalCategory MorphismProperty HomotopicalAlgebra

set_option backward.isDefEq.respectTransparency false

set_option linter.style.haveILetI false

attribute [-instance] CategoryTheory.catToReflQuiver

noncomputable section

namespace StableAdams.PLocalPicardGroup.InvertibleSpectra

open StableAdams.AlgebraicPermutativeCategories.SimplicialSymmetricSpectra StableAdams.SectionedFibrationClassification.SymStab StableAdams.ConnectiveComplexKTheory.SymStab StableAdams.SectionedFibrationClassification.SymSp
open StableAdams.AlgebraicPermutativeCategories.CoefProduct StableAdams.AlgebraicPermutativeCategories.CoefProduct.Ho StableAdams.AlgebraicPermutativeCategories.CoefProduct.CofBdry StableAdams.MonoidalStableHomotopyCategory
open StableAdams.IntervalObjectMappingCone StableAdams.SymmetricMonoidalLocalization.CentralMonoidal StableAdams.SymmetricMonoidalLocalization.DerivedSymmetric
open StableAdams.SmashingLocalization StableAdams.SectionedFibrationClassification.CWedge StableAdams.EilenbergMacLaneRingSpectrum StableAdams.EilenbergMacLanePiZero

/-! ### Naturality of the suspension identification -/

/-- **`π_{n+1}(ΣA) ≃+ π_n A` is natural** for the actual suspension of a map of cofibrant spectra. -/
theorem suspTrueEquiv_natural (n : ℤ) {A B : CofSp} (f : A.obj ⟶ B.obj)
    (x : ((trueGroups (n + 1)).obj (SA A).obj : Type)) :
    suspTrueEquiv n B ((trueGroups (n + 1)).map (suspMap f) x) = (trueGroups n).map f (suspTrueEquiv n A x) := by
  obtain ⟨z, rfl⟩ := (Φ0 (n + 1) (SA A)).surjective x
  have h1 : (trueGroups (n + 1)).map (suspMap f) (Φ0 (n + 1) (SA A) z) =
      Φ0 (n + 1) (SA B) (pmap (n + 1) (cofibrantToMonoidalHo.map (cofHom (X := SA A) (Y := SA B) (suspMap f))) z) :=
    (Φ0_natural (n + 1) (cofHom (X := SA A) (Y := SA B) (suspMap f)) z).symm
  rw [h1]
  unfold suspTrueEquiv
  simp only [AddEquiv.trans_apply, AddEquiv.symm_apply_apply, pE_apply]
  rw [← pmap_comp, suspH_natural, pmap_comp, σE_natural]
  exact Φ0_natural n (cofHom (X := A) (Y := B) f) _

/-- The actual suspension of a map injective on `π_n` is injective on `π_{n+1}`. -/
theorem suspMap_true_injective (n : ℤ) {A B : CofSp} (f : A.obj ⟶ B.obj)
    (hf : Function.Injective ((trueGroups n).map f)) :
    Function.Injective ((trueGroups (n + 1)).map (suspMap f)) := by
  intro x y hxy
  apply (suspTrueEquiv n A).injective
  apply hf
  rw [← suspTrueEquiv_natural, ← suspTrueEquiv_natural, hxy]

/-! ### The actual `p`-local unit -/

variable (p : ℕ) [Fact p.Prime]

/-- The `p`-local Eilenberg–MacLane spectrum `HR`, `R = ℤ_(p)`. -/
abbrev HRp : SymmetricSpectrum := coefficientSpectrum (StableAdams.ArithmeticFractureSquare.PLocal.R p)

/-- **The actual `p`-local unit** `S_(p) ⟶ HR`. -/
abbrev unitP : Rp p ⟶ HRp p := localizedCoefficientUnit p

theorem HR_true_subsingleton (q : ℤ) (hq : q ≠ 0) : Subsingleton ((trueGroups q).obj (HRp p)) :=
  AddCommGrpCat.isZero_iff_subsingleton.1 (coefficientTruePi_isZero _ q hq)

/-- **The actual unit is an isomorphism on `π₀`.** -/
theorem unit_trueZero_bijective : Function.Bijective ((trueGroups 0).map (unitP p)) := by
  let e : StableAdams.ConnectiveComplexKTheory.ModStab.Coef (HRp p) ≃ StableAdams.ArithmeticFractureSquare.PLocal.R p :=
    (coefficientRingEquiv (StableAdams.ArithmeticFractureSquare.PLocal.R p)).toEquiv
  have h : ∀ x, e ((trueGroups 0).map (unitP p) x) = localSphereTruePiZeroEquiv p x :=
    localizedCoefficientUnit_truePiZero p
  have h2 : (⇑((trueGroups 0).map (unitP p)) : _ → StableAdams.ConnectiveComplexKTheory.ModStab.Coef (HRp p)) =
      e.symm ∘ ⇑(localSphereTruePiZeroEquiv p) :=
    funext fun x => (Equiv.eq_symm_apply e).2 (h x)
  have hb : Function.Bijective (e.symm ∘ ⇑(localSphereTruePiZeroEquiv p)) :=
    e.symm.bijective.comp (localSphereTruePiZeroEquiv p).bijective
  rw [← h2] at hb
  exact hb

theorem unitQ_true_comm (q : ℤ) (x : (trueGroups q).obj (cofRep.obj (Rp p))) :
    qTrueE q (HRp p) ((trueGroups q).map (cofRep.map (unitP p)) x) =
      (trueGroups q).map (unitP p) (qTrueE q (Rp p) x) := by
  change (trueGroups q).map (cofRepπ.app (HRp p)) ((trueGroups q).map (cofRep.map (unitP p)) x) =
    (trueGroups q).map (unitP p) ((trueGroups q).map (cofRepπ.app (Rp p)) x)
  have e : cofRep.map (unitP p) ≫ cofRepπ.app (HRp p) = cofRepπ.app (Rp p) ≫ unitP p := cofRepπ.naturality _
  rw [Hom.tg_comp, e, ← Hom.tg_comp]
  rfl

theorem unitQ_trueZero_bijective : Function.Bijective ((trueGroups 0).map (cofRep.map (unitP p))) := by
  have h : ⇑((trueGroups 0).map (cofRep.map (unitP p))) =
      (qTrueE 0 (HRp p)).symm ∘ ⇑((trueGroups 0).map (unitP p)) ∘ (qTrueE 0 (Rp p)) := by
    funext x
    simp only [Function.comp_apply]
    rw [AddEquiv.eq_symm_apply, unitQ_true_comm]
  rw [h]
  exact (qTrueE 0 (HRp p)).symm.bijective.comp ((unit_trueZero_bijective p).comp (qTrueE 0 (Rp p)).bijective)

/-! ### The cofiber -/

/-- **The derived cofiber `D = C(Qu)` of the actual `p`-local unit.** -/
abbrev unitCofiber : SymmetricSpectrum := qcof (unitP p)

end StableAdams.PLocalPicardGroup.InvertibleSpectra
