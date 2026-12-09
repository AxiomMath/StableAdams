module

public import StableAdams.AlgebraicTopology.Spectra.Homology.ScalarMap
public import StableAdams.AlgebraicTopology.EilenbergMacLane.SymmetricSpectrum.PiZero.RingEquiv
import Mathlib.Algebra.Category.Grp.Zero
import StableAdams.AlgebraicTopology.Spectra.Homology.ScalarMapPiZero
import StableAdams.AlgebraicTopology.Spectra.Homology.LongExactSequence.BoundaryCoefficientChange
import StableAdams.AlgebraicTopology.Spectra.Homology.EilenbergMacLane
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# True homotopy groups of `HR`, multiplication by `p`, and the quotient

* `T`, `T_coef_subsingleton`, `T_qcoef_subsingleton`: `π_q HA = 0` and `π_q QHA = 0` for `q ≠ 0`
  (`coefficientTruePi_isZero`);
* **`chart_mult`**: on `π₀ HA`, `multSp r` is multiplication by `r` in the actual chart.
-/

open CategoryTheory Limits MonoidalCategory MonObj

set_option backward.isDefEq.respectTransparency false

attribute [-instance] CategoryTheory.catToReflQuiver

noncomputable section

namespace StableAdams.AlgebraicPermutativeCategories.CoefBockstein

open StableAdams.AlgebraicPermutativeCategories.SimplicialSymmetricSpectra StableAdams.ConnectiveComplexKTheory.SymStab StableAdams.ConnectiveComplexKTheory.ModStab StableAdams.EilenbergMacLaneRingSpectrum
  StableAdams.EilenbergMacLanePiZero StableAdams.AlgebraicPermutativeCategories.CoefProduct StableAdams.SymmetricMonoidalLocalization.DerivedSymmetric StableAdams.SectionedFibrationClassification.CWedge

variable (p : ℕ) [Fact p.Prime]

/-- The true groups. -/
abbrev T (q : ℤ) (X : SymmetricSpectrum) : Type := ((trueGroups q).obj X : Type)

/-- The true groups of `HA` vanish off degree `0`. -/
theorem T_coef_subsingleton (A : Type) [CommRing A] (q : ℤ) (hq : q ≠ 0) :
    Subsingleton (T q (coefficientSpectrum A)) := by
  have hz := coefficientTruePi_isZero A q hq
  exact ⟨fun a b => (AddCommGrpCat.isZero_iff_subsingleton.1 hz).elim a b⟩

/-- So do those of its cofibrant replacement. -/
theorem T_qcoef_subsingleton (A : Type) [CommRing A] (q : ℤ) (hq : q ≠ 0) :
    Subsingleton (T q (cofRep.obj (coefficientSpectrum A))) := by
  have hs := T_coef_subsingleton A q hq
  exact ⟨fun a b => (Hom.trueGroups_bij (cofRepπ.app _) (q_WOmega _) q).1 (hs.elim _ _)⟩

/-- **On `π₀`, the actual multiplication by `r` is multiplication by `r` in the chart.** -/
theorem chart_mult (A : Type) [CommRing A] (r : A) (b : Coef (coefficientSpectrum A)) :
    coefficientRingEquiv A ((trueGroups 0).map (multSp r) b) = r * coefficientRingEquiv A b := by
  obtain ⟨g, rfl⟩ := Hom.cls_surjective (coefficientSpectrum A) b
  rw [Hom.coef_cls, coefficientRingEquiv_apply, coefficientRingEquiv_apply, normalized_post]

end StableAdams.AlgebraicPermutativeCategories.CoefBockstein
