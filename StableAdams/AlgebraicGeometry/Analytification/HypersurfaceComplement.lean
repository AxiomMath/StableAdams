module

public import StableAdams.Analysis.Complex.SeveralVariables.ExhaustionWeight.HypersurfaceComplement
public import StableAdams.AlgebraicGeometry.Analytification.EuclideanChart
import Mathlib.Tactic.Lemma
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Complex points of `ℂ[z][1/Δ]` are the hypersurface complement `{Δ ≠ 0}`

* `deltaHomeo Δ : AffPt (Localization.Away Δ) ≃ₜ UDelta Δ`;
* `eval_deltaHomeo`: `Δ`-free evaluation, `p(deltaHomeo χ) = χ p`.
-/

noncomputable section

open Set Topology StableAdams.AlgebraicPermutativeCategories

namespace StableAdams.EtaleHomotopyType

namespace RDom

variable {n : ℕ}

lemma eval_polyPtHomeo (x : AffPt (MvPolynomial (Fin n) ℂ)) (p : MvPolynomial (Fin n) ℂ) :
    MvPolynomial.eval (Artin.polyPtHomeo n x) p = x p := by
  have h := (Artin.polyPtHomeo n).symm_apply_apply x
  conv_rhs => rw [← h]
  change _ = MvPolynomial.aeval (Artin.polyPtHomeo n x) p
  exact (congrFun (MvPolynomial.aeval_eq_eval (Artin.polyPtHomeo n x)) p).symm

/-- **The complex points of `ℂ[z][1/Δ]`.** -/
def deltaHomeo (Δ : MvPolynomial (Fin n) ℂ) :
    AffPt (Localization.Away Δ) ≃ₜ UDelta Δ :=
  ((AffPt.isOpenEmbedding_restrictAway Δ).1.isEmbedding.toHomeomorph.trans
    (Homeomorph.setCongr (AffPt.isOpenEmbedding_restrictAway Δ).2)).trans
    ((Artin.polyPtHomeo n).subtype fun x => by
      change x Δ ≠ 0 ↔ MvPolynomial.eval (Artin.polyPtHomeo n x) Δ ≠ 0
      rw [eval_polyPtHomeo])

lemma deltaHomeo_val (Δ : MvPolynomial (Fin n) ℂ) (χ : AffPt (Localization.Away Δ)) :
    (deltaHomeo Δ χ : Fin n → ℂ) = Artin.polyPtHomeo n (AffPt.restrictAway Δ χ) := rfl

/-- **Evaluation at the point of `χ`.** -/
lemma eval_deltaHomeo (Δ : MvPolynomial (Fin n) ℂ) (χ : AffPt (Localization.Away Δ))
    (p : MvPolynomial (Fin n) ℂ) :
    MvPolynomial.eval (deltaHomeo Δ χ : Fin n → ℂ) p =
      χ (algebraMap (MvPolynomial (Fin n) ℂ) (Localization.Away Δ) p) := by
  rw [deltaHomeo_val, eval_polyPtHomeo, AffPt.restrictAway_apply]

/-- Evaluation of fractions. -/
lemma apply_mk'_deltaHomeo (Δ : MvPolynomial (Fin n) ℂ) (χ : AffPt (Localization.Away Δ))
    (p : MvPolynomial (Fin n) ℂ) (k : ℕ) :
    χ (IsLocalization.mk' (Localization.Away Δ) p
        (⟨Δ ^ k, k, rfl⟩ : Submonoid.powers Δ)) =
      MvPolynomial.eval (deltaHomeo Δ χ : Fin n → ℂ) p /
        MvPolynomial.eval (deltaHomeo Δ χ : Fin n → ℂ) Δ ^ k := by
  rw [eval_deltaHomeo, eval_deltaHomeo, ← map_pow, ← map_pow]
  have hu : IsUnit (algebraMap (MvPolynomial (Fin n) ℂ) (Localization.Away Δ) (Δ ^ k)) := by
    rw [map_pow]; exact (IsLocalization.Away.algebraMap_isUnit Δ).pow k
  have hne : χ (algebraMap (MvPolynomial (Fin n) ℂ) (Localization.Away Δ) (Δ ^ k)) ≠ 0 :=
    (hu.map χ).ne_zero
  rw [eq_div_iff hne, ← map_mul]
  congr 1
  exact IsLocalization.mk'_spec (Localization.Away Δ) p (⟨Δ ^ k, k, rfl⟩ : Submonoid.powers Δ)

end RDom

end StableAdams.EtaleHomotopyType
