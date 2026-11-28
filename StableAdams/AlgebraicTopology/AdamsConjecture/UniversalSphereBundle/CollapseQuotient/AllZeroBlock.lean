module

public import StableAdams.AlgebraicTopology.AdamsConjecture.UniversalSphereBundle.CollapseQuotient.TrivialOverSimplices
import StableAdams.AlgebraicTopology.AdamsConjecture.UniversalSphereBundle.FatWedge.CollapseFiber
import StableAdams.AlgebraicTopology.AdamsConjecture.UniversalSphereBundle.BlockFold.FiberSmash
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The zero-section convention for the quotient fibre

For an empty or all-zero block `A` (every `t ∈ A` has `I t = 0`; this includes `A = ∅`):

* `fibX_eq_base_of_allZero`: every point of the actual fibre `∏_t V_t` is the basepoint;
* **`isIso_fibreW_ι_of_allZero`**: the strict collapse fibre `W` is all of `Sing ∏_t V_t`;
* **`isIso_qfInr_of_allZero`**: hence the basepoint `Δ[0] ⟶ QF` of the strict quotient fibre is an
  isomorphism of simplicial sets, `qfIsoPt` — the quotient fibre is exactly the point, the zero-section value of the
  retractive empty/all-zero convention.
-/

open CategoryTheory Limits Opposite Simplicial StableAdams.ConnectiveComplexKTheory

noncomputable section

namespace StableAdams.ArithmeticFractureSquare.RigidGLSphereBundle

variable {n : ℕ} (I : Fin n → ℕ) (A : Finset (Fin n))

theorem fibX_eq_base_of_allZero (hz : ∀ t ∈ A, I t = 0) (x : FibX n I A) (t : Fin n) :
    (x t).1 = sphBase (I t) := by
  by_cases hA : t ∈ A
  · have := subsingleton_sphT_zero (hz t hA)
    exact Subsingleton.elim _ _
  · exact val_eq_base_of_not_mem I hA _

theorem mem_fibreW_of_allZero (hz : ∀ t ∈ A, I t = 0) {k : ℕ} (σ : Untwist.singF (FibX n I A) _⦋k⦌) :
    σ ∈ (fibreW I A).obj (op ⦋k⦌) := by
  rw [mem_fibreW_iff, inFibreUnion_iff_of_allZero I A hz]
  exact fun s t => fibX_eq_base_of_allZero I A hz _ t

/-- **For an empty or all-zero block the collapse fibre is everything.** -/
theorem isIso_fibreW_ι_of_allZero (hz : ∀ t ∈ A, I t = 0) : IsIso (fibreW I A).ι := by
  rw [NatTrans.isIso_iff_isIso_app]
  intro m
  rw [isIso_iff_bijective]
  refine ⟨fun a b h => Subtype.ext h, fun σ => ?_⟩
  induction m using Opposite.rec with
  | op m =>
    obtain ⟨k⟩ := m
    exact ⟨⟨σ, mem_fibreW_of_allZero I A hz σ⟩, rfl⟩

/-- **For an empty or all-zero block the quotient fibre is the point.** -/
theorem isIso_qfInr_of_allZero (hz : ∀ t ∈ A, I t = 0) :
    IsIso (pushout.inr (fibreW I A).ι (toPt0 I A)) := by
  have := isIso_fibreW_ι_of_allZero I A hz
  infer_instance

/-- The identification `QF ≅ Δ[0]` in the empty/all-zero case. -/
def qfIsoPt (hz : ∀ t ∈ A, I t = 0) : quotFibre I A ≅ Δ[0] :=
  (@asIso _ _ _ _ (pushout.inr (fibreW I A).ι (toPt0 I A)) (isIso_qfInr_of_allZero I A hz)).symm

theorem qfIsoPt_inv (hz : ∀ t ∈ A, I t = 0) :
    (qfIsoPt I A hz).inv = pushout.inr (fibreW I A).ι (toPt0 I A) := rfl

end StableAdams.ArithmeticFractureSquare.RigidGLSphereBundle
