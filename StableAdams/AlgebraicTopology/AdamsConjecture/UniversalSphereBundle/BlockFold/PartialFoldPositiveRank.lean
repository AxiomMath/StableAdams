module

public import StableAdams.AlgebraicTopology.AdamsConjecture.UniversalSphereBundle.CollapseQuotient.TrivialOverSimplices
public import StableAdams.AlgebraicTopology.AdamsConjecture.UniversalSphereBundle.BlockFold.FiberSmash
import Mathlib.Tactic.Basify
import Mathlib.Tactic.ENatToNat
import StableAdams.AlgebraicTopology.AdamsConjecture.UniversalSphereBundle.BlockFold.SmashCriterion
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The Σ-coordinate reindexing criterion for strict quotient fibres

* `sigmaCoordHomeo`, `sigmaRe`, `sigmaReindexHomeo`, **`sigmaSmashHomeo`**, **`sigmaSmashHomeo_coe`**, `sigmaSmashHomeo_infty`: for an
  equivalence `e` of the positive coordinate index sets `Σ t, Fin (I t) ≃ Σ s, Fin (J s)`, the induced homeomorphism of the
  one-point compactified positive coordinate products, `v ↦ (s, k) ↦ v (e⁻¹ (s, k))`. This is the generic coordinate
  datum for `weq_real_of_smash` for general blocks and ranks;
* **`fibreSmash_eq_sigma`**, **`weq_real_of_sigma`**: the coordinate criterion. If a fibre map creates `∞` from any infinite
  positive coordinate and on finite points reindexes the positive coordinates along `e`, then the induced map of strict
  quotient fibres is a weak equivalence after realization.
-/

open CategoryTheory Limits Opposite Simplicial StableAdams.SectionedFibrationClassification StableAdams.PolarDeformationRetraction StableAdams.ConnectiveComplexKTheory StableAdams.ArithmeticFractureSquare.Serre
  StableAdams.ArithmeticFractureSquare.SphereDegree StableAdams.ArithmeticFractureSquare.StrictLocalizationFiber StableAdams.GammaSpaceHomotopyTheory.RealizationPiZero
  StableAdams.ArithmeticFractureSquare.ReducedLocalization OnePoint

noncomputable section

namespace StableAdams.ArithmeticFractureSquare.RigidGLSphereBundle

section Sigma

variable {ι κ : Type} (r : ι → ℕ) (q : κ → ℕ)

/-- Currying: `∏_t ℂ^{r_t} ≃ₜ ℂ^{Σ_t Fin r_t}`. -/
def sigmaCoordHomeo : (∀ t, Fin (r t) → ℂ) ≃ₜ ((Σ t, Fin (r t)) → ℂ) where
  toEquiv := (Equiv.piCurry fun (t : ι) (_ : Fin (r t)) => ℂ).symm
  continuous_toFun := continuous_pi fun x => (continuous_apply x.2).comp (continuous_apply x.1)
  continuous_invFun := continuous_pi fun t => continuous_pi fun i => continuous_apply (⟨t, i⟩ : Σ t, Fin (r t))

theorem sigmaCoordHomeo_apply (v : ∀ t, Fin (r t) → ℂ) (x : Σ t, Fin (r t)) : sigmaCoordHomeo r v x = v x.1 x.2 := rfl

theorem sigmaCoordHomeo_symm_apply (w : (Σ t, Fin (r t)) → ℂ) (t : ι) (k : Fin (r t)) :
    (sigmaCoordHomeo r).symm w t k = w ⟨t, k⟩ := rfl

variable {r q} (e : (Σ t, Fin (r t)) ≃ (Σ s, Fin (q s)))

/-- Reindexing along `e`. -/
def sigmaRe : ((Σ t, Fin (r t)) → ℂ) ≃ₜ ((Σ s, Fin (q s)) → ℂ) where
  toFun w y := w (e.symm y)
  invFun w x := w (e x)
  left_inv w := funext fun x => congrArg w (e.symm_apply_apply x)
  right_inv w := funext fun y => congrArg w (e.apply_symm_apply y)
  continuous_toFun := continuous_pi fun _ => continuous_apply _
  continuous_invFun := continuous_pi fun _ => continuous_apply _

def sigmaReindexHomeo : (∀ t, Fin (r t) → ℂ) ≃ₜ (∀ s, Fin (q s) → ℂ) :=
  ((sigmaCoordHomeo r).trans (sigmaRe e)).trans (sigmaCoordHomeo q).symm

theorem sigmaReindexHomeo_apply (v : ∀ t, Fin (r t) → ℂ) (s : κ) (k : Fin (q s)) :
    sigmaReindexHomeo e v s k = v (e.symm ⟨s, k⟩).1 (e.symm ⟨s, k⟩).2 := by
  rfl

/-- **The smash homeomorphism of an index reindexing**, `(∏ ℂ^{r_t})⁺ ≃ₜ (∏ ℂ^{q_s})⁺`. -/
def sigmaSmashHomeo : OnePoint (∀ t, Fin (r t) → ℂ) ≃ₜ OnePoint (∀ s, Fin (q s) → ℂ) :=
  (sigmaReindexHomeo e).onePointCongr

theorem sigmaSmashHomeo_infty : sigmaSmashHomeo e ∞ = ∞ := rfl

theorem sigmaSmashHomeo_coe (v : ∀ t, Fin (r t) → ℂ) :
    sigmaSmashHomeo e (v : OnePoint (∀ t, Fin (r t) → ℂ)) =
      ((fun s k => v (e.symm ⟨s, k⟩).1 (e.symm ⟨s, k⟩).2 : ∀ s, Fin (q s) → ℂ) : OnePoint (∀ s, Fin (q s) → ℂ)) := by
  rfl

end Sigma

section SigmaCriterion

variable {n m : ℕ} {I : Fin n → ℕ} {J : Fin m → ℕ} {A : Finset (Fin n)} {A' : Finset (Fin m)}
  (e : (Σ t : PosIdx I A, Fin (I t.1)) ≃ (Σ s : PosIdx J A', Fin (J s.1)))

/-- **Coordinate criterion for the fibre smash identity.** If `F` creates `∞` whenever a positive coordinate is `∞`, and on
finite points reindexes the positive coordinates along `e`, then `fibreSmash ∘ F = sigmaSmashHomeo e ∘ fibreSmash`. -/
theorem fibreSmash_eq_sigma (F : FibX n I A → FibX m J A')
    (hinf : ∀ x, (∃ t : PosIdx I A, sphToCS t.2.2 (x t.1).1 = ∞) → ∃ s : PosIdx J A', sphToCS s.2.2 (F x s.1).1 = ∞)
    (hfin : ∀ x (v : ∀ t : PosIdx I A, Fin (I t.1) → ℂ), (∀ t, sphToCS t.2.2 (x t.1).1 = (v t : OnePoint _)) →
      ∀ s : PosIdx J A', sphToCS s.2.2 (F x s.1).1 =
        ((fun k => v (e.symm ⟨s, k⟩).1 (e.symm ⟨s, k⟩).2 : Fin (J s.1) → ℂ) : OnePoint _))
    (x : FibX n I A) : fibreSmash J A' (F x) = sigmaSmashHomeo e (fibreSmash I A x) := by
  change ptSmash (fun s : PosIdx J A' => sphToCS s.2.2 (F x s.1).1) =
    sigmaSmashHomeo e (ptSmash fun t : PosIdx I A => sphToCS t.2.2 (x t.1).1)
  by_cases h : ∃ t : PosIdx I A, sphToCS t.2.2 (x t.1).1 = ∞
  · rw [ptSmash_of_infty (hinf x h), ptSmash_of_infty h, sigmaSmashHomeo_infty]
  push Not at h
  have hv : ∀ t : PosIdx I A, ∃ a : Fin (I t.1) → ℂ, (a : OnePoint _) = sphToCS t.2.2 (x t.1).1 := fun t =>
    ne_infty_iff_exists.1 (h t)
  choose v hv using hv
  have hp : (fun t : PosIdx I A => sphToCS t.2.2 (x t.1).1) = fun t => (v t : OnePoint _) :=
    funext fun t => (hv t).symm
  have hq := hfin x v fun t => (hv t).symm
  rw [hp, ptSmash_coe, sigmaSmashHomeo_coe]
  rw [show (fun s : PosIdx J A' => sphToCS s.2.2 (F x s.1).1) =
    fun s => ((fun k => v (e.symm ⟨s, k⟩).1 (e.symm ⟨s, k⟩).2 : Fin (J s.1) → ℂ) : OnePoint _) from funext hq,
    ptSmash_coe]

/-- **The Σ-coordinate weak-equivalence criterion** for maps of strict quotient fibres. -/
theorem weq_real_of_sigma [Nonempty (PosIdx I A)] [Nonempty (PosIdx J A')] (F : C(FibX n I A, FibX m J A'))
    (hinf : ∀ x, (∃ t : PosIdx I A, sphToCS t.2.2 (x t.1).1 = ∞) → ∃ s : PosIdx J A', sphToCS s.2.2 (F x s.1).1 = ∞)
    (hfin : ∀ x (v : ∀ t : PosIdx I A, Fin (I t.1) → ℂ), (∀ t, sphToCS t.2.2 (x t.1).1 = (v t : OnePoint _)) →
      ∀ s : PosIdx J A', sphToCS s.2.2 (F x s.1).1 =
        ((fun k => v (e.symm ⟨s, k⟩).1 (e.symm ⟨s, k⟩).2 : Fin (J s.1) → ℂ) : OnePoint _))
    (Q : quotFibre I A ⟶ quotFibre J A')
    (hl : pushout.inl (fibreW I A).ι (toPt0 I A) ≫ Q =
      TopCat.toSSet.map (TopCat.ofHom F) ≫ pushout.inl (fibreW J A').ι (toPt0 J A'))
    (hr : pushout.inr (fibreW I A).ι (toPt0 I A) ≫ Q = pushout.inr (fibreW J A').ι (toPt0 J A')) :
    IsCubicalWeakEquivalence (SSet.toTop.map Q).hom :=
  weq_real_of_smash F (sigmaSmashHomeo e) (sigmaSmashHomeo_infty e) (fibreSmash_eq_sigma e F hinf hfin) Q hl hr

end SigmaCriterion

end StableAdams.ArithmeticFractureSquare.RigidGLSphereBundle
