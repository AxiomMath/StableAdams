module

public import StableAdams.AlgebraicGeometry.Analytification.ComplexPoints.EvaluationTopology
public import StableAdams.Geometry.ComplexAnalytic.RiemannExistence.PuncturedLine.FormallyUnramified
public import Mathlib.RingTheory.WittVector.IsPoly
public import Mathlib.Tactic.Basify
public import Mathlib.Tactic.Lemma
public import Mathlib.Tactic.Linter.HaveILetI
public import StableAdams.Geometry.ComplexAnalytic.RiemannExistence.PuncturedLine.FiberInterpolation
public import StableAdams.Topology.Covering.Proper
public import Std.Internal.Order.Automation
public import Std.Tactic.BVDecide.Normalize.Prop
public import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Complex points of `𝔸¹ ∖ S` and of its finite coverings

* `evAt t : A →ₐ[ℂ] ℂ`, evaluation of `A = ℂ[t, 1/∏(t - s)]` at `t ∉ S`; `asPtHomeo : AffPt A ≃ₜ ℂ ∖ S`.
* `evBHomeo`: for a finite-fibre covering `p : E → ℂ ∖ S`, `e ↦ evB e` is a homeomorphism
  `E ≃ₜ AffPt B` onto the complex points of `B = modAlg S p`. It is a continuous bijection (Lagrange,
  maximal ideals) and proper (`p` is proper).
-/

noncomputable section

open Set Topology Filter Polynomial CategoryTheory StableAdams.AlgebraicPermutativeCategories

namespace StableAdams.EtaleHomotopyType

namespace Artin

variable {S : Finset ℂ}

/-- `X` in `A`. -/
def XAS (S : Finset ℂ) : AS S := algebraMap ℂ[X] (AS S) X

lemma isUnit_aeval_gS {t : ℂ} (ht : t ∉ S) (n : ℕ) : IsUnit (aeval t (gS S ^ n)) := by
  rw [map_pow, Polynomial.coe_aeval_eq_eval]
  exact (Ne.isUnit (eval_gS_ne_zero ht)).pow n

/-- Evaluation of `A` at `t ∉ S`. -/
def evAt (t : ((↑S : Set ℂ)ᶜ : Set ℂ)) : AS S →ₐ[ℂ] ℂ :=
  IsLocalization.liftAlgHom (M := Submonoid.powers (gS S)) (f := aeval (t : ℂ)) fun y => by
    obtain ⟨n, hn⟩ := y.2
    change IsUnit (aeval (t : ℂ) (y : ℂ[X]))
    rw [← hn]
    exact isUnit_aeval_gS t.2 n

lemma evAt_algebraMap (t : ((↑S : Set ℂ)ᶜ : Set ℂ)) (a : ℂ[X]) :
    evAt t (algebraMap ℂ[X] (AS S) a) = a.eval (t : ℂ) := by
  rw [evAt, IsLocalization.liftAlgHom_apply, IsLocalization.lift_eq]
  simp [aeval_def, eval₂_eq_eval_map]

lemma evAt_XA (t : ((↑S : Set ℂ)ᶜ : Set ℂ)) : evAt t (XAS S) = t := by
  rw [XAS, evAt_algebraMap, eval_X]

lemma algHom_AS_ext {χ ψ : AS S →ₐ[ℂ] ℂ} (h : χ (XAS S) = ψ (XAS S)) : χ = ψ := by
  have h1 : χ.comp (IsScalarTower.toAlgHom ℂ ℂ[X] (AS S)) = ψ.comp (IsScalarTower.toAlgHom ℂ ℂ[X] (AS S)) :=
    Polynomial.algHom_ext (by simpa [XAS] using h)
  exact IsLocalization.algHom_ext (Submonoid.powers (gS S)) h1

lemma algHom_AS_mem (χ : AS S →ₐ[ℂ] ℂ) : χ (XAS S) ∉ S := by
  intro hs
  have hu : IsUnit (algebraMap ℂ[X] (AS S) (gS S)) :=
    IsLocalization.map_units (AS S) (⟨gS S, 1, pow_one _⟩ : Submonoid.powers (gS S))
  have hψ : ∀ q : ℂ[X], χ (algebraMap ℂ[X] (AS S) q) = q.eval (χ (XAS S)) := by
    intro q
    have h0 : χ.comp (IsScalarTower.toAlgHom ℂ ℂ[X] (AS S)) = aeval (χ (XAS S)) :=
      Polynomial.algHom_ext (by simp [XAS])
    have := congrArg (fun φ : ℂ[X] →ₐ[ℂ] ℂ => φ q) h0
    simpa [Polynomial.coe_aeval_eq_eval] using this
  have h2 : χ (algebraMap ℂ[X] (AS S) (gS S)) = 0 := by
    rw [hψ, eval_gS]
    exact Finset.prod_eq_zero hs (sub_self _)
  exact (hu.map χ).ne_zero h2

/-- **`Pt (Spec A) = ℂ ∖ S`** (on algebra maps). -/
def asPtHomeo (S : Finset ℂ) : AffPt (AS S) ≃ₜ ((↑S : Set ℂ)ᶜ : Set ℂ) where
  toFun χ := ⟨χ (XAS S), algHom_AS_mem χ⟩
  invFun t := evAt t
  left_inv χ := algHom_AS_ext (by rw [evAt_XA])
  right_inv t := Subtype.ext (evAt_XA t)
  continuous_toFun := (AffPt.continuous_apply _).subtype_mk _
  continuous_invFun := by
    rw [AffPt.continuous_iff]
    intro a
    obtain ⟨⟨q, ⟨_, n, rfl⟩⟩, rfl⟩ := IsLocalization.mk'_surjective (Submonoid.powers (gS S)) a
    have hform : ∀ t : ((↑S : Set ℂ)ᶜ : Set ℂ),
        evAt t (IsLocalization.mk' (AS S) q (⟨gS S ^ n, n, rfl⟩ : Submonoid.powers (gS S))) =
          q.eval (t : ℂ) / (gS S).eval (t : ℂ) ^ n := by
      intro t
      rw [eq_div_iff (pow_ne_zero _ (eval_gS_ne_zero t.2)), ← eval_pow, ← evAt_algebraMap,
        ← evAt_algebraMap, ← map_mul, IsLocalization.mk'_spec]
    simp only [hform]
    refine Continuous.div (q.continuous.comp continuous_subtype_val)
      (((gS S).continuous.comp continuous_subtype_val).pow n) fun t => ?_
    exact pow_ne_zero _ (eval_gS_ne_zero t.2)

section points

variable {E : Type} [TopologicalSpace E] {p : E → ((↑S : Set ℂ)ᶜ : Set ℂ)}

/-- Evaluation `E → Pt(B)`. -/
def evBPt (e : E) : AffPt (modAlg S p) := evB e

lemma evBPt_apply (e : E) (b : modAlg S p) : evBPt e b = (b : E → ℂ) e := rfl

variable (hp : IsCoveringMap p) (hfin : ∀ y, (p ⁻¹' {y}).Finite)

include hp in
lemma continuous_evBPt : Continuous (evBPt (S := S) (p := p)) := by
  rw [AffPt.continuous_iff]
  intro b
  exact continuous_of_isHoloCov hp b.2.1

include hp hfin in
lemma injective_evBPt : Function.Injective (evBPt (S := S) (p := p)) := by
  classical
  intro e₁ e₂ h
  by_contra hne
  by_cases hpp : p e₁ = p e₂
  · have hF : ∀ y ∈ ({e₁, e₂} : Finset E), ∀ z ∈ ({e₁, e₂} : Finset E), p y = p z := by
      intro y hy z hz
      simp only [Finset.mem_insert, Finset.mem_singleton] at hy hz
      rcases hy with rfl | rfl <;> rcases hz with rfl | rfl <;> simp [hpp]
    obtain ⟨L, hL1, hL0⟩ := exists_lagrange hp hfin {e₁, e₂} hF (Finset.mem_insert_self e₁ _)
    have h1 := congrArg (fun χ : AffPt (modAlg S p) => χ L) h
    simp only [evBPt_apply] at h1
    rw [hL1, hL0 e₂ (by simp) (Ne.symm hne)] at h1
    exact one_ne_zero h1
  · have h1 := congrArg (fun χ : AffPt (modAlg S p) => χ (coordB S p)) h
    exact hpp (Subtype.ext h1)

include hp hfin in
lemma surjective_evBPt : Function.Surjective (evBPt (S := S) (p := p)) := by
  intro χ
  haveI : (RingHom.ker χ).IsMaximal :=
    RingHom.ker_isMaximal_of_surjective _ fun c => ⟨algebraMap ℂ _ c, by simp⟩
  obtain ⟨x, hx⟩ := exists_eq_ker_evB hp hfin (RingHom.ker χ)
  refine ⟨x, AlgHom.ext fun b => ?_⟩
  have hmem : b - algebraMap ℂ (modAlg S p) ((b : E → ℂ) x) ∈ RingHom.ker (evB (S := S) (p := p) x) := by
    simp [RingHom.mem_ker]
  rw [← hx, RingHom.mem_ker, map_sub, AlgHom.commutes, Algebra.algebraMap_self, RingHom.id_apply,
    sub_eq_zero] at hmem
  exact hmem.symm

/-- The projection `Pt(B) → ℂ ∖ S`. -/
def piBPt : AffPt (modAlg S p) → ((↑S : Set ℂ)ᶜ : Set ℂ) :=
  asPtHomeo S ∘ AffPt.comap (IsScalarTower.toAlgHom ℂ (AS S) (modAlg S p))

lemma piBPt_evBPt (e : E) : piBPt (evBPt (S := S) (p := p) e) = p e := by
  apply Subtype.ext
  change evB e (algebraMap (AS S) (modAlg S p) (XAS S)) = (p e : ℂ)
  rw [XAS, ← coordB_eq_algebraMap]
  rfl

lemma continuous_piBPt : Continuous (piBPt (S := S) (p := p)) :=
  (asPtHomeo S).continuous.comp (AffPt.continuous_comap _)

instance t2Space_affPtB (R : Type) [CommRing R] [Algebra ℂ R] : T2Space (AffPt R) :=
  AffPt.isEmbedding_eval.t2Space

/-- **The points of `Spec B` are `E`.** -/
def evBHomeo : E ≃ₜ AffPt (modAlg S p) :=
  (Equiv.ofBijective _ ⟨injective_evBPt hp hfin, surjective_evBPt hp hfin⟩).toHomeomorphOfContinuousClosed
    (continuous_evBPt hp) (by
      have hprop : IsProperMap (piBPt (S := S) (p := p) ∘ evBPt) := by
        have : piBPt (S := S) (p := p) ∘ evBPt = p := funext piBPt_evBPt
        rw [this]
        exact hp.isProperMap_of_finite hfin
      exact (isProperMap_of_comp_of_t2 (continuous_evBPt hp) continuous_piBPt hprop).isClosedMap)

lemma evBHomeo_apply (e : E) : evBHomeo hp hfin e = evBPt e := rfl

end points

end Artin

end StableAdams.EtaleHomotopyType
