module

public import StableAdams.Geometry.ComplexAnalytic.RiemannExistence.PuncturedLine.FormallyUnramified
public import Mathlib.RingTheory.DedekindDomain.Basic
public import Mathlib.RingTheory.Etale.Basic
import Mathlib.Algebra.AffineMonoid.UniqueSums
import Mathlib.RingTheory.Etale.Weakly
import Mathlib.RingTheory.Finiteness.ModuleFinitePresentation
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.RingTheory.SimpleRing.Principal
import Mathlib.RingTheory.Smooth.Fiber
import Mathlib.RingTheory.TotallySplit
import Mathlib.RingTheory.WittVector.IsPoly
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.Linter.HaveILetI
import Mathlib.Tactic.Polynomial.Basic
import Mathlib.Tactic.ReduceModChar
import Mathlib.Topology.Algebra.Module.Cardinality
import StableAdams.Geometry.ComplexAnalytic.RiemannExistence.PuncturedLine.FiberInterpolation
import StableAdams.Geometry.ComplexAnalytic.RiemannExistence.PuncturedLine.Finite
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# `B = modAlg S p` is a finite étale `A`-algebra

* `isDedekindDomain_AS`: `A = ℂ[t, 1/∏(t - s)]` is a Dedekind domain.
* `eq_zero_of_φB_mul_eq_zero`: `B` has no `A`-torsion (its elements are continuous functions, and a
  nonzero element of `A` vanishes only over finitely many points).
* **`etale_modAlg`**: `Algebra.Etale A B` (finite presentation + flat + formally unramified).
-/

noncomputable section

open Set Topology Filter Polynomial

namespace StableAdams.EtaleHomotopyType

namespace Artin

lemma gS_ne_zero (S : Finset ℂ) : gS S ≠ 0 :=
  Finset.prod_ne_zero_iff.2 fun s _ => X_sub_C_ne_zero s

lemma powers_le_nonZeroDivisors (S : Finset ℂ) : Submonoid.powers (gS S) ≤ nonZeroDivisors ℂ[X] :=
  powers_le_nonZeroDivisors_of_noZeroDivisors (gS_ne_zero S)

instance isDomain_AS (S : Finset ℂ) : IsDomain (AS S) :=
  IsLocalization.isDomain_of_le_nonZeroDivisors (M := Submonoid.powers (gS S)) (S := AS S)
    (powers_le_nonZeroDivisors S)

instance isDedekindDomain_AS (S : Finset ℂ) : IsDedekindDomain (AS S) :=
  IsLocalization.isDedekindDomain ℂ[X] (powers_le_nonZeroDivisors S) (AS S)

variable {S : Finset ℂ} {E : Type} [TopologicalSpace E] {p : E → ((↑S : Set ℂ)ᶜ : Set ℂ)}
variable (hp : IsCoveringMap p) (hfin : ∀ y, (p ⁻¹' {y}).Finite)

include hp in
/-- **`B` has no `A`-torsion.** -/
lemma eq_zero_of_φB_mul_eq_zero {r : AS S} (hr : r ≠ 0) {b : modAlg S p} (h : φB S p r * b = 0) :
    b = 0 := by
  obtain ⟨⟨a, ⟨_, n, rfl⟩⟩, hra⟩ := IsLocalization.mk'_surjective (Submonoid.powers (gS S)) r
  have ha0 : a ≠ 0 := by
    rintro rfl
    apply hr
    rw [← hra]
    exact IsLocalization.mk'_zero _
  have hval : ∀ e, ((φB S p r : modAlg S p) : E → ℂ) e = a.eval (p e : ℂ) / (gS S).eval (p e : ℂ) ^ n := by
    intro e; rw [← hra]; exact φB_mk' a n e
  apply Subtype.ext
  funext e
  by_contra hbe
  have hbc : Continuous (b : E → ℂ) := continuous_of_isHoloCov hp b.2.1
  have hW : IsOpen {y : E | (b : E → ℂ) y ≠ 0} := isOpen_ne_fun hbc continuous_const
  have hpW : IsOpen ((fun y : E => (p y : ℂ)) '' {y : E | (b : E → ℂ) y ≠ 0}) := by
    rw [show (fun y : E => (p y : ℂ)) '' {y : E | (b : E → ℂ) y ≠ 0} =
        Subtype.val '' (p '' {y : E | (b : E → ℂ) y ≠ 0}) by rw [image_image]]
    exact (isOpen_compl_finset S).isOpenMap_subtype_val _ (hp.isOpenMap _ hW)
  have hroots : (a.rootSet ℂ).Countable := (a.rootSet_finite ℂ).countable
  obtain ⟨_, ⟨y, hy, rfl⟩, hyz⟩ := (hroots.dense_compl ℂ).inter_open_nonempty _ hpW ⟨_, e, hbe, rfl⟩
  have hy0 := congrArg (fun c : modAlg S p => (c : E → ℂ) y) h
  simp only [Subalgebra.coe_mul, Pi.mul_apply, ZeroMemClass.coe_zero, Pi.zero_apply] at hy0
  rw [hval y] at hy0
  have hane : a.eval (p y : ℂ) ≠ 0 := fun h0 => hyz ((mem_rootSet_of_ne ha0).2 (by simpa using h0))
  have hgne : (gS S).eval (p y : ℂ) ^ n ≠ 0 := pow_ne_zero _ (eval_gS_ne_zero (p y).2)
  exact hy (mul_eq_zero.1 hy0 |>.resolve_left (div_ne_zero hane hgne))

include hp in
lemma isTorsionFree_modAlg : Module.IsTorsionFree (AS S) (modAlg S p) := by
  refine ⟨fun r hr b₁ b₂ hb => ?_⟩
  have hr0 : r ≠ 0 := fun h => by
    have := hr.1
    rw [h] at this
    exact zero_ne_one (this.eq_iff.1 (by simp : (0 : AS S) * 0 = 0 * 1))
  have : φB S p r * (b₁ - b₂) = 0 := by
    rw [mul_sub, sub_eq_zero]
    exact hb
  exact sub_eq_zero.1 (eq_zero_of_φB_mul_eq_zero hp hr0 this)

include hp hfin in
/-- **`B` is a finite étale `A`-algebra.** -/
theorem etale_modAlg : Algebra.Etale (AS S) (modAlg S p) := by
  haveI : Module.Finite (AS S) (modAlg S p) := finite_modAlg hp hfin
  haveI : Algebra.FinitePresentation (AS S) (modAlg S p) :=
    (Algebra.FinitePresentation.of_finiteType (R := AS S)).1 inferInstance
  haveI := isTorsionFree_modAlg hp
  haveI := formallyUnramified_modAlg hp hfin
  exact Algebra.Etale.of_formallyUnramified_of_flat

end Artin

end StableAdams.EtaleHomotopyType
