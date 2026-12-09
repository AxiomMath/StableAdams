module

public import StableAdams.RingTheory.Etale.FiberCount.DedekindBase
public import Mathlib.RingTheory.FiniteType
import Mathlib.Tactic.Lemma
import StableAdams.AlgebraicGeometry.Analytification.FiniteMap
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Reduced fibres

For a complex point `z` of `A`, `RedFib C z` states that the fibre `C ⧸ m_z C` is reduced in the
sense that functions vanishing on all its complex points lie in `m_z C`; this is `evFib z`
injective (`injective_evFib_iff`). For `C` finite over a finite-type `ℂ`-algebra `A`, every fibre
has finitely many complex points (`finite_fibPt`).
-/

noncomputable section

open Set Polynomial StableAdams.AlgebraicPermutativeCategories TensorProduct IsLocalRing

namespace StableAdams.EtaleHomotopyType

namespace Artin

variable {A C : Type} [CommRing A] [Algebra ℂ A] [CommRing C] [Algebra ℂ C] [Algebra A C]
  [IsScalarTower ℂ A C]

variable (C) in
/-- The fibre over `z` is reduced: functions vanishing at all its points lie in `m_z C`. -/
def RedFib (z : AffPt A) : Prop :=
  ∀ c : C, (∀ w : FibPt (C := C) z, w.1 c = 0) → c ∈ Jz (C := C) z

lemma injective_evFib_iff (z : AffPt A) : Function.Injective (evFib (C := C) z) ↔ RedFib C z := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  constructor
  · intro h c hc
    have := h (Submodule.Quotient.mk c) (funext fun w => hc w)
    exact (Submodule.Quotient.mk_eq_zero _).1 this
  · intro h x hx
    obtain ⟨c, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    exact (Submodule.Quotient.mk_eq_zero _).2 (h c fun w => congrFun hx w)

variable [Module.Finite A C] [Algebra.FiniteType ℂ A]

lemma finite_fibPt (z : AffPt A) : Finite (FibPt (C := C) z) := by
  have hφ : (φAC A C).toRingHom.Finite := by
    change (algebraMap A C).Finite
    exact RingHom.finite_algebraMap.2 inferInstance
  exact (finite_fibre hφ z).to_subtype

variable [IsDedekindDomain A] [Module.IsTorsionFree A C]

end Artin

end StableAdams.EtaleHomotopyType
