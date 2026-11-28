module

public import StableAdams.RingTheory.Localization.Int.AtPrime
import Mathlib.CategoryTheory.Category.Init
import Mathlib.Data.Nat.Totient
import Mathlib.Data.Rat.Floor
import Mathlib.Data.Sym.Sym2.Init
import Mathlib.RingTheory.Nakayama
import Mathlib.Tactic.Continuity.Init
import Mathlib.Tactic.NormNum.GCD
import Mathlib.Tactic.Positivity.Finset

@[expose] public section

/-!
# Cyclic lifting over `ℤ_{(p)}`
-/

namespace StableAdams.ArithmeticFractureSquare.PLocal

variable (p : ℕ) [Fact p.Prime] {M : Type} [AddCommGroup M] [Module (R p) M] [Module.Finite (R p) M]

/-- The ideal `pR`. -/
noncomputable abbrev pI : Ideal (R p) := Ideal.span {pR p}

theorem pI_eq : pI p = IsLocalRing.maximalIdeal (R p) := (maximalIdeal_eq p).symm

theorem pI_le_jacobson : pI p ≤ Ideal.jacobson ⊥ := by
  rw [pI_eq]
  exact IsLocalRing.maximalIdeal_le_jacobson ⊥

/-- If `M/pM = 0` then `M = 0`. -/
theorem eq_bot_of_quotient_trivial (h : pI p • (⊤ : Submodule (R p) M) = ⊤) :
    (⊤ : Submodule (R p) M) = ⊥ :=
  Submodule.eq_bot_of_le_smul_of_le_jacobson_bot (pI p) ⊤ (Module.finite_def.mp inferInstance)
    h.ge (pI_le_jacobson p)

instance : (pI p).IsMaximal := by rw [pI_eq]; infer_instance

/-- If `M/pM ≃ R/pR` and `p` is injective on `M`, any lift of a nonzero residue generates
`M` freely: `a ↦ a • x` is an isomorphism `R → M`. -/
theorem bijective_smul_of_residue (e : (M ⧸ pI p • (⊤ : Submodule (R p) M)) ≃ₗ[R p] (R p ⧸ pI p))
    (hp : Function.Injective fun m : M => pR p • m) (x : M)
    (hx : Submodule.Quotient.mk (p := pI p • (⊤ : Submodule (R p) M)) x ≠ 0) :
    Function.Bijective fun a : R p => a • x := by
  let _ : Field (R p ⧸ pI p) := Ideal.Quotient.field _
  constructor
  · intro a b hab
    simp only at hab
    rw [← sub_eq_zero]
    by_contra hne
    obtain ⟨u, j, hu⟩ := eq_unit_mul_pow p (a - b) hne
    have h0 : (a - b) • x = 0 := by rw [sub_smul, hab, sub_self]
    rw [hu, mul_smul, u.isUnit.smul_eq_zero] at h0
    have key : ∀ j : ℕ, pR p ^ j • x = 0 → x = 0 := by
      intro j
      induction j with
      | zero => intro h; simpa using h
      | succ j ih =>
        intro h
        rw [pow_succ', mul_smul] at h
        exact ih (hp (h.trans (smul_zero _).symm))
    have : x = 0 := key j h0
    exact hx (by rw [this, Submodule.Quotient.mk_zero])
  · have hspan : (⊤ : Submodule (R p) M) ≤ Submodule.span (R p) {x} ⊔ pI p • ⊤ := by
      intro y _
      have hex : e (Submodule.Quotient.mk x) ≠ 0 := by
        intro h0
        exact hx (e.injective (h0.trans e.map_zero.symm))
      obtain ⟨c, hc⟩ := Ideal.Quotient.mk_surjective
        (e (Submodule.Quotient.mk y) / e (Submodule.Quotient.mk x))
      have key : Submodule.Quotient.mk (p := pI p • (⊤ : Submodule (R p) M)) y =
          c • Submodule.Quotient.mk x := by
        apply e.injective
        rw [map_smul, Algebra.smul_def, Ideal.Quotient.algebraMap_eq, hc, div_mul_cancel₀ _ hex]
      have hmem : y - c • x ∈ pI p • (⊤ : Submodule (R p) M) := by
        rw [← Submodule.Quotient.eq, Submodule.Quotient.mk_smul, key]
      have : y = c • x + (y - c • x) := by abel
      rw [this]
      exact Submodule.add_mem_sup (Submodule.smul_mem _ c (Submodule.mem_span_singleton_self x)) hmem
    have htop : Submodule.span (R p) {x} = ⊤ :=
      eq_top_iff.mpr (Submodule.le_of_le_smul_of_le_jacobson_bot
        (Module.finite_def.mp inferInstance) (pI_le_jacobson p) hspan)
    intro y
    have : y ∈ Submodule.span (R p) {x} := htop ▸ Submodule.mem_top
    obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp this
    exact ⟨a, ha⟩

end StableAdams.ArithmeticFractureSquare.PLocal
