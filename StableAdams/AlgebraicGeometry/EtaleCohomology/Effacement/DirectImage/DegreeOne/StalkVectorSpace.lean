/-
Copyright (c) 2026 AxiomMath. All rights reserved.
-/
module

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Algebra.Homology.DerivedCategory.Ext.Basic
import Mathlib.Algebra.Module.StablyFree.Basic
import Mathlib.Combinatorics.Quiver.ReflQuiver
import Mathlib.RingTheory.SimpleRing.Principal
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# `p`-torsion classes and finite `p`-torsion groups

* **`ext_nsmul_eq_zero`**: if `p • 𝟙_K = 0`, every class in `Ext^n(A, K)` is killed by `p`;
* `nsmul_id_zmod`: `p • 𝟙 = 0` on `𝔽_p`;
* **`exists_addEquiv_zmod_of_torsion`**: a finite abelian group killed by a prime `p` is
  `≃+ (Fin r → 𝔽_p)` for some `r`.
-/

noncomputable section

open CategoryTheory Limits TopologicalSpace Opposite Abelian

namespace StableAdams.EtaleHomotopyType.ConstructibleEffacement

/-- **Classes with `p`-torsion coefficients are `p`-torsion.** -/
lemma ext_nsmul_eq_zero {C : Type*} [Category C] [Abelian C] [HasExt.{0} C] {A K : C} {n : ℕ} (p : ℕ)
    (hK : p • 𝟙 K = 0) (x : Ext.{0} A K n) : p • x = 0 := by
  let φ : (K ⟶ K) →+ Ext.{0} A K n :=
    { toFun := fun f => x.comp (Ext.mk₀ f) (add_zero n)
      map_zero' := by rw [Ext.mk₀_zero, Ext.comp_zero]
      map_add' := fun f g => by rw [Ext.mk₀_add, Ext.comp_add] }
  have h1 : φ (𝟙 K) = x := Ext.comp_mk₀_id x
  rw [← h1, ← map_nsmul, hK, map_zero]

/-- `p • 𝟙 = 0` on `𝔽_p`. -/
lemma nsmul_id_zmod (p : ℕ) : p • 𝟙 (AddCommGrpCat.of (ZMod p)) = 0 := by
  apply AddCommGrpCat.homAddEquiv.injective
  rw [map_nsmul, map_zero]
  refine AddMonoidHom.ext fun x => ?_
  change p • x = 0
  rw [nsmul_eq_mul, ZMod.natCast_self, zero_mul]

/-- **A finite `p`-torsion abelian group is `≃+ 𝔽_p^r`.** -/
theorem exists_addEquiv_zmod_of_torsion (p : ℕ) [Fact p.Prime] {M : Type} [AddCommGroup M] [Finite M]
    (h : ∀ x : M, p • x = 0) : ∃ r : ℕ, Nonempty (M ≃+ (Fin r → ZMod p)) := by
  let _ : Module (ZMod p) M := AddCommGroup.zmodModule (n := p) h
  have _ : Module.Finite (ZMod p) M := Module.Finite.of_finite
  exact ⟨_, ⟨(Module.finBasis (ZMod p) M).equivFun.toAddEquiv⟩⟩

end StableAdams.EtaleHomotopyType.ConstructibleEffacement
