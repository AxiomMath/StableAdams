module

public import Mathlib.RingTheory.Etale.Basic
public import StableAdams.RingTheory.Etale.FiberCount.ReducedFiber
import Mathlib.RingTheory.Coalgebra.IsFrobenius
import Mathlib.RingTheory.Etale.Weakly
import Mathlib.RingTheory.Finiteness.ModuleFinitePresentation
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.HopfAlgebra.Basic
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.RingTheory.SimpleRing.Principal
import Mathlib.RingTheory.TotallySplit
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Fibres of finite étale algebras

Let `A` be a domain of finite type over `ℂ` and `C` a finite étale `A`-algebra. For a complex point
`z` of `A`, let `F_z` be the complex points of `C` over `z`.

* `finrank_quot_eq_of_flat`: `dim_ℂ (C ⧸ m_z C) = rank_A C` for `C` finite and flat.
* `redFib_of_etale`: the fibre `C ⧸ m_z C` is reduced. It is unramified over `A ⧸ m_z ≅ ℂ`, hence a
  product of copies of `ℂ` (`equivPiOfIsSepClosed`).
* **`card_fibPt_eq_finrank_of_etale`**: `#F_z = rank_A C`.
-/

noncomputable section

open Set Polynomial StableAdams.AlgebraicPermutativeCategories TensorProduct

namespace StableAdams.EtaleHomotopyType

namespace Artin

variable {A C : Type} [CommRing A] [Algebra ℂ A] [CommRing C] [Algebra ℂ C] [Algebra A C]
  [IsScalarTower ℂ A C]

set_option synthInstance.maxHeartbeats 400000 in
/-- **Fibre dimension of flat finite algebras.** -/
theorem finrank_quot_eq_of_flat [IsDomain A] [Module.Finite A C] [Module.Flat A C] (z : AffPt A) :
    Module.finrank ℂ (C ⧸ Jz (C := C) z) = Module.finrank A C := by
  set m := RingHom.ker z
  have : m.IsMaximal := isMaximal_ker z
  have hfib := Ideal.finrank_fiber_eq_finrank (M := C) m
  set κ := m.ResidueField
  have hbij : Function.Bijective (algebraMap (A ⧸ m) κ) := m.bijective_algebraMap_quotient_residueField
  let e₁ : (A ⧸ m) ≃ₐ[A] κ := AlgEquiv.ofBijective (IsScalarTower.toAlgHom A (A ⧸ m) κ) hbij
  let e : κ ⊗[A] C ≃ₗ[A] C ⧸ Jz (C := C) z :=
    (TensorProduct.congr e₁.symm.toLinearEquiv (LinearEquiv.refl A C)) ≪≫ₗ quotTensorEquivQuotSMul C m
  have h1 : Module.finrank ℂ (C ⧸ Jz (C := C) z) = Module.finrank ℂ (κ ⊗[A] C) :=
    (e.restrictScalars ℂ).finrank_eq.symm
  have hκ : Function.Bijective (algebraMap ℂ κ) := by
    rw [IsScalarTower.algebraMap_eq ℂ (A ⧸ m) κ, RingHom.coe_comp]
    exact hbij.comp (bijective_algebraMap_quot z)
  have h3 : Module.finrank ℂ κ = 1 := by
    rw [← (LinearEquiv.ofBijective (Algebra.linearMap ℂ κ) hκ).finrank_eq, Module.finrank_self]
  have h2 : Module.finrank ℂ (κ ⊗[A] C) = Module.finrank ℂ κ * Module.finrank κ (κ ⊗[A] C) :=
    (Module.finrank_mul_finrank ℂ κ (κ ⊗[A] C)).symm
  rw [h1, h2, h3, one_mul]
  exact hfib

set_option synthInstance.maxHeartbeats 400000 in
/-- **Fibres of finite étale algebras are reduced.** -/
theorem redFib_of_etale [Module.Finite A C] [Algebra.FormallyUnramified A C] (z : AffPt A) :
    RedFib C z := by
  classical
  intro c hc
  set m := RingHom.ker z
  have : m.IsMaximal := isMaximal_ker z
  set F := C ⧸ m.map (algebraMap A C)
  have hur : Algebra.FormallyUnramified (A ⧸ m) F := inferInstance
  let e₀ : ℂ ≃ₐ[ℂ] A ⧸ m := AlgEquiv.ofBijective (Algebra.ofId ℂ (A ⧸ m)) (bijective_algebraMap_quot z)
  have : Algebra.FormallyUnramified ℂ (A ⧸ m) := Algebra.FormallyUnramified.of_equiv e₀
  have : IsScalarTower ℂ (A ⧸ m) F := IsScalarTower.of_algebraMap_eq fun r => by
    change Ideal.Quotient.mk _ (algebraMap ℂ C r) =
      algebraMap (A ⧸ m) F (Ideal.Quotient.mk m (algebraMap ℂ A r))
    rw [Ideal.Quotient.algebraMap_quotient_map_quotient, ← IsScalarTower.algebraMap_apply]
  have : Algebra.FormallyUnramified ℂ F := Algebra.FormallyUnramified.comp ℂ (A ⧸ m) F
  have : Module.Finite A F := Module.Finite.of_surjective
    ((Ideal.Quotient.mkₐ A (m.map (algebraMap A C))).toLinearMap) Ideal.Quotient.mk_surjective
  have : Module.Finite (A ⧸ m) F := Module.Finite.of_restrictScalars_finite A (A ⧸ m) F
  have : Module.Finite ℂ (A ⧸ m) := Module.Finite.equiv e₀.toLinearEquiv
  have : Module.Finite ℂ F := Module.Finite.trans (A ⧸ m) F
  have : Algebra.EssFiniteType ℂ F := inferInstance
  have : Algebra.FormallyEtale ℂ F := Algebra.FormallyEtale.of_formallyUnramified_of_field ℂ F
  let Φ := Algebra.FormallyEtale.equivPiOfIsSepClosed ℂ F
  have hmk : ∀ a : A, Ideal.Quotient.mk (m.map (algebraMap A C)) (algebraMap A C a) =
      algebraMap ℂ F (z a) := by
    intro a
    change _ = Ideal.Quotient.mk _ (algebraMap ℂ C (z a))
    rw [IsScalarTower.algebraMap_apply ℂ A C, Ideal.Quotient.eq, ← map_sub]
    refine Ideal.mem_map_of_mem _ ?_
    rw [RingHom.mem_ker, map_sub, AlgHom.commutes, Algebra.algebraMap_self_apply, sub_self]
  have hc' : Ideal.Quotient.mk (m.map (algebraMap A C)) c = 0 := by
    apply Φ.injective
    rw [map_zero]
    funext p
    let φ : F →ₐ[ℂ] ℂ := (Pi.evalAlgHom ℂ (fun _ => ℂ) p).comp Φ.toAlgHom
    let w : AffPt C := φ.comp (Ideal.Quotient.mkₐ ℂ (m.map (algebraMap A C)))
    have hw : AffPt.comap (φAC A C) w = z := by
      ext a
      change φ (Ideal.Quotient.mk _ (algebraMap A C a)) = z a
      rw [hmk, AlgHom.commutes, Algebra.algebraMap_self_apply]
    exact hc ⟨w, hw⟩
  rw [mem_Jz_iff]
  exact Ideal.Quotient.eq_zero_iff_mem.1 hc'

set_option synthInstance.maxHeartbeats 400000 in
/-- **Fibres of finite étale algebras have `rank` points.** -/
theorem card_fibPt_eq_finrank_of_etale [IsDomain A] [Algebra.FiniteType ℂ A] [Module.Finite A C]
    [Algebra.Etale A C] (z : AffPt A) :
    Nat.card (FibPt (C := C) z) = Module.finrank A C := by
  have : Finite (FibPt (C := C) z) := finite_fibPt z
  have : Fintype (FibPt (C := C) z) := Fintype.ofFinite _
  have hs := surjective_evFib (C := C) z
  have hi := (injective_evFib_iff (C := C) z).2 (redFib_of_etale z)
  have : FiniteDimensional ℂ (C ⧸ Jz (C := C) z) := finite_quot z
  have h1 := (LinearEquiv.ofBijective (evFib (C := C) z) ⟨hi, hs⟩).finrank_eq
  rw [Module.finrank_fintype_fun_eq_card, ← Nat.card_eq_fintype_card, finrank_quot_eq_of_flat] at h1
  exact h1.symm

end Artin

end StableAdams.EtaleHomotopyType
