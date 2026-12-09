module

public import StableAdams.AlgebraicTopology.SingularHomology.MayerVietoris.ConnectingClass
public import Mathlib.RingTheory.Finiteness.Defs
import Mathlib.Algebra.Module.StablyFree.Basic
import Mathlib.LinearAlgebra.Matrix.FiniteDimensional
import Mathlib.RingTheory.Coalgebra.IsFrobenius
import Mathlib.RingTheory.HopfAlgebra.Basic
import Mathlib.Tactic.Lemma
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Finiteness of cohomology through Mayer–Vietoris

Used to show that the fibre
cohomology `H¹(F_b; 𝔽_p)` of an elementary fibration is finite, so its local system is a finite covering.

* `Phi0`: the class map `(a, b) ↦ [a + b] ∈ H_{n+1}(A ∪ B)` on Mayer–Vietoris pairs; `Phi0_surjective`;
* `exists_factor_mod`: a linear map vanishing on the kernel of `T` factors through `T` (vector spaces);
* **`finite_H_sup`**: if `H^{n+1}(A) = H^{n+1}(B) = 0` and `H^n(A ∩ B)` is finite-dimensional, then
  `H^{n+1}(A ∪ B)` is finite-dimensional (the class map factors through `[∂a] ∈ H_n(A ∩ B)`, `Tmap`).
-/

noncomputable section

open CategoryTheory Limits Simplicial StableAdams.ArithmeticFractureSquare.FieldDuality

namespace StableAdams.AlgebraicPermutativeCategories.HigherKilling

universe u

variable {k : Type u} [Field k] {K : SSet.{u}} (A B : K.Subcomplex) (n : ℕ)

/-- The class map on Mayer–Vietoris pairs. -/
def Phi0 : MVpairs (k := k) A B n →ₗ[k] H (Ch k ((A ⊔ B : K.Subcomplex) : SSet.{u})) (n + 1) :=
  (Submodule.comap (Z _ (n + 1)).subtype (StableAdams.ArithmeticFractureSquare.FieldDuality.B _ (n + 1))).mkQ ∘ₗ
    LinearMap.codRestrict (Z _ (n + 1)) (sumLift A B n) (sumLift_cycle A B n)

lemma phimap_eq_Phi0 (c : StableAdams.EtaleHomotopyType.ConstCoh.H k ((A ⊔ B : K.Subcomplex) : SSet.{u}) (n + 1))
    (p : MVpairs (k := k) A B n) : Phimap A B n c p = dualityEquiv _ (n + 1) c (Phi0 A B n p) := rfl

theorem Phi0_surjective : Function.Surjective (Phi0 (k := k) A B n) := by
  intro h
  obtain ⟨⟨x, hx⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ h
  have hzS := map_mem_SubCh (R := k) (A ⊔ B) (n + 1) x
  obtain ⟨a, ha, b, hb, hab⟩ := exists_sup_split A B (n + 1) hzS
  have hdz : ((Ch k K).d (n + 1) n).hom (chm (A ⊔ B).ι (n + 1) x) = 0 := by
    rw [map_comm]
    change chm (A ⊔ B).ι n (dOut _ (n + 1) x) = 0
    rw [LinearMap.mem_ker.1 hx, map_zero]
  have hd : ((Ch k K).d (n + 1) n).hom a + ((Ch k K).d (n + 1) n).hom b = 0 := by
    rw [← map_add, hab]; exact hdz
  refine ⟨⟨(a, b), ha, hb, hd⟩, ?_⟩
  change Submodule.Quotient.mk _ = Submodule.Quotient.mk _
  congr 1
  apply Subtype.ext
  change liftL (A ⊔ B) (n + 1) _ = x
  apply liftL_eq
  exact hab.symm

/-- A linear map vanishing on the kernel of `T` factors through `T`. -/
lemma exists_factor_mod {M N P : Type u} [AddCommGroup M] [Module k M] [AddCommGroup N] [Module k N]
    [AddCommGroup P] [Module k P] (T : M →ₗ[k] N) (φ : M →ₗ[k] P) (h : ∀ x, T x = 0 → φ x = 0) :
    ∃ ψ : N →ₗ[k] P, ∀ x, ψ (T x) = φ x := by
  let φ' := (LinearMap.ker T).liftQ φ (fun x hx => LinearMap.mem_ker.2 (h x (LinearMap.mem_ker.1 hx)))
  obtain ⟨ψ, hψ⟩ := LinearMap.exists_extend (φ' ∘ₗ T.quotKerEquivRange.symm.toLinearMap)
  refine ⟨ψ, fun x => ?_⟩
  have := LinearMap.congr_fun hψ ⟨T x, LinearMap.mem_range_self T x⟩
  simp only [LinearMap.coe_comp, Function.comp_apply, Submodule.coe_subtype, LinearEquiv.coe_coe,
    LinearMap.quotKerEquivRange_symm_apply_image] at this
  rw [this]
  rfl

/-- **Finiteness through Mayer–Vietoris.** -/
theorem finite_H_sup
    (hA : ∀ c : StableAdams.EtaleHomotopyType.ConstCoh.H k (A : SSet.{u}) (n + 1), c = 0)
    (hB : ∀ c : StableAdams.EtaleHomotopyType.ConstCoh.H k (B : SSet.{u}) (n + 1), c = 0)
    (hI : Module.Finite k (StableAdams.EtaleHomotopyType.ConstCoh.H k ((A ⊓ B : K.Subcomplex) : SSet.{u}) n)) :
    Module.Finite k (StableAdams.EtaleHomotopyType.ConstCoh.H k ((A ⊔ B : K.Subcomplex) : SSet.{u}) (n + 1)) := by
  have hI' : Module.Finite k (H (Ch k ((A ⊓ B : K.Subcomplex) : SSet.{u})) n) := by
    rw [← Module.finite_dual_iff (K := k)]
    exact Module.Finite.equiv (dualityEquiv _ n)
  have hker : ∀ p, Tmap (k := k) A B n p = 0 → Phi0 A B n p = 0 := by
    intro p hp
    rw [← Module.forall_dual_apply_eq_zero_iff k]
    intro φ
    have := phimap_eq_zero A B n ((dualityEquiv _ (n + 1)).symm φ) (hA _) (hB _) p hp
    rw [phimap_eq_Phi0, LinearEquiv.apply_symm_apply] at this
    exact this
  obtain ⟨ψ, hψ⟩ := exists_factor_mod (Tmap A B n) (Phi0 A B n) hker
  have hsurj : Function.Surjective ψ := fun h => by
    obtain ⟨p, rfl⟩ := Phi0_surjective A B n h
    exact ⟨_, hψ p⟩
  have : Module.Finite k (H (Ch k ((A ⊔ B : K.Subcomplex) : SSet.{u})) (n + 1)) :=
    Module.Finite.of_surjective ψ hsurj
  exact Module.Finite.equiv (dualityEquiv _ (n + 1)).symm

end StableAdams.AlgebraicPermutativeCategories.HigherKilling
