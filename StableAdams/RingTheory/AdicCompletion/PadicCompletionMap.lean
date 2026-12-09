module

public import Mathlib.NumberTheory.Padics.PadicIntegers
import Mathlib.LinearAlgebra.TensorProduct.Prod
import Mathlib.NumberTheory.Padics.RingHoms
import Mathlib.RingTheory.WittVector.IsPoly
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.Polynomial.Basic
import Mathlib.Tactic.ReduceModChar
import Mathlib.Tactic.TypeStar
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# `p`-adic completion maps of abelian groups

For a prime `p`, an additive map `f : A →+ H` is a **`p`-adic completion map** (`IsZpComp p f`)
when there is an additive isomorphism `v : A ⊗ ℤ_p ≃+ H` with `v (a ⊗ 1) = f a`.

* `IsZpComp.congr`: transport along isomorphisms of source and target;
* `isZpComp_of_subsingleton`: the trivial case;
* `isZpComp_of_int`: `A ≅ ℤ` and `H ≅ ℤ_p` compatibly;
* `IsZpComp.prodMap`: products;
* `tmul_cong_pow`: every element of `A ⊗ ℤ_p` is congruent to some `a ⊗ 1` modulo `pᵏ`;
* **`isZpComp_coker`**: cokernels. Given exact `A₁ → A₂ → A₃ → 0` and `H₁ → H₂ → H₃ → 0` with
  compatible maps, `p`-adic completion maps on the first two terms, and `H₂` `p`-adically
  separated, the induced map `A₃ → H₃` is a `p`-adic completion map.
-/

open TensorProduct

universe u v w

noncomputable section

namespace StableAdams.ArithmeticFractureSquare.ModP.Zp

variable (p : ℕ) [hp : Fact p.Prime]

/-- **`f` is a `p`-adic completion map**: `A ⊗ ℤ_p ≃+ H` with `a ⊗ 1 ↦ f a`. -/
def IsZpComp {A H : Type*} [AddCommGroup A] [AddCommGroup H] (f : A →+ H) : Prop :=
  ∃ v : A ⊗[ℤ] ℤ_[p] ≃+ H, ∀ a, v (a ⊗ₜ 1) = f a

variable {p}

/-- Transport along isomorphisms. -/
lemma IsZpComp.congr {A H A' H' : Type*} [AddCommGroup A] [AddCommGroup H] [AddCommGroup A']
    [AddCommGroup H'] {f : A →+ H} {f' : A' →+ H'} (h : IsZpComp p f) (eA : A ≃+ A')
    (eH : H ≃+ H') (hc : ∀ a, f' (eA a) = eH (f a)) : IsZpComp p f' := by
  obtain ⟨v, hv⟩ := h
  refine ⟨((TensorProduct.congr eA.symm.toIntLinearEquiv
    (LinearEquiv.refl ℤ ℤ_[p])).toAddEquiv.trans v).trans eH, fun a' => ?_⟩
  obtain ⟨a, rfl⟩ := eA.surjective a'
  change eH (v ((TensorProduct.congr eA.symm.toIntLinearEquiv (LinearEquiv.refl ℤ ℤ_[p]))
    (eA a ⊗ₜ 1))) = _
  rw [TensorProduct.congr_tmul, LinearEquiv.refl_apply, AddEquiv.coe_toIntLinearEquiv,
    AddEquiv.symm_apply_apply, hv, hc]

/-- The trivial case. -/
lemma isZpComp_of_subsingleton {A H : Type*} [AddCommGroup A] [AddCommGroup H] [Subsingleton A]
    [Subsingleton H] (f : A →+ H) : IsZpComp p f := by
  have hs : ∀ t : A ⊗[ℤ] ℤ_[p], t = 0 := fun t => by
    induction t using TensorProduct.induction_on with
    | zero => rfl
    | tmul a z => rw [Subsingleton.elim a 0, TensorProduct.zero_tmul]
    | add x y hx hy => rw [hx, hy, add_zero]
  refine ⟨AddEquiv.ofBijective (0 : A ⊗[ℤ] ℤ_[p] →+ H)
    ⟨fun x y _ => (hs x).trans (hs y).symm, fun y => ⟨0, Subsingleton.elim _ _⟩⟩,
    fun a => Subsingleton.elim _ _⟩

/-- **The cyclic case**: `A ≅ ℤ` (`g`), `H ≅ ℤ_p` (`e`), with `f a = e (g a)`. -/
lemma isZpComp_of_int {A H : Type*} [AddCommGroup A] [AddCommGroup H] (f : A →+ H) (g : A ≃+ ℤ)
    (e : ℤ_[p] ≃+ H) (hf : ∀ a, f a = e (g a : ℤ_[p])) : IsZpComp p f := by
  refine ⟨((TensorProduct.congr g.toIntLinearEquiv (LinearEquiv.refl ℤ ℤ_[p])).toAddEquiv.trans
    (TensorProduct.lid ℤ ℤ_[p]).toAddEquiv).trans e, fun a => ?_⟩
  change e ((TensorProduct.lid ℤ ℤ_[p]) ((TensorProduct.congr g.toIntLinearEquiv
    (LinearEquiv.refl ℤ ℤ_[p])) (a ⊗ₜ 1))) = _
  rw [TensorProduct.congr_tmul, TensorProduct.lid_tmul, hf]
  congr 1
  rw [LinearEquiv.refl_apply, AddEquiv.coe_toIntLinearEquiv]
  simp

/-- **Products.** -/
lemma IsZpComp.prodMap {A H B K : Type*} [AddCommGroup A] [AddCommGroup H] [AddCommGroup B]
    [AddCommGroup K] {f : A →+ H} {g : B →+ K} (hf : IsZpComp p f) (hg : IsZpComp p g) :
    IsZpComp p (f.prodMap g) := by
  obtain ⟨v, hv⟩ := hf
  obtain ⟨w, hw⟩ := hg
  refine ⟨(TensorProduct.prodLeft ℤ ℤ A B ℤ_[p]).toAddEquiv.trans (v.prodCongr w), fun ⟨a, b⟩ => ?_⟩
  change (v.prodCongr w) ((TensorProduct.prodLeft ℤ ℤ A B ℤ_[p]) ((a, b) ⊗ₜ 1)) = (f a, g b)
  rw [TensorProduct.prodLeft_tmul]
  exact Prod.ext (hv a) (hw b)

/-! ### Density of `A ⊗ 1` -/

lemma padic_cong (z : ℤ_[p]) (k : ℕ) : ∃ (n : ℤ) (w : ℤ_[p]), z = n + (p : ℤ_[p]) ^ k * w := by
  obtain ⟨n, hn⟩ : ∃ n : ℕ, (PadicInt.toZModPow k z) = n :=
    ⟨(PadicInt.toZModPow k z).val, (ZMod.natCast_zmod_val _).symm⟩
  have h : z - n ∈ RingHom.ker (PadicInt.toZModPow (p := p) k) := by
    rw [RingHom.mem_ker, map_sub, hn, map_natCast, sub_self]
  rw [PadicInt.ker_toZModPow, Ideal.mem_span_singleton] at h
  obtain ⟨w, hw⟩ := h
  exact ⟨n, w, by rw [Int.cast_natCast]; linear_combination hw⟩

/-- **Every element of `A ⊗ ℤ_p` is congruent to some `a ⊗ 1` modulo `pᵏ`.** -/
lemma tmul_cong_pow {A : Type*} [AddCommGroup A] (t : A ⊗[ℤ] ℤ_[p]) (k : ℕ) :
    ∃ (a : A) (s : A ⊗[ℤ] ℤ_[p]), t = a ⊗ₜ 1 + p ^ k • s := by
  induction t using TensorProduct.induction_on with
  | zero => exact ⟨0, 0, by simp⟩
  | tmul a z =>
    obtain ⟨n, w, rfl⟩ := padic_cong z k
    refine ⟨n • a, a ⊗ₜ w, ?_⟩
    rw [TensorProduct.tmul_add, TensorProduct.smul_tmul, ← TensorProduct.tmul_smul, zsmul_eq_mul,
      mul_one, nsmul_eq_mul, Nat.cast_pow]
  | add x y hx hy =>
    obtain ⟨a, s, rfl⟩ := hx
    obtain ⟨b, r, rfl⟩ := hy
    exact ⟨a + b, s + r, by rw [TensorProduct.add_tmul, smul_add]; abel⟩

/-- `p`-adic separatedness. -/
def PSep (H : Type*) [AddCommGroup H] : Prop :=
  ∀ x : H, (∀ k : ℕ, ∃ y : H, p ^ k • y = x) → x = 0

/-- **Two additive maps agreeing on `A ⊗ 1` agree** when the target is `p`-adically separated. -/
lemma tensor_hom_ext_padic {A H : Type*} [AddCommGroup A] [AddCommGroup H] (hH : PSep (p := p) H)
    (φ ψ : A ⊗[ℤ] ℤ_[p] →+ H) (h : ∀ a, φ (a ⊗ₜ 1) = ψ (a ⊗ₜ 1)) : φ = ψ := by
  ext t
  refine sub_eq_zero.1 (hH _ fun k => ?_)
  obtain ⟨a, s, rfl⟩ := tmul_cong_pow (p := p) t k
  exact ⟨φ s - ψ s, by rw [map_add, map_add, h, map_nsmul, map_nsmul, smul_sub]; abel⟩

/-! ### Cokernels -/

section Coker

variable {A₁ A₂ A₃ H₁ H₂ H₃ : Type*} [AddCommGroup A₁] [AddCommGroup A₂] [AddCommGroup A₃]
  [AddCommGroup H₁] [AddCommGroup H₂] [AddCommGroup H₃]

lemma range_eq_ker_of_exact {X Y Z : Type*} [AddCommGroup X] [AddCommGroup Y] [AddCommGroup Z]
    (f : X →+ Y) (g : Y →+ Z) (h : Function.Exact f g) : f.range = g.ker := by
  ext y
  rw [AddMonoidHom.mem_range, AddMonoidHom.mem_ker]
  exact (h y).symm

/-- **Cokernels of `p`-adic completion maps.** -/
theorem isZpComp_coker (α : A₁ →+ A₂) (β : A₂ →+ A₃) (hab : Function.Exact α β)
    (hβ : Function.Surjective β) (α' : H₁ →+ H₂) (β' : H₂ →+ H₃) (hab' : Function.Exact α' β')
    (hβ' : Function.Surjective β') (f₁ : A₁ →+ H₁) (f₂ : A₂ →+ H₂) (f₃ : A₃ →+ H₃)
    (h₁₂ : ∀ a, f₂ (α a) = α' (f₁ a)) (h₂₃ : ∀ a, f₃ (β a) = β' (f₂ a))
    (hf₁ : IsZpComp p f₁) (hf₂ : IsZpComp p f₂) (hsep : PSep (p := p) H₂) : IsZpComp p f₃ := by
  obtain ⟨v₁, hv₁⟩ := hf₁
  obtain ⟨v₂, hv₂⟩ := hf₂
  let αT := LinearMap.rTensor ℤ_[p] α.toIntLinearMap
  let βT := LinearMap.rTensor ℤ_[p] β.toIntLinearMap
  have hexT : Function.Exact αT βT := rTensor_exact ℤ_[p] hab hβ
  have hβT : Function.Surjective βT := LinearMap.rTensor_surjective _ hβ
  have hcomm : v₂.toAddMonoidHom.comp αT.toAddMonoidHom = α'.comp v₁.toAddMonoidHom :=
    tensor_hom_ext_padic hsep _ _ fun a => by
      change v₂ (αT (a ⊗ₜ 1)) = α' (v₁ (a ⊗ₜ 1))
      rw [LinearMap.rTensor_tmul, hv₁]
      exact (hv₂ _).trans (h₁₂ a)
  have hmap : αT.toAddMonoidHom.range.map v₂.toAddMonoidHom = α'.range := by
    ext y
    constructor
    · rintro ⟨_, ⟨t, rfl⟩, rfl⟩
      have := congrArg (fun φ => φ t) hcomm
      exact ⟨v₁ t, this.symm⟩
    · rintro ⟨h, rfl⟩
      obtain ⟨t, rfl⟩ := v₁.surjective h
      have := congrArg (fun φ => φ t) hcomm
      exact ⟨αT t, ⟨t, rfl⟩, this⟩
  let q₁ : (A₂ ⊗[ℤ] ℤ_[p]) ⧸ αT.toAddMonoidHom.range ≃+ A₃ ⊗[ℤ] ℤ_[p] :=
    (QuotientAddGroup.quotientAddEquivOfEq
      (range_eq_ker_of_exact αT.toAddMonoidHom βT.toAddMonoidHom hexT)).trans
      (QuotientAddGroup.quotientKerEquivOfSurjective βT.toAddMonoidHom hβT)
  let q₂ : H₂ ⧸ α'.range ≃+ H₃ :=
    (QuotientAddGroup.quotientAddEquivOfEq (range_eq_ker_of_exact α' β' hab')).trans
      (QuotientAddGroup.quotientKerEquivOfSurjective β' hβ')
  let c : (A₂ ⊗[ℤ] ℤ_[p]) ⧸ αT.toAddMonoidHom.range ≃+ H₂ ⧸ α'.range :=
    QuotientAddGroup.congr _ _ v₂ hmap
  refine ⟨q₁.symm.trans (c.trans q₂), fun a => ?_⟩
  obtain ⟨a₂, rfl⟩ := hβ a
  have h1 : q₁.symm (β a₂ ⊗ₜ 1) = (QuotientAddGroup.mk (a₂ ⊗ₜ (1 : ℤ_[p])) : _ ⧸ _) := by
    rw [AddEquiv.symm_apply_eq]
    rfl
  change q₂ (c (q₁.symm (β a₂ ⊗ₜ 1))) = _
  rw [h1]
  change β' (v₂ (a₂ ⊗ₜ 1)) = _
  rw [hv₂, h₂₃]

end Coker

end StableAdams.ArithmeticFractureSquare.ModP.Zp
