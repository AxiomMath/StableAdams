module

public import Mathlib.Algebra.Module.LocalizedModule.Basic
public import Mathlib.Algebra.Exact.Basic
public import Mathlib.LinearAlgebra.TensorProduct.Map
import Mathlib.RingTheory.Flat.Localization
import Mathlib.Tactic.TypeStar

@[expose] public section

/-!
# Localization of abelian groups

For a submonoid `S ⊆ ℤ` (e.g. the positive integers prime to `p`, or all positive integers) and
`R = S⁻¹ℤ`, tensoring with `R` is the universal `S`-local abelian group, it vanishes exactly on
`S`-torsion groups, and it is exact. `S`-local groups are closed under kernels, cokernels and
extensions, and additive maps between `R`-modules are `R`-linear.

The tensor product is written `R ⊗[ℤ] A` with unit `a ↦ 1 ⊗ a`.
-/

open TensorProduct

namespace StableAdams.ArithmeticFractureSquare.LocalizationCalculus

variable {𝕜 : Type*} [CommRing 𝕜] (S : Submonoid 𝕜)

/-- `R = S⁻¹𝕜`. -/
abbrev R : Type _ := Localization S

/-- `B` is `S`-local: multiplication by every `s ∈ S` is bijective. -/
def IsLocal (B : Type*) [AddCommGroup B] [Module 𝕜 B] : Prop := ∀ s ∈ S, Function.Bijective (fun b : B => s • b)

variable (A : Type*) [AddCommGroup A] [Module 𝕜 A]

/-- The unit `A → R ⊗ A`, `a ↦ 1 ⊗ a`. -/
noncomputable def unit : A →ₗ[𝕜] R S ⊗[𝕜] A := TensorProduct.mk 𝕜 (R S) A 1

instance isLocalizedModule_unit : IsLocalizedModule S (unit S A) :=
  (isLocalizedModule_iff_isBaseChange S (R S) _).mpr (TensorProduct.isBaseChange 𝕜 A (R S))

/-- `R ⊗ A = 0` iff every element of `A` is annihilated by some element of `S`. -/
theorem tensor_subsingleton_iff :
    Subsingleton (R S ⊗[𝕜] A) ↔ ∀ a : A, ∃ s ∈ S, s • a = 0 := by
  constructor
  · intro h a
    obtain ⟨⟨s, hs⟩, h'⟩ := (IsLocalizedModule.eq_zero_iff S (unit S A)).mp (Subsingleton.elim _ 0)
    exact ⟨s, hs, h'⟩
  · intro h
    refine ⟨fun x y => ?_⟩
    have key : ∀ z : R S ⊗[𝕜] A, z = 0 := by
      intro z
      obtain ⟨⟨a, s⟩, rfl⟩ := IsLocalizedModule.mk'_surjective S (unit S A) z
      obtain ⟨t, ht, hta⟩ := h a
      exact (IsLocalizedModule.mk'_eq_zero' (unit S A) s).mpr ⟨⟨t, ht⟩, hta⟩
    rw [key x, key y]

/-- Tensoring with `R` preserves exact sequences. -/
theorem tensor_exact {A B C : Type*} [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]
    [Module 𝕜 A] [Module 𝕜 B] [Module 𝕜 C]
    {f : A →ₗ[𝕜] B} {g : B →ₗ[𝕜] C} (h : Function.Exact f g) :
    Function.Exact (f.lTensor (R S)) (g.lTensor (R S)) :=
  haveI : Module.Flat 𝕜 (R S) := IsLocalization.flat _ S
  Module.Flat.lTensor_exact (R S) h

variable {S}

theorem isLocal_extension {A B C : Type*} [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]
    [Module 𝕜 A] [Module 𝕜 B] [Module 𝕜 C] (f : A →ₗ[𝕜] B) (g : B →ₗ[𝕜] C) (hf : Function.Injective f) (hg : Function.Surjective g)
    (hfg : ∀ b, g b = 0 ↔ ∃ a, f a = b) (hA : IsLocal S A) (hC : IsLocal S C) :
    IsLocal S B := by
  intro s hs
  constructor
  · intro x y hxy
    have h0 : s • (x - y) = 0 := by simp only [smul_sub] at hxy ⊢; exact sub_eq_zero.mpr hxy
    have hgxy : g (x - y) = 0 := by
      apply (hC s hs).1
      simp only [← map_smul, h0, map_zero, smul_zero]
    obtain ⟨a, ha⟩ := (hfg _).mp hgxy
    have : s • a = 0 := hf (by simp [map_smul, ha, h0])
    have ha0 : a = 0 := (hA s hs).1 (by simpa using this)
    rw [← sub_eq_zero, ← ha, ha0, map_zero]
  · intro b
    obtain ⟨c, hc⟩ := (hC s hs).2 (g b)
    obtain ⟨b₁, rfl⟩ := hg c
    have : g (b - s • b₁) = 0 := by simp [map_smul] at hc ⊢; rw [hc, sub_self]
    obtain ⟨a, ha⟩ := (hfg _).mp this
    obtain ⟨a₁, rfl⟩ := (hA s hs).2 a
    refine ⟨b₁ + f a₁, ?_⟩
    simp only [smul_add, ← map_smul, ha]
    abel

/-- Additive maps between `S⁻¹ℤ`-modules are `S⁻¹ℤ`-linear. -/
theorem map_smul_of_addMonoidHom (S : Submonoid ℤ) {M N : Type*} [AddCommGroup M]
    [AddCommGroup N] [Module (Localization S) M] [Module (Localization S) N] (f : M →+ N)
    (r : Localization S) (m : M) : f (r • m) = r • f m := by
  obtain ⟨⟨a, s⟩, rfl⟩ := IsLocalization.mk'_surjective S r
  have hs : IsUnit ((s : ℤ) : Localization S) := by
    simpa using IsLocalization.map_units (Localization S) s
  have hsr : ((s : ℤ) : Localization S) * IsLocalization.mk' (Localization S) a s =
      (a : Localization S) := by
    rw [mul_comm]
    simpa using IsLocalization.mk'_spec (Localization S) a s
  have hf : ∀ (n : ℤ) (x : M), f ((n : Localization S) • x) = (n : Localization S) • f x := by
    intro n x
    rw [Int.cast_smul_eq_zsmul, Int.cast_smul_eq_zsmul, map_zsmul]
  have hinj : Function.Injective fun y : N => ((s : ℤ) : Localization S) • y :=
    fun x y h => hs.smul_left_cancel.mp h
  apply hinj
  simp only
  rw [← hf, smul_smul, smul_smul, hsr, hf]

end StableAdams.ArithmeticFractureSquare.LocalizationCalculus
