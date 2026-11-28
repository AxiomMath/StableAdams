module

public import Mathlib.Algebra.Field.ZMod
public import StableAdams.AlgebraicTopology.Spectra.Homology.EilenbergMacLane
public import Mathlib.RingTheory.Henselian
public import Mathlib.RingTheory.RegularLocalRing.Defs
public import Mathlib.RingTheory.SimpleRing.Principal
public import Mathlib.RingTheory.TotallySplit
public import StableAdams.AlgebraicTopology.Spectra.Homology.KunnethMap
public import StableAdams.Tactic.Extensions
public import StableAdams.AlgebraicTopology.Spectra.Homology.KunnethPLocal

@[expose] public section

/-!
# Tensor products of rank one over a field

For a prime `p` (including `p = 2`), `k = ZMod p`:

* **`tensor_subsingleton_iff`**, **`tensor_equiv_field`**: over a field, `M ⊗ N = 0` iff `M = 0` or `N = 0`, and
  `M ⊗ N ≅ K` forces `M ≅ K` and `N ≅ K` (ranks);
* `nontrivial_parts`: for spectra `X`, `Y`, if `H_d(X; k) ⊗ H_{0-d}(Y; k) ≠ 0` then `H_d(X; k) ≠ 0` and
  `H_{-d}(Y; k) ≠ 0`.
-/

open CategoryTheory Limits MonoidalCategory HomotopicalAlgebra TensorProduct MonObj

set_option backward.isDefEq.respectTransparency false

attribute [-instance] CategoryTheory.catToReflQuiver

noncomputable section

namespace StableAdams.ConnectiveComplexKTheory.FieldKun

open StableAdams.AlgebraicPermutativeCategories.SimplicialSymmetricSpectra StableAdams.SectionedFibrationClassification.SymStab StableAdams.ConnectiveComplexKTheory.SymStab StableAdams.ConnectiveComplexKTheory.ModStab
open StableAdams.MonoidalStableHomotopyCategory StableAdams.SectionedFibrationClassification.CWedge StableAdams.SymmetricMonoidalLocalization.DerivedSymmetric StableAdams.AlgebraicPermutativeCategories.CoefProduct
open StableAdams.AlgebraicPermutativeCategories.CoefProduct.Ho StableAdams.AlgebraicPermutativeCategories.CoefProduct.Spec
open StableAdams.SmashingLocalization HoMon

/-! ### Field ranks -/

section Field

variable {K : Type} [Field K] {M N : Type} [AddCommGroup M] [Module K M] [AddCommGroup N] [Module K N]

theorem tensor_subsingleton_iff : Subsingleton (M ⊗[K] N) ↔ Subsingleton M ∨ Subsingleton N := by
  rw [← rank_zero_iff (R := K), ← rank_zero_iff (R := K), ← rank_zero_iff (R := K), rank_tensorProduct',
    mul_eq_zero]

theorem equiv_field_iff_rank : Nonempty (M ≃ₗ[K] K) ↔ Module.rank K M = 1 := by
  rw [Module.nonempty_linearEquiv_iff_rank_eq, Module.rank_self]

theorem tensor_equiv_field (h : Nonempty (M ⊗[K] N ≃ₗ[K] K)) :
    Nonempty (M ≃ₗ[K] K) ∧ Nonempty (N ≃ₗ[K] K) := by
  rw [equiv_field_iff_rank, rank_tensorProduct'] at h
  have hM : Module.rank K M ≠ 0 := fun h0 => by rw [h0, zero_mul] at h; exact zero_ne_one h
  have hN : Module.rank K N ≠ 0 := fun h0 => by rw [h0, mul_zero] at h; exact zero_ne_one h
  rw [equiv_field_iff_rank, equiv_field_iff_rank]
  constructor
  · refine le_antisymm ?_ (Cardinal.one_le_iff_ne_zero.2 hM)
    calc Module.rank K M ≤ Module.rank K M * Module.rank K N := Cardinal.le_mul_right hN
      _ = 1 := h
  · refine le_antisymm ?_ (Cardinal.one_le_iff_ne_zero.2 hN)
    calc Module.rank K N ≤ Module.rank K M * Module.rank K N := Cardinal.le_mul_left hM
      _ = 1 := h

end Field

variable (p : ℕ) [Fact p.Prime]

local notation "k" => ZMod p

/-! ### Nonvanishing of the tensor factors -/

omit [Fact p.Prime] in
theorem castH_subsingleton {a b : ℤ} (h : a = b) (Z : SymmetricSpectrum) [Subsingleton (H k a Z)] :
    Subsingleton (H k b Z) := (castH k h Z).symm.toEquiv.subsingleton

section Line

variable {X Y : SymmetricSpectrum} (hX : IsLocFiniteRetract p X)
  (e : (ell (WJp p)).obj (cofObj X) ⊗ (ell (WJp p)).obj (cofObj Y) ≅ 𝟙_ (HoC (WJp p)))

include hX e

omit hX e in
theorem nontrivial_parts {d : ℤ} (hd : ¬ Subsingleton (H k d X ⊗[k] H k (0 - d) Y)) :
    ¬ Subsingleton (H k d X) ∧ ¬ Subsingleton (H k (-d) Y) := by
  rw [tensor_subsingleton_iff, not_or] at hd
  exact ⟨hd.1, fun h => hd.2 (castH_subsingleton p (by omega : -d = 0 - d) Y)⟩

end Line

end StableAdams.ConnectiveComplexKTheory.FieldKun
