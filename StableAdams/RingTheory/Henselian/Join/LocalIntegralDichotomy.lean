module

public import Mathlib.Topology.Sheaves.Presheaf
public import StableAdams.RingTheory.Henselian.Join.HenselianLocalRing
import Mathlib.Tactic.TypeStar
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Locality and integrality of joins (Hübner–Schmidt 6.3, case (2), at the join level)

Let `A ⊆ Ω` (`Ω` algebraically closed) and let `H₁, H₂ ⊇ A` be henselian local subrings of `Ω`
with `Hᵢ ⊆ Ā_{p̄ᵢ}` (`p̄ᵢ = contrPrime Hᵢ`). For the join `D = [H₁, H₂]`:

* `join_isIntegral_of_le`: if `p̄₁ ⊆ p̄₂`, then `D` is integral over `H₁` (`D ⊆ Ā_{p̄₁}`,
  `join_le_locAt_of_le`);
* `join_isLocalHom_of_le`: if `p̄₁ ⊆ p̄₂`, then `H₁ → D` is local;
* `residueField_map_isIntegral`: the residue field extension of an integral local homomorphism of
  local rings is integral.
-/

namespace StableAdams.HenselianJoin

open Polynomial IsLocalRing

universe u

variable {Ω : Type u} [Field Ω]

/-- Integrality of `T` over `S` in `Ω`, as a property of the inclusion ring homomorphism. -/
theorem inclusion_isIntegral {S T : Subring Ω} (h : S ≤ T) (hT : ∀ x ∈ T, IsIntegral S x) :
    (Subring.inclusion h).IsIntegral := by
  intro y
  obtain ⟨p, hpm, hp⟩ := hT y y.2
  refine ⟨p, hpm, Subtype.val_injective ?_⟩
  have := Polynomial.hom_eval₂ p (Subring.inclusion h) T.subtype y
  rw [ZeroMemClass.coe_zero]
  change T.subtype _ = 0
  rw [this]
  exact hp

theorem locAt_anti (R : Subring Ω) {P Q : Ideal R} [P.IsPrime] [Q.IsPrime] (h : P ≤ Q) :
    locAt R Q ≤ locAt R P := by
  rintro x ⟨a, s, hs, ha⟩
  exact ⟨a, s, fun hsP => hs (h hsP), ha⟩

variable [IsAlgClosed Ω] (A : Subring Ω) (H₁ H₂ : Subring Ω) [HenselianLocalRing H₁]
  [HenselianLocalRing H₂] (h₁ : A ≤ H₁) (h₂ : A ≤ H₂)
  (hl₁ : H₁ ≤ locAt (intClosure A) (contrPrime H₁ h₁))
  (hl₂ : H₂ ≤ locAt (intClosure A) (contrPrime H₂ h₂))

include hl₁ hl₂ in
/-- If `p̄₁ ⊆ p̄₂`, the join lies in `Ā_{p̄₁}`. -/
theorem join_le_locAt_of_le (hle : contrPrime H₁ h₁ ≤ contrPrime H₂ h₂) :
    H₁ ⊔ H₂ ≤ locAt (intClosure A) (contrPrime H₁ h₁) :=
  sup_le hl₁ (hl₂.trans (locAt_anti _ hle))

include hl₁ hl₂ in
/-- **HS 6.3 (2), integrality**: if `p̄₁ ⊆ p̄₂`, the join is integral over `H₁`. -/
theorem join_isIntegral_of_le (hle : contrPrime H₁ h₁ ≤ contrPrime H₂ h₂) :
    ∀ x ∈ H₁ ⊔ H₂, IsIntegral H₁ x := fun x hx =>
  isIntegral_of_mem_locAt H₁ h₁ (join_le_locAt_of_le A H₁ H₂ h₁ h₂ hl₁ hl₂ hle hx)

include hl₁ hl₂ in
/-- **HS 6.3 (2), locality**: if `p̄₁ ⊆ p̄₂`, then `H₁ → [H₁, H₂]` is a local homomorphism. -/
theorem join_isLocalHom_of_le (hle : contrPrime H₁ h₁ ≤ contrPrime H₂ h₂) :
    IsLocalHom (Subring.inclusion (le_sup_left : H₁ ≤ H₁ ⊔ H₂)) :=
  (inclusion_isIntegral _ (join_isIntegral_of_le A H₁ H₂ h₁ h₂ hl₁ hl₂ hle)).isLocalHom
    (Subring.inclusion_injective _)

/-- The residue field extension of an integral local homomorphism of local rings is integral. -/
theorem residueField_map_isIntegral {R S : Type*} [CommRing R] [CommRing S] [IsLocalRing R]
    [IsLocalRing S] (f : R →+* S) [IsLocalHom f] (hf : f.IsIntegral) :
    (ResidueField.map f).IsIntegral := by
  intro y
  obtain ⟨s, rfl⟩ := IsLocalRing.residue_surjective y
  obtain ⟨p, hpm, hp⟩ := hf s
  refine ⟨p.map (IsLocalRing.residue R), hpm.map _, ?_⟩
  rw [Polynomial.eval₂_map]
  have : (ResidueField.map f).comp (IsLocalRing.residue R) = (IsLocalRing.residue S).comp f := by
    ext; simp
  rw [this, ← Polynomial.hom_eval₂, hp, map_zero]

end StableAdams.HenselianJoin
