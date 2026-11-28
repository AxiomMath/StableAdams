module

public import Mathlib.Topology.Constructions
import Mathlib.Tactic.TypeStar
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Homeomorphisms of quotients

`quotHomeo`: a homeomorphism `φ : P ≃ₜ P'` that matches two relations `r` on `P` and `r'` on `P'`
induces a homeomorphism `Quot r ≃ₜ Quot r'`.
-/

noncomputable section

open CategoryTheory Opposite Topology unitInterval

universe u

namespace StableAdams.SimplicialSpaceRealization

/-- A homeomorphism matching two relations induces a homeomorphism of the ordinary quotients. -/
def quotHomeo {P P' : Type*} [TopologicalSpace P] [TopologicalSpace P'] (φ : P ≃ₜ P')
    {r : P → P → Prop} {r' : P' → P' → Prop} (h : ∀ p q, r p q ↔ r' (φ p) (φ q)) :
    Quot r ≃ₜ Quot r' where
  toFun := Quot.lift (fun p => Quot.mk r' (φ p)) fun p q hpq => Quot.sound ((h p q).1 hpq)
  invFun := Quot.lift (fun p' => Quot.mk r (φ.symm p')) fun p' q' hpq => Quot.sound ((h _ _).2
    (by simpa using hpq))
  left_inv x := by
    obtain ⟨p, rfl⟩ := Quot.exists_rep x
    change Quot.mk r (φ.symm (φ p)) = Quot.mk r p
    rw [φ.symm_apply_apply]
  right_inv x := by
    obtain ⟨p, rfl⟩ := Quot.exists_rep x
    change Quot.mk r' (φ (φ.symm p)) = Quot.mk r' p
    rw [φ.apply_symm_apply]
  continuous_toFun := continuous_quot_lift _ (continuous_quot_mk.comp φ.continuous)
  continuous_invFun := continuous_quot_lift _ (continuous_quot_mk.comp φ.symm.continuous)

end StableAdams.SimplicialSpaceRealization
