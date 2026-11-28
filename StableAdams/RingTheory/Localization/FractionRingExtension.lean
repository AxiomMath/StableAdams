module

public import Mathlib.RingTheory.Localization.FractionRing

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

universe u v w

theorem fraction_map_extension_whole_r1 :
    (∀ (A : Type u) (L : Type w) [CommRing A] [IsDomain A] [Field L]
      (f : A →+* L), Function.Injective f →
        ∃ g : FractionRing A →+* L, Function.Injective g ∧
          g.comp (algebraMap A (FractionRing A)) = f ∧
          ∀ a b : A, g (algebraMap A (FractionRing A) a /
            algebraMap A (FractionRing A) b) = f a / f b) ∧
    (∀ (A : Type u) (B : Type v) [CommRing A] [IsDomain A] [CommRing B] [IsDomain B]
      (σ : A ≃+* B), ∃ τ : FractionRing A ≃+* FractionRing B,
        τ.toRingHom.comp (algebraMap A (FractionRing A)) =
          (algebraMap B (FractionRing B)).comp σ.toRingHom ∧
        ∀ a b : A, τ (algebraMap A (FractionRing A) a / algebraMap A (FractionRing A) b) =
          algebraMap B (FractionRing B) (σ a) / algebraMap B (FractionRing B) (σ b)) := by
  constructor
  · intro A L _ _ _ f hf
    let g : FractionRing A →+* L := IsFractionRing.lift hf
    refine ⟨g, g.injective, ?_, ?_⟩
    · ext a
      exact IsFractionRing.lift_algebraMap hf a
    · intro a b
      rw [map_div₀]
      change IsFractionRing.lift hf (algebraMap A (FractionRing A) a) /
        IsFractionRing.lift hf (algebraMap A (FractionRing A) b) = f a / f b
      rw [IsFractionRing.lift_algebraMap, IsFractionRing.lift_algebraMap]
  · intro A B _ _ _ _ σ
    let τ : FractionRing A ≃+* FractionRing B := IsFractionRing.ringEquivOfRingEquiv σ
    refine ⟨τ, ?_, ?_⟩
    · ext a
      exact IsFractionRing.ringEquivOfRingEquiv_algebraMap σ a
    · intro a b
      rw [map_div₀]
      change IsFractionRing.ringEquivOfRingEquiv σ (algebraMap A (FractionRing A) a) /
        IsFractionRing.ringEquivOfRingEquiv σ (algebraMap A (FractionRing A) b) = _
      rw [IsFractionRing.ringEquivOfRingEquiv_algebraMap,
        IsFractionRing.ringEquivOfRingEquiv_algebraMap]
