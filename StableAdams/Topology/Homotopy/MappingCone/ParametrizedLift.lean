module

public import StableAdams.Topology.Homotopy.MappingCone.Basic
public import Mathlib.Topology.CompactOpen

@[expose] public section

/-!
# Jointly continuous lifts through the concrete mapping-cone quotient

The quotient universal property can be applied uniformly in a locally
compact parameter. This is used for explicit homotopies of iterated cones.
-/

noncomputable section

namespace StableAdams.SphereKTheory.TopologicalMappingCone

variable {X Y P Z : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable [TopologicalSpace P] [LocallyCompactSpace P]
variable [TopologicalSpace Z]

/-- A continuous family of cone lifts, with parameter preceding the cone
point. -/
def liftParam (f : C(X, Y))
    (g : C(P × Y, Z))
    (h : C(P × (X × unitInterval), Z))
    (z : C(P, Z))
    (hattach : ∀ p : P, ∀ x : X, g (p, f x) = h (p, (x, 0)))
    (hapex : ∀ p : P, ∀ x : X, h (p, (x, 1)) = z p) :
    C(P × Space f, Z) := by
  let raw : P × Carrier X Y → Z := fun q =>
    match q.2 with
    | Sum.inl y => g (q.1, y)
    | Sum.inr (Sum.inl xu) => h (q.1, xu)
    | Sum.inr (Sum.inr _) => z q.1
  have hraw : Continuous raw := by
    have hz : Continuous (fun q : P × PUnit => z q.1) :=
      z.continuous.comp continuous_fst
    have hinner : Continuous (fun q : P × ((X × unitInterval) ⊕ PUnit) =>
        match q.2 with
        | Sum.inl xu => h (q.1, xu)
        | Sum.inr u => z q.1) := by
      have hh := (h.continuous.sumElim hz).comp
        (Homeomorph.prodSumDistrib : P × ((X × unitInterval) ⊕ PUnit) ≃ₜ
          (P × (X × unitInterval)) ⊕ (P × PUnit)).continuous
      have heq : (fun q : P × ((X × unitInterval) ⊕ PUnit) =>
          match q.2 with
          | Sum.inl xu => h (q.1, xu)
          | Sum.inr u => z q.1) =
          (Sum.elim (fun q : P × (X × unitInterval) => h q)
            (fun q : P × PUnit => z q.1)) ∘
            (Homeomorph.prodSumDistrib : P × ((X × unitInterval) ⊕ PUnit) ≃ₜ
              (P × (X × unitInterval)) ⊕ (P × PUnit)) := by
        funext q
        rcases q with ⟨p, xu | u⟩ <;> rfl
      exact heq.symm ▸ hh
    have hh := (g.continuous.sumElim hinner).comp
      (Homeomorph.prodSumDistrib : P × Carrier X Y ≃ₜ
        (P × Y) ⊕ (P × ((X × unitInterval) ⊕ PUnit))).continuous
    have heq : raw =
        (Sum.elim (fun q : P × Y => g q)
          (fun q : P × ((X × unitInterval) ⊕ PUnit) =>
            match q.2 with
            | Sum.inl xu => h (q.1, xu)
            | Sum.inr u => z q.1)) ∘
          (Homeomorph.prodSumDistrib : P × Carrier X Y ≃ₜ
            (P × Y) ⊕ (P × ((X × unitInterval) ⊕ PUnit))) := by
      funext q
      rcases q with ⟨p, y | r⟩
      · rfl
      · rcases r with xu | u <;> rfl
    exact heq.symm ▸ hh
  let out : P × Space f → Z := fun q =>
    Quot.lift (fun a => raw (q.1, a)) (by
      intro a b hab
      rcases hab with ⟨x, rfl, rfl⟩ | ⟨x, rfl, rfl⟩
      · exact hattach q.1 x
      · exact hapex q.1 x) q.2
  have hout : Continuous out := by
    have hq : Topology.IsQuotientMap
        (fun a : Carrier X Y => (Quot.mk (Rel f) a : Space f)) :=
      isQuotientMap_quot_mk
    apply hq.continuous_lift_prod_right
    exact hraw
  exact ⟨out, hout⟩

@[simp] theorem liftParam_base (f : C(X, Y))
    (g : C(P × Y, Z)) (h : C(P × (X × unitInterval), Z))
    (z : C(P, Z))
    (hattach : ∀ p : P, ∀ x : X, g (p, f x) = h (p, (x, 0)))
    (hapex : ∀ p : P, ∀ x : X, h (p, (x, 1)) = z p)
    (p : P) (y : Y) :
    liftParam f g h z hattach hapex (p, base f y) = g (p, y) := rfl

@[simp] theorem liftParam_cylinder (f : C(X, Y))
    (g : C(P × Y, Z)) (h : C(P × (X × unitInterval), Z))
    (z : C(P, Z))
    (hattach : ∀ p : P, ∀ x : X, g (p, f x) = h (p, (x, 0)))
    (hapex : ∀ p : P, ∀ x : X, h (p, (x, 1)) = z p)
    (p : P) (x : X) (t : unitInterval) :
    liftParam f g h z hattach hapex (p, cylinder f (x, t)) =
      h (p, (x, t)) := rfl

@[simp] theorem liftParam_apex (f : C(X, Y))
    (g : C(P × Y, Z)) (h : C(P × (X × unitInterval), Z))
    (z : C(P, Z))
    (hattach : ∀ p : P, ∀ x : X, g (p, f x) = h (p, (x, 0)))
    (hapex : ∀ p : P, ∀ x : X, h (p, (x, 1)) = z p)
    (p : P) :
    liftParam f g h z hattach hapex (p, apex f) = z p := rfl

end StableAdams.SphereKTheory.TopologicalMappingCone
