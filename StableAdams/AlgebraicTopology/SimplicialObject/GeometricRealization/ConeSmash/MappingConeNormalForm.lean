module

public import StableAdams.AlgebraicTopology.SimplicialObject.GeometricRealization.ConeSmash.IntervalCone

@[expose] public section

/-!
# Equality in the mapping cone

`normMC` normalizes representatives (`(u,0) ↦ *`, `(u,1) ↦ f u`); two representatives define the same
point of `M(f)` iff their normal forms agree.
-/

noncomputable section

open unitInterval

universe u

namespace StableAdams.SimplicialSpaceRealization

variable {U A : Type u} [TopologicalSpace U] [TopologicalSpace A] {f : C(U, A)}

variable (f) in
/-- The normal form of a representative. -/
def normMC : Unit ⊕ A ⊕ (U × I) → Unit ⊕ A ⊕ (U × I)
  | .inl _ => .inl ()
  | .inr (.inl a) => .inr (.inl a)
  | .inr (.inr (x, τ)) =>
      if τ = 0 then .inl () else if τ = 1 then .inr (.inl (f x)) else .inr (.inr (x, τ))

theorem normMC_rel {p q : Unit ⊕ A ⊕ (U × I)} (h : MRel f p q) : normMC f p = normMC f q := by
  cases h with
  | zero x => simp [normMC]
  | one x => simp [normMC]

theorem mcMk_normMC (p : Unit ⊕ A ⊕ (U × I)) : (mcMk (normMC f p) : MCone f) = mcMk p := by
  rcases p with _ | a | ⟨x, τ⟩
  · rfl
  · rfl
  · simp only [normMC]
    split_ifs with h0 h1
    · subst h0; exact (mcU_zero x).symm
    · subst h1; exact (mcU_one x).symm
    · rfl

theorem mcMk_eq_iff {p q : Unit ⊕ A ⊕ (U × I)} :
    (mcMk p : MCone f) = mcMk q ↔ normMC f p = normMC f q := by
  constructor
  · intro h
    change Quot.mk _ p = Quot.mk _ q at h
    have := Quot.eqvGen_exact h
    clear h
    induction this with
    | rel _ _ h => exact normMC_rel h
    | refl => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  · intro h
    rw [← mcMk_normMC p, ← mcMk_normMC q, h]

theorem normMC_interior {x : U} {τ : I} (h0 : τ ≠ 0) (h1 : τ ≠ 1) :
    normMC f (.inr (.inr (x, τ))) = .inr (.inr (x, τ)) := by
  simp [normMC, h0, h1]

theorem mcU_eq_mcU {x x' : U} {τ τ' : I} (h0 : τ ≠ 0) (h1 : τ ≠ 1) (h0' : τ' ≠ 0) (h1' : τ' ≠ 1)
    (h : (mcU x τ : MCone f) = mcU x' τ') : x = x' ∧ τ = τ' := by
  have := mcMk_eq_iff.1 h
  rw [normMC_interior h0 h1, normMC_interior h0' h1'] at this
  simpa using this

theorem mcA_ne_mcU {a : A} {x : U} {τ : I} (h0 : τ ≠ 0) (h1 : τ ≠ 1) :
    (mcA a : MCone f) ≠ mcU x τ := by
  intro h
  have := mcMk_eq_iff.1 h
  rw [normMC_interior h0 h1] at this
  simp [normMC] at this

theorem mcA_injective : Function.Injective (mcA (f := f)) := fun a a' h => by
  have := mcMk_eq_iff.1 h
  simpa [normMC] using this

theorem mcBase_ne_mcA (a : A) : (mcBase : MCone f) ≠ mcA a := by
  intro h
  have := mcMk_eq_iff.1 h
  simp [normMC] at this

theorem mcBase_ne_mcU {x : U} {τ : I} (h0 : τ ≠ 0) (h1 : τ ≠ 1) : (mcBase : MCone f) ≠ mcU x τ := by
  intro h
  have := mcMk_eq_iff.1 h
  rw [normMC_interior h0 h1] at this
  simp [normMC] at this

end StableAdams.SimplicialSpaceRealization
