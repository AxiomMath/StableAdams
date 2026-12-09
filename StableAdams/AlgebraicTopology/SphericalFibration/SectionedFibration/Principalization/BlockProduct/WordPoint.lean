module

public import StableAdams.AlgebraicTopology.SphericalFibration.SectionedFibration.Principalization.BlockProduct.ListTensor
public import StableAdams.AlgebraicTopology.GammaSpace.May.InversePair.Coordinates
public import StableAdams.AlgebraicTopology.SphericalFibration.SelfEquivalence.GradedPermutativeCategory
import Mathlib.Tactic.TypeStar
import StableAdams.Tactic.Extensions

@[expose] public section

open StableAdams.SectionedFibrationClassification StableAdams.ConnectiveComplexKTheory.ContData
set_option backward.isDefEq.respectTransparency false
noncomputable section
universe u

namespace StableAdams.PrincipalizationUnitCorrection
variable (X : SmashPow.PtSSet.{u})

theorem listTensor_singleton {α : Type*} (I : α → ℕ)
    (v : ∀ a, RV X (I a)) (a : α) :
    listTensor X I v [a] = ⟨I a, v a⟩ :=
  tensorV_unit_right X _

theorem listTensor_append {α : Type*} (I : α → ℕ)
    (v : ∀ a, RV X (I a)) : ∀ l r,
    listTensor X I v (l ++ r) =
      tensorV X (listTensor X I v l) (listTensor X I v r)
  | [], r => (tensorV_unit_left X _).symm
  | a :: l, r => by
    change tensorV X ⟨I a, v a⟩ (listTensor X I v (l ++ r)) = _
    rw [listTensor_append I v l r]
    exact (tensorV_assoc X _ _ _).symm

theorem listTensor_map {α β : Type*} (I : β → ℕ)
    (v : ∀ b, RV X (I b)) (f : α → β) : ∀ l,
    listTensor X I v (l.map f) =
      listTensor X (I ∘ f) (fun a ↦ v (f a)) l
  | [] => rfl
  | a :: l => by
    change tensorV X ⟨I (f a), v (f a)⟩ (listTensor X I v (l.map f)) = _
    rw [listTensor_map I v f l]
    rfl

theorem mayWpt_listTensor {A : Type} [DecidableEq A] [LinearOrder A]
    {a₀ : A} (I : NatGrade A a₀)
    (v : ∀ a : {a : A // a ≠ a₀}, RV X (I a)) :
    ∀ l : List {a : A // a ≠ a₀}, (⟨(l.map (fun a : {a : A // a ≠ a₀} ↦ I (a : A))).sum,
      InversePair.Wpt (P := selfEqFixedSmash X) (I := I) v l⟩ : GV X) =
      listTensor X (fun a : {a : A // a ≠ a₀} ↦ I (a : A)) v l
  | [] => rfl
  | a :: l => by
    change tensorV X ⟨I a, v a⟩
      (⟨(l.map (fun a : {a : A // a ≠ a₀} ↦ I (a : A))).sum,
        InversePair.Wpt (P := selfEqFixedSmash X) (I := I) v l⟩ : GV X) = _
    rw [mayWpt_listTensor I v l]
    rfl

end StableAdams.PrincipalizationUnitCorrection
