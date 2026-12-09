module

public import StableAdams.AlgebraicTopology.GammaSpace.May.Category.RigidSubset
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar

@[expose] public section

/-!
# Unions, disjointness and pullback of pointed subsets

Operations on `RigidSubset A a₀` used by May's construction: union `S ⊔ T`, the bottom
`{a₀}`, disjointness `S ∩ T = {a₀}`, and the pullback `d^* S = {a₀} ∪ d⁻¹(S \ {b₀})` along a
map `d : A → B`.
-/

open Finset

namespace StableAdams.SectionedFibrationClassification

namespace RigidSubset

variable {A B C : Type*} [DecidableEq A] [DecidableEq B] [DecidableEq C] {a₀ : A}

instance : Max (RigidSubset A a₀) := ⟨fun S T => ⟨S.carrier ∪ T.carrier, mem_union_left _ S.base_mem⟩⟩

instance : Bot (RigidSubset A a₀) := ⟨⟨{a₀}, mem_singleton_self _⟩⟩

@[simp] lemma sup_carrier (S T : RigidSubset A a₀) : (S ⊔ T).carrier = S.carrier ∪ T.carrier := rfl

@[simp] lemma bot_carrier : (⊥ : RigidSubset A a₀).carrier = {a₀} := rfl

lemma sup_assoc (R S T : RigidSubset A a₀) : R ⊔ S ⊔ T = R ⊔ (S ⊔ T) :=
  RigidSubset.ext (union_assoc _ _ _)

lemma sup_comm (S T : RigidSubset A a₀) : S ⊔ T = T ⊔ S := RigidSubset.ext (union_comm _ _)

lemma bot_sup (S : RigidSubset A a₀) : ⊥ ⊔ S = S :=
  RigidSubset.ext (union_eq_right.2 (singleton_subset_iff.2 S.base_mem))

lemma sup_bot (S : RigidSubset A a₀) : S ⊔ ⊥ = S :=
  RigidSubset.ext (union_eq_left.2 (singleton_subset_iff.2 S.base_mem))

/-- Disjointness of pointed subsets: they meet only in the basepoint. -/
def Disj (S T : RigidSubset A a₀) : Prop := S.carrier ∩ T.carrier = {a₀}

lemma disj_comm {S T : RigidSubset A a₀} (h : Disj S T) : Disj T S := by
  unfold Disj at *; rwa [inter_comm]

lemma disj_bot_left (T : RigidSubset A a₀) : Disj ⊥ T := by
  unfold Disj; simp [T.base_mem]

lemma disj_bot_right (S : RigidSubset A a₀) : Disj S ⊥ := by
  unfold Disj; simp [S.base_mem]

lemma disj_iff {S T : RigidSubset A a₀} : Disj S T ↔ ∀ x, x ∈ S.carrier → x ∈ T.carrier → x = a₀ := by
  unfold Disj
  constructor
  · intro h x hS hT
    have : x ∈ S.carrier ∩ T.carrier := mem_inter.2 ⟨hS, hT⟩
    rw [h] at this; exact mem_singleton.1 this
  · intro h
    ext x
    simp only [mem_inter, mem_singleton]
    constructor
    · rintro ⟨hS, hT⟩; exact h x hS hT
    · rintro rfl; exact ⟨S.base_mem, T.base_mem⟩

lemma disj_sup_left {R S T : RigidSubset A a₀} (hRT : Disj R T) (hST : Disj S T) :
    Disj (R ⊔ S) T := by
  rw [disj_iff] at *
  intro x hx hT
  rcases mem_union.1 hx with h | h
  · exact hRT x h hT
  · exact hST x h hT

lemma disj_sup_right {R S T : RigidSubset A a₀} (hRS : Disj R S) (hRT : Disj R T) :
    Disj R (S ⊔ T) := disj_comm (disj_sup_left (disj_comm hRS) (disj_comm hRT))

/-- The pullback `d^* S = {a₀} ∪ d⁻¹(S \ {b₀})`. -/
def pullback [Fintype A] (d : A → B) (b₀ : B) (S : RigidSubset B b₀) : RigidSubset A a₀ :=
  ⟨insert a₀ (univ.filter fun a => d a ∈ S.carrier ∧ d a ≠ b₀), mem_insert_self _ _⟩

variable [Fintype A] {d : A → B} {b₀ : B}

lemma mem_pullback {S : RigidSubset B b₀} {a : A} :
    a ∈ (pullback (a₀ := a₀) d b₀ S).carrier ↔ a = a₀ ∨ (d a ∈ S.carrier ∧ d a ≠ b₀) := by
  simp [pullback]

lemma pullback_sup (S T : RigidSubset B b₀) :
    pullback (a₀ := a₀) d b₀ (S ⊔ T) = pullback d b₀ S ⊔ pullback d b₀ T := by
  ext a
  simp only [mem_pullback, sup_carrier, mem_union]
  tauto

lemma pullback_bot : pullback (a₀ := a₀) d b₀ ⊥ = ⊥ := by
  ext a
  simp only [mem_pullback, bot_carrier, mem_singleton]
  tauto

lemma pullback_disj {S T : RigidSubset B b₀} (h : Disj S T) :
    Disj (pullback (a₀ := a₀) d b₀ S) (pullback d b₀ T) := by
  rw [disj_iff] at *
  intro a hS hT
  rw [mem_pullback] at hS hT
  rcases hS with rfl | ⟨hS, hne⟩
  · rfl
  rcases hT with rfl | ⟨hT, -⟩
  · rfl
  exact absurd (h _ hS hT) hne

lemma pullback_id (S : RigidSubset A a₀) : pullback (a₀ := a₀) id a₀ S = S := by
  ext a
  simp only [mem_pullback, id]
  constructor
  · rintro (rfl | ⟨h, -⟩)
    · exact S.base_mem
    · exact h
  · intro h
    by_cases ha : a = a₀
    · exact Or.inl ha
    · exact Or.inr ⟨h, ha⟩

lemma pullback_comp [Fintype B] {c₀ : C} (c : B → C) (hc : c b₀ = c₀) (U : RigidSubset C c₀) :
    pullback (a₀ := a₀) (c ∘ d) c₀ U = pullback d b₀ (pullback c c₀ U) := by
  ext a
  simp only [mem_pullback, Function.comp]
  constructor
  · rintro (h | ⟨hU, hne⟩)
    · exact Or.inl h
    · refine Or.inr ⟨Or.inr ⟨hU, hne⟩, fun h => hne (by rw [h, hc])⟩
  · rintro (h | ⟨(h | ⟨hU, hne⟩), hne'⟩)
    · exact Or.inl h
    · exact absurd h hne'
    · exact Or.inr ⟨hU, hne⟩

end RigidSubset

end StableAdams.SectionedFibrationClassification
