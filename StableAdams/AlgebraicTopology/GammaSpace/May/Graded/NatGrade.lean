module

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar

@[expose] public section

/-!
# Natural grades on finite pointed sets

For a finite type `A` with basepoint `a₀`, a natural grade is a function `I : A → ℕ`
vanishing at `a₀`. A function `d : A → B` pushes grades forward by summing over fibres,
with the value at the basepoint of `B` forced to be zero.
-/

open Finset

namespace StableAdams.SectionedFibrationClassification

variable {A B C : Type*}

/-- Natural grades on the pointed type `(A, a₀)`: functions to `ℕ` vanishing at `a₀`. -/
def NatGrade (A : Type*) (a₀ : A) : Type _ := {I : A → ℕ // I a₀ = 0}

namespace NatGrade

variable {a₀ : A} {b₀ : B} {c₀ : C}

instance : CoeFun (NatGrade A a₀) (fun _ => A → ℕ) := ⟨Subtype.val⟩

@[ext] lemma ext {I J : NatGrade A a₀} (h : ∀ a, I a = J a) : I = J :=
  Subtype.ext (funext h)

@[simp] lemma base (I : NatGrade A a₀) : I a₀ = 0 := I.2

/-- The zero grade, the basepoint of `NatGrade A a₀`. -/
def zero (A : Type*) (a₀ : A) : NatGrade A a₀ := ⟨fun _ => 0, rfl⟩

@[simp] lemma zero_apply (a : A) : zero A a₀ a = 0 := rfl

variable [Fintype A] [DecidableEq B] [DecidableEq C]

/-- The fibre-sum pushforward `d_* I`. -/
def push (d : A → B) (b₀ : B) (I : NatGrade A a₀) : NatGrade B b₀ :=
  ⟨fun b => if b = b₀ then 0 else ∑ a ∈ univ.filter (fun a => d a = b), I a, by simp⟩

lemma push_apply_of_ne (d : A → B) (I : NatGrade A a₀) {b : B} (hb : b ≠ b₀) :
    push d b₀ I b = ∑ a ∈ univ.filter (fun a => d a = b), I a := by simp [push, hb]

@[simp] lemma push_apply_base (d : A → B) (I : NatGrade A a₀) : push d b₀ I b₀ = 0 := (push d b₀ I).2

@[simp] lemma push_id [DecidableEq A] (I : NatGrade A a₀) : push id a₀ I = I := by
  ext a
  by_cases ha : a = a₀
  · subst ha; simp
  · rw [push_apply_of_ne _ _ ha]
    simp [Finset.filter_eq']

/-- Pushforward is functorial; only the second map needs to preserve basepoints. -/
lemma push_comp [Fintype B] (d : A → B) (c : B → C) (hc : c b₀ = c₀) (I : NatGrade A a₀) :
    push (c ∘ d) c₀ I = push c c₀ (push d b₀ I) := by
  ext z
  by_cases hz : z = c₀
  · subst hz; simp
  rw [push_apply_of_ne _ _ hz, push_apply_of_ne _ _ hz]
  have hfib : ∀ b ∈ univ.filter (fun b => c b = z),
      push d b₀ I b = ∑ a ∈ univ.filter (fun a => d a = b), I a := by
    intro b hb
    refine push_apply_of_ne _ _ ?_
    rintro rfl
    exact hz ((mem_filter.1 hb).2.symm.trans hc)
  rw [sum_congr rfl hfib]
  have hin : ∀ b ∈ univ.filter (fun b => c b = z),
      ∑ a ∈ univ.filter (fun a => d a = b), I a =
        ∑ a ∈ (univ.filter (fun a => c (d a) = z)).filter (fun a => d a = b), I a := by
    intro b hb
    refine sum_congr ?_ fun _ _ => rfl
    ext a
    simp only [mem_filter, mem_univ, true_and]
    constructor
    · intro h; exact ⟨h ▸ (mem_filter.1 hb).2, h⟩
    · exact And.right
  rw [sum_congr rfl hin, sum_fiberwise_of_maps_to (fun a ha => by simpa using ha)]
  rfl

/-- Zero-fibre criterion: away from the basepoint, `d_* I` vanishes exactly when `I`
vanishes on the whole fibre (including the case of an empty fibre). -/
lemma push_eq_zero_iff (d : A → B) (I : NatGrade A a₀) {b : B} (hb : b ≠ b₀) :
    push d b₀ I b = 0 ↔ ∀ a, d a = b → I a = 0 := by
  rw [push_apply_of_ne _ _ hb, sum_eq_zero_iff]
  simp

instance instUnique [Subsingleton A] : Unique (NatGrade A a₀) where
  default := zero A a₀
  uniq I := by ext a; rw [Subsingleton.elim a a₀]; simp

end NatGrade

end StableAdams.SectionedFibrationClassification
