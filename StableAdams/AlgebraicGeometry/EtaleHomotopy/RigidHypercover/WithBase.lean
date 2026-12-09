module

public import StableAdams.AlgebraicGeometry.EtaleHomotopy.CechComparison.Basic
import Mathlib.Tactic.Lemma
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Pointed rigid hypercoverings with a prescribed degree-`0` cover

For a locally noetherian `X` and a rigid cover `A` of `X`, `RigidWithBase.withBase A` is a pointed
rigid hypercovering whose degree-`0` rigid cover is `A` (`withBase_A₀`), built by the canonical
one-step extensions on top of the base stage `S₀A A`. Consequently the degree-`0` cover functor
`HRRₚ(X) ⥤ RC(X)` is initial (`RigidWithBase.cover₀_initial`).
-/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite Simplicial
open StableAdams.EtaleHomotopyType.RigidStep StableAdams.EtaleHomotopyType.RigidCofiltered

namespace StableAdams.EtaleHomotopyType

namespace RigidWithBase

variable {Ω : Type u} [Field Ω] {X : Scheme.{u}} [IsLocallyNoetherian X]
  (A : StableAdams.AlgebraicPermutativeCategories.RigidCover Ω X)

/-- The sequence of pointed stages over the base `A`. -/
def seq : (n : ℕ) → RigidExistence.PStage Ω X n :=
  Nat.rec (motive := fun n => RigidExistence.PStage Ω X n)
    ⟨V₀A A, S₀A A, S₀A_pointed A⟩ fun _ P => P.next

/-- The tower over the base `A`. -/
def tower : SimplicialObject.TruncatedTower (Over X) where
  level n := (seq A n).V
  trunc_level_succ n := trunc_Zext (canLC (seq A n).S) (seq A n).hS

/-- The assembled simplicial object. -/
abbrev K : SimplicialObject (Over X) := (tower A).assemble

lemma pK (n : ℕ) : (seq A n).V = (SimplicialObject.truncation n).obj (K A) :=
  ((tower A).truncation_obj_assemble n).symm

/-- The stages of the truncations. -/
def sK (n : ℕ) : Stage Ω n ((SimplicialObject.truncation n).obj (K A)) :=
  pK A n ▸ (seq A n).S

lemma sK_pointed (n : ℕ) : (sK A n).Pointed := by
  unfold sK
  exact (Stage.pointed_transport (pK A n) _).2 (seq A n).hS

lemma sK_succ_decomp (n b : ℕ) (hb : b ≤ n) :
    (sK A (n + 1)).decomp b (by omega) = (sK A n).decomp b hb := by
  unfold sK
  exact RigidExistence.decomp_next (canLC (seq A n).S) (seq A n).hS (pK A (n + 1)) (pK A n) b hb

lemma sK_decomp (n b : ℕ) (hb : b ≤ n) :
    (sK A n).decomp b hb = (sK A b).decomp b le_rfl := by
  induction n, hb using Nat.le_induction with
  | base => rfl
  | succ m hbm ih => rw [sK_succ_decomp A m b hbm, ih]

/-- **The pointed rigid hypercovering with base `A`.** -/
def withBase : RigidHypercover Ω X where
  W := K A
  A₀ := (sK A 0).c₀.A
  e₀ := (sK A 0).c₀.e
  w₀ := (sK A 0).c₀.w
  A n := ((sK A (n + 1)).c n le_rfl).A
  e n := ((sK A (n + 1)).c n le_rfl).e
  w n := ((sK A (n + 1)).c n le_rfl).w.trans (congrArg CommaMorphism.left
    (SimplicialObject.Truncated.truncCoskUnit_app_eq_coskAdj_unit_app (show n ≤ n + 1 by omega)
      le_rfl (K A)))

lemma withBase_decomp (j : ℕ) : (withBase A).decomp j = (sK A j).decomp j le_rfl := by
  match j with
  | 0 => rfl
  | k + 1 => rfl

lemma withBase_pointed : (withBase A).Pointed := by
  intro j b e he t ht
  have hbj : b ≤ j := SimplexCategory.le_of_epi e
  rw [withBase_decomp, ← sK_decomp A j b hbj] at ht
  rw [withBase_decomp]
  exact sK_pointed A j j b le_rfl hbj e he t ht

omit [IsLocallyNoetherian X] in
lemma transport_c₀_A {V V' : SimplicialObject.Truncated (Over X) 0} (h : V = V')
    (S : Stage Ω 0 V) : (h ▸ S : Stage Ω 0 V').c₀.A = S.c₀.A := by
  subst h
  rfl

/-- **The degree-`0` cover of `withBase A` is `A`.** -/
lemma withBase_A₀ : (withBase A).A₀ = A :=
  transport_c₀_A (pK A 0) (seq A 0).S

/-- The pointed object of `HRRₚ(X)`. -/
abbrev withBaseP : PointedRigidHypercover Ω X := ⟨withBase A, withBase_pointed A⟩

variable (Ω X) in
/-- The degree-`0` cover functor on `HRRₚ(X)`. -/
abbrev cover₀P : PointedRigidHypercover Ω X ⥤ StableAdams.AlgebraicPermutativeCategories.RigidCover Ω X :=
  ObjectProperty.ι _ ⋙ RigidHypercover.cover₀ Ω X

/-- **The degree-`0` cover functor `HRRₚ(X) ⥤ RC(X)` is initial.** -/
theorem cover₀_initial : (cover₀P Ω X).Initial :=
  Functor.initial_of_exists_of_isCofiltered _
    (fun A => ⟨withBaseP A, ⟨eqToHom (withBase_A₀ A)⟩⟩)
    (fun _ _ => ⟨_, 𝟙 _, Subsingleton.elim _ _⟩)

end RigidWithBase

end StableAdams.EtaleHomotopyType
