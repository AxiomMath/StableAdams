module

public import StableAdams.AlgebraicGeometry.EtaleHomotopy.RigidHypercover.StageExtension
public import StableAdams.AlgebraicGeometry.EtaleHomotopy.RigidHypercover.Basic
public import StableAdams.AlgebraicTopology.SimplicialObject.Truncated.Tower
public import Mathlib.Tactic.Lemma
public import StableAdams.AlgebraicGeometry.EtaleHomotopy.RigidCover.ConnectedSummand
public import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Existence of rigid hypercoverings

A rigid hypercovering `R` of `X` is *pointed* if its degeneracies send marks to marks: for every
epimorphism `e : [j] ⟶ [b]` and every mark `t` of `W_b` (the image of the base point of a summand
of the rigid cover in degree `b`), `t ≫ W(e)` is a mark of `W_j`. Pointedness is what makes the
common refinement of two rigid hypercoverings constructible: maps of rigid hypercoverings preserve
marks, so they cannot reconcile two different degeneracies on the same lower-degree data.

**Theorem** (`RigidHypercover.exists_pointed`). For every locally noetherian scheme `X` and every
field `Ω` there is a pointed rigid hypercovering of `X`. It is built degree by degree: the
canonical rigid cover of `X` in degree `0`, and in degree `n + 1` the canonical rigid cover of the
matching object `(cosk_n W)_{n+1}` (which is étale over `X`, hence locally noetherian), with
degeneracies the summandwise lifts of the degeneracy cones (`RigidStep`, `OneStep`); the
truncated stages are assembled with the Stacks `TruncatedTower`.
-/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite Simplicial
open StableAdams.EtaleHomotopyType.TruncMatching StableAdams.EtaleHomotopyType.RigidStep

namespace StableAdams.EtaleHomotopyType

variable {Ω : Type u} [Field Ω] {X : Scheme.{u}}

namespace RigidHypercover

/-- The pointed decomposition of each term of a rigid hypercovering. -/
def decomp (R : RigidHypercover Ω X) (j : ℕ) : Decomp Ω (R.W.obj (op ⦋j⦌)).left :=
  match j with
  | 0 => Decomp.ofCover R.A₀ R.e₀
  | k + 1 => Decomp.ofCover (R.A k) (R.e k)

/-- A rigid hypercovering is *pointed* if its degeneracies send marks to marks. -/
def Pointed (R : RigidHypercover Ω X) : Prop :=
  ∀ (j b : ℕ) (e : ⦋j⦌ ⟶ ⦋b⦌), Epi e → ∀ t, (R.decomp b).IsMark t →
    (R.decomp j).IsMark (t ≫ (R.W.map e.op).left)

end RigidHypercover

namespace RigidExistence

variable [IsLocallyNoetherian X]

variable (Ω X) in
/-- The base: the `0`-truncated object given by the canonical rigid cover of `X`. -/
abbrev V₀ : SimplicialObject.Truncated (Over X) 0 :=
  (SimplicialObject.truncation 0).obj ((Functor.const _).obj
    (Over.mk (StableAdams.AlgebraicPermutativeCategories.RigidCover.canonical : StableAdams.AlgebraicPermutativeCategories.RigidCover Ω X).totalMap))

variable (Ω X) in
/-- The base stage. -/
def S₀ : Stage Ω 0 (V₀ Ω X) where
  c₀ := ⟨StableAdams.AlgebraicPermutativeCategories.RigidCover.canonical, Iso.refl _, Category.id_comp _⟩
  c k hk := absurd hk (by omega)
  etale _ := inferInstanceAs (Etale (StableAdams.AlgebraicPermutativeCategories.RigidCover.canonical :
    StableAdams.AlgebraicPermutativeCategories.RigidCover Ω X).totalMap)

lemma S₀_pointed : (S₀ Ω X).Pointed := by
  intro j b hj hb e _ t ht
  obtain rfl : j = 0 := by omega
  obtain rfl : b = 0 := by omega
  obtain rfl := SimplexCategory.eq_id_of_epi e
  rw [tMap_id', Over.id_left, Category.comp_id]
  exact ht

variable (Ω X) in
/-- A pointed `n`-truncated rigid stage. -/
structure PStage (n : ℕ) where
  /-- The truncated simplicial object. -/
  V : SimplicialObject.Truncated (Over X) n
  /-- The stage. -/
  S : Stage Ω n V
  hS : S.Pointed

/-- The one-step extension of a pointed stage. -/
def PStage.next {n : ℕ} (P : PStage Ω X n) : PStage Ω X (n + 1) :=
  ⟨Zext (canLC P.S) P.hS, Snext (canLC P.S) P.hS, Snext_pointed (canLC P.S) P.hS⟩

variable (Ω X) in
/-- The sequence of pointed stages. -/
def seq : (n : ℕ) → PStage Ω X n :=
  Nat.rec (motive := fun n => PStage Ω X n) ⟨V₀ Ω X, S₀ Ω X, S₀_pointed⟩ fun _ P => P.next

variable (Ω X) in
/-- The tower of truncated simplicial objects. -/
def tower : SimplicialObject.TruncatedTower (Over X) where
  level n := (seq Ω X n).V
  trunc_level_succ n := trunc_Zext (canLC (seq Ω X n).S) (seq Ω X n).hS

variable (Ω X) in
/-- The assembled simplicial object. -/
abbrev K : SimplicialObject (Over X) := (tower Ω X).assemble

variable (Ω X) in
lemma pK (n : ℕ) : (seq Ω X n).V = (SimplicialObject.truncation n).obj (K Ω X) :=
  ((tower Ω X).truncation_obj_assemble n).symm

variable (Ω X) in
/-- The stages of the truncations of the assembled object. -/
def sK (n : ℕ) : Stage Ω n ((SimplicialObject.truncation n).obj (K Ω X)) :=
  pK Ω X n ▸ (seq Ω X n).S

lemma sK_pointed (n : ℕ) : (sK Ω X n).Pointed := by
  unfold sK
  exact (Stage.pointed_transport (pK Ω X n) _).2 (seq Ω X n).hS

omit [IsLocallyNoetherian X] in
lemma decomp_next {n : ℕ} {V : SimplicialObject.Truncated (Over X) n} {S : Stage Ω n V}
    (L : LiftCover S) (hS : S.Pointed) {W : SimplicialObject.Truncated (Over X) (n + 1)}
    (q : Zext L hS = W)
    (p : V = (SimplicialObject.Truncated.trunc (Over X) (n + 1) n (by omega)).obj W) (b : ℕ)
    (hb : b ≤ n) :
    (q ▸ Snext L hS : Stage Ω (n + 1) W).decomp b (by omega) =
      (p ▸ S : Stage Ω n _).decomp b hb := by
  subst q
  rw [Snext, Stage.extendTop_decomp_low]

lemma sK_succ_decomp (n b : ℕ) (hb : b ≤ n) :
    (sK Ω X (n + 1)).decomp b (by omega) = (sK Ω X n).decomp b hb := by
  unfold sK
  exact decomp_next (canLC (seq Ω X n).S) (seq Ω X n).hS (pK Ω X (n + 1)) (pK Ω X n) b hb

lemma sK_decomp (n b : ℕ) (hb : b ≤ n) :
    (sK Ω X n).decomp b hb = (sK Ω X b).decomp b le_rfl := by
  induction n, hb using Nat.le_induction with
  | base => rfl
  | succ m hbm ih => rw [sK_succ_decomp m b hbm, ih]

variable (Ω X) in
/-- **The constructed rigid hypercovering.** -/
def rigidHypercover : RigidHypercover Ω X where
  W := K Ω X
  A₀ := (sK Ω X 0).c₀.A
  e₀ := (sK Ω X 0).c₀.e
  w₀ := (sK Ω X 0).c₀.w
  A n := ((sK Ω X (n + 1)).c n le_rfl).A
  e n := ((sK Ω X (n + 1)).c n le_rfl).e
  w n := ((sK Ω X (n + 1)).c n le_rfl).w.trans (congrArg CommaMorphism.left
    (SimplicialObject.Truncated.truncCoskUnit_app_eq_coskAdj_unit_app (show n ≤ n + 1 by omega)
      le_rfl (K Ω X)))

lemma rigidHypercover_decomp (j : ℕ) :
    (rigidHypercover Ω X).decomp j = (sK Ω X j).decomp j le_rfl := by
  match j with
  | 0 => rfl
  | k + 1 => rfl

lemma rigidHypercover_pointed : (rigidHypercover Ω X).Pointed := by
  intro j b e he t ht
  have hbj : b ≤ j := SimplexCategory.le_of_epi e
  rw [rigidHypercover_decomp, ← sK_decomp j b hbj] at ht
  rw [rigidHypercover_decomp]
  exact sK_pointed j j b le_rfl hbj e he t ht

end RigidExistence

variable (Ω X) in
/-- **Existence of pointed rigid hypercoverings** of a locally noetherian scheme. -/
theorem RigidHypercover.exists_pointed [IsLocallyNoetherian X] :
    ∃ R : RigidHypercover Ω X, R.Pointed :=
  ⟨RigidExistence.rigidHypercover Ω X, RigidExistence.rigidHypercover_pointed⟩

end StableAdams.EtaleHomotopyType
