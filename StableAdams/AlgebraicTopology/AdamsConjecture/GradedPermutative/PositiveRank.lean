module

public import StableAdams.AlgebraicTopology.AdamsConjecture.GradedPermutative.Basic
import Mathlib.Tactic.Lemma
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Graded permutative categories from their positive-rank data

The positive-rank data `(Xⁿ, G_n, ⊗, σ)` with its identities for positive ranks
determines a graded permutative category with the literal rank-zero convention `X⁰ = ∗`,
`G_0 = 1`, `∗ ⊗ y = y`, `x ⊗ ∗ = x`, `σ(∗, y) = σ(x, ∗) = 1`.
-/

universe v u

open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj
  Opposite

namespace StableAdams.AlgebraicPermutativeCategories

variable (C : Type u) [Category.{v} C] [CartesianMonoidalCategory C]

/-- Positive-rank data of a graded permutative category (rank-zero entries are ignored). -/
structure PosPermData where
  X : ℕ → SimplicialObject C
  G : ℕ → C
  [grp : ∀ i, GrpObj (G i)]
  pt : ∀ i (s : SimplexCategoryᵒᵖ), 𝟙_ C ⟶ (X i).obj s
  pt_natural : ∀ i {s s' : SimplexCategoryᵒᵖ} (α : s ⟶ s'), pt i s ≫ (X i).map α = pt i s'
  act : ∀ i (s : SimplexCategoryᵒᵖ), InternalRightAct ((X i).obj s) (G i)
  act_natural : ∀ i {s s' : SimplexCategoryᵒᵖ} (α : s ⟶ s') {T : C} (x : T ⟶ (X i).obj s)
    (g : T ⟶ G i), lift (x ≫ (X i).map α) g ≫ (act i s').act = (lift x g ≫ (act i s).act) ≫ (X i).map α
  tX : ∀ i j (s : SimplexCategoryᵒᵖ), (X i).obj s ⊗ (X j).obj s ⟶ (X (i + j)).obj s
  tX_natural : ∀ i j, 0 < i → 0 < j → ∀ {s s' : SimplexCategoryᵒᵖ} (α : s ⟶ s') {T : C}
    (x : T ⟶ (X i).obj s) (y : T ⟶ (X j).obj s), lift (x ≫ (X i).map α) (y ≫ (X j).map α) ≫ tX i j s' =
      (lift x y ≫ tX i j s) ≫ (X (i + j)).map α
  tG : ∀ i j, G i ⊗ G j ⟶ G (i + j)
  tG_one : ∀ i j, 0 < i → 0 < j → ∀ {T : C}, lift (1 : T ⟶ G i) (1 : T ⟶ G j) ≫ tG i j = 1
  tG_mul : ∀ i j, 0 < i → 0 < j → ∀ {T : C} (g g' : T ⟶ G i) (h h' : T ⟶ G j),
    lift (g * g') (h * h') ≫ tG i j = (lift g h ≫ tG i j) * (lift g' h' ≫ tG i j)
  tX_act : ∀ i j, 0 < i → 0 < j → ∀ s {T : C} (x : T ⟶ (X i).obj s) (y : T ⟶ (X j).obj s)
    (g : T ⟶ G i) (h : T ⟶ G j), lift (lift x g ≫ (act i s).act) (lift y h ≫ (act j s).act) ≫ tX i j s =
      lift (lift x y ≫ tX i j s) (lift g h ≫ tG i j) ≫ (act (i + j) s).act
  collapse_left : ∀ i j s, 0 < i → 0 < j → ∀ {T : C} (y : T ⟶ (X j).obj s),
    lift (toUnit T ≫ pt i s) y ≫ tX i j s = toUnit T ≫ pt (i + j) s
  collapse_right : ∀ i j s, 0 < i → 0 < j → ∀ {T : C} (x : T ⟶ (X i).obj s),
    lift x (toUnit T ≫ pt j s) ≫ tX i j s = toUnit T ≫ pt (i + j) s
  tX_assoc : ∀ i j k, 0 < i → 0 < j → 0 < k → ∀ s {T : C} (x : T ⟶ (X i).obj s)
    (y : T ⟶ (X j).obj s) (z : T ⟶ (X k).obj s),
    lift (lift x y ≫ tX i j s) z ≫ tX (i + j) k s ≫
        eqToHom (congrArg (fun r => (X r).obj s) (Nat.add_assoc i j k)) =
      lift x (lift y z ≫ tX j k s) ≫ tX i (j + k) s
  tG_assoc : ∀ i j k, 0 < i → 0 < j → 0 < k → ∀ {T : C} (g : T ⟶ G i) (h : T ⟶ G j) (l : T ⟶ G k),
    lift (lift g h ≫ tG i j) l ≫ tG (i + j) k ≫ eqToHom (congrArg G (Nat.add_assoc i j k)) =
      lift g (lift h l ≫ tG j k) ≫ tG i (j + k)
  sig : ∀ i j (s : SimplexCategoryᵒᵖ), (X i).obj s ⊗ (X j).obj s ⟶ G (i + j)
  sig_natural_simp : ∀ i j, 0 < i → 0 < j → ∀ {s s' : SimplexCategoryᵒᵖ} (α : s ⟶ s') {T : C}
    (x : T ⟶ (X i).obj s) (y : T ⟶ (X j).obj s),
    lift (x ≫ (X i).map α) (y ≫ (X j).map α) ≫ sig i j s' = lift x y ≫ sig i j s
  sig_tgt : ∀ i j, 0 < i → 0 < j → ∀ s {T : C} (x : T ⟶ (X i).obj s) (y : T ⟶ (X j).obj s),
    lift (lift x y ≫ tX i j s) (lift x y ≫ sig i j s) ≫ (act (i + j) s).act =
      lift y x ≫ tX j i s ≫ eqToHom (congrArg (fun r => (X r).obj s) (Nat.add_comm j i))
  sig_natural : ∀ i j, 0 < i → 0 < j → ∀ s {T : C} (x : T ⟶ (X i).obj s) (y : T ⟶ (X j).obj s)
    (g : T ⟶ G i) (h : T ⟶ G j),
    (lift g h ≫ tG i j) * (lift (lift x g ≫ (act i s).act) (lift y h ≫ (act j s).act) ≫ sig i j s) =
      (lift x y ≫ sig i j s) * (lift h g ≫ tG j i ≫ eqToHom (congrArg G (Nat.add_comm j i)))
  sig_sig : ∀ i j, 0 < i → 0 < j → ∀ s {T : C} (x : T ⟶ (X i).obj s) (y : T ⟶ (X j).obj s),
    (lift x y ≫ sig i j s) * (lift y x ≫ sig j i s ≫ eqToHom (congrArg G (Nat.add_comm j i))) = 1
  hexagon : ∀ i j k, 0 < i → 0 < j → 0 < k → ∀ s {T : C} (x : T ⟶ (X i).obj s)
    (y : T ⟶ (X j).obj s) (z : T ⟶ (X k).obj s),
    lift (lift x y ≫ tX i j s) z ≫ sig (i + j) k s ≫ eqToHom (congrArg G (Nat.add_assoc i j k)) =
      (lift 1 (lift y z ≫ sig j k s) ≫ tG i (j + k)) *
        (lift (lift x z ≫ sig i k s) 1 ≫ tG (i + k) j ≫
          eqToHom (congrArg G (rankHex i j k)))

attribute [instance] PosPermData.grp

namespace PosPermData

variable {C} (P : PosPermData C)

/-- The graded objects: `X⁰ = ∗`. -/
def gX : ℕ → SimplicialObject C
  | 0 => (Functor.const _).obj (𝟙_ C)
  | n + 1 => P.X (n + 1)

/-- The graded groups: `G_0 = 1`. -/
def gG : ℕ → C
  | 0 => 𝟙_ C
  | n + 1 => P.G (n + 1)

/-- The group structures. -/
@[instance_reducible] def gGrp : ∀ n, GrpObj (P.gG n)
  | 0 => GrpObj.instTensorUnit
  | n + 1 => P.grp (n + 1)

attribute [instance] gGrp

end PosPermData

variable {C} (P : PosPermData C)

namespace PosPermData

/-- Basepoints. -/
def gpt : ∀ i (s : SimplexCategoryᵒᵖ), 𝟙_ C ⟶ (P.gX i).obj s
  | 0, _ => 𝟙 _
  | n + 1, s => P.pt (n + 1) s

/-- The trivial action of `G_0` on `X⁰`, and the given actions in positive rank. -/
def gact : ∀ i (s : SimplexCategoryᵒᵖ), InternalRightAct ((P.gX i).obj s) (P.gG i)
  | 0, _ => ⟨fst _ _, fun x => lift_fst _ _, fun x g h => by simp⟩
  | n + 1, s => P.act (n + 1) s

/-- Tensor on objects, with strict units. -/
def gtX : ∀ i j (s : SimplexCategoryᵒᵖ), (P.gX i).obj s ⊗ (P.gX j).obj s ⟶ (P.gX (i + j)).obj s
  | 0, j, s => snd _ _ ≫ eqToHom (congrArg (fun k => (P.gX k).obj s) (Nat.zero_add j).symm)
  | _ + 1, 0, _ => fst _ _
  | i + 1, j + 1, s => P.tX (i + 1) (j + 1) s

/-- Tensor on groups, with strict units. -/
def gtG : ∀ i j, P.gG i ⊗ P.gG j ⟶ P.gG (i + j)
  | 0, j => snd _ _ ≫ eqToHom (congrArg P.gG (Nat.zero_add j).symm)
  | _ + 1, 0 => fst _ _
  | i + 1, j + 1 => P.tG (i + 1) (j + 1)

/-- The symmetry lift, trivial when a rank is zero. -/
def gsig : ∀ i j (s : SimplexCategoryᵒᵖ), (P.gX i).obj s ⊗ (P.gX j).obj s ⟶ P.gG (i + j)
  | 0, _, _ => toUnit _ ≫ η
  | _ + 1, 0, _ => toUnit _ ≫ η
  | i + 1, j + 1, s => P.sig (i + 1) (j + 1) s

variable {T : C}

lemma gsig_zero_left (j : ℕ) (s : SimplexCategoryᵒᵖ) (w : T ⟶ (P.gX 0).obj s ⊗ (P.gX j).obj s) :
    w ≫ P.gsig 0 j s = 1 := by
  rw [gsig, ← Category.assoc, toUnit_unique (w ≫ toUnit _) (toUnit T)]
  rfl

lemma gsig_zero_right (i : ℕ) (s : SimplexCategoryᵒᵖ) (w : T ⟶ (P.gX i).obj s ⊗ (P.gX 0).obj s) :
    w ≫ P.gsig i 0 s = 1 := by
  cases i with
  | zero => exact P.gsig_zero_left 0 s w
  | succ i => rw [gsig, ← Category.assoc, toUnit_unique (w ≫ toUnit _) (toUnit T)]; rfl

lemma cast_one {a a' : ℕ} (h : a = a') :
    (1 : T ⟶ P.gG a) ≫ eqToHom (congrArg P.gG h) = 1 := by
  subst h; simp

lemma cast_mul {a a' : ℕ} (h : a = a') (g g' : T ⟶ P.gG a) :
    (g * g') ≫ eqToHom (congrArg P.gG h) =
      (g ≫ eqToHom (congrArg P.gG h)) * (g' ≫ eqToHom (congrArg P.gG h)) := by
  subst h; simp

lemma unit_eq (s : SimplexCategoryᵒᵖ) (u u' : T ⟶ (P.gX 0).obj s) : u = u' :=
  toUnit_unique u u'

lemma unitG_eq (u u' : T ⟶ P.gG 0) : u = u' := toUnit_unique u u'

section laws

variable {T : C}

/-! Equality transport. -/

lemma map_cast {a b : ℕ} (h : a = b) {s s' : SimplexCategoryᵒᵖ} (α : s ⟶ s') :
    (P.gX a).map α ≫ eqToHom (congrArg (fun k => (P.gX k).obj s') h) =
      eqToHom (congrArg (fun k => (P.gX k).obj s) h) ≫ (P.gX b).map α := by
  subst h; simp

lemma act_cast {a a' : ℕ} (h : a = a') (s : SimplexCategoryᵒᵖ) (x : T ⟶ (P.gX a).obj s)
    (g : T ⟶ P.gG a) :
    lift (x ≫ eqToHom (congrArg (fun k => (P.gX k).obj s) h)) (g ≫ eqToHom (congrArg P.gG h)) ≫
        (P.gact a' s).act = (lift x g ≫ (P.gact a s).act) ≫ eqToHom (congrArg (fun k => (P.gX k).obj s) h) := by
  subst h; simp

lemma tX_castL {a a' : ℕ} (h : a = a') {b : ℕ} (s : SimplexCategoryᵒᵖ) (x : T ⟶ (P.gX a).obj s)
    (y : T ⟶ (P.gX b).obj s) :
    lift (x ≫ eqToHom (congrArg (fun k => (P.gX k).obj s) h)) y ≫ P.gtX a' b s =
      (lift x y ≫ P.gtX a b s) ≫ eqToHom (congrArg (fun k => (P.gX k).obj s) (by rw [h])) := by
  subst h; simp

lemma tX_castR {a : ℕ} {b b' : ℕ} (h : b = b') (s : SimplexCategoryᵒᵖ) (x : T ⟶ (P.gX a).obj s)
    (y : T ⟶ (P.gX b).obj s) :
    lift x (y ≫ eqToHom (congrArg (fun k => (P.gX k).obj s) h)) ≫ P.gtX a b' s =
      (lift x y ≫ P.gtX a b s) ≫ eqToHom (congrArg (fun k => (P.gX k).obj s) (by rw [h])) := by
  subst h; simp

lemma tG_castL {a a' : ℕ} (h₁ : a = a') {b : ℕ} (g : T ⟶ P.gG a) (h : T ⟶ P.gG b) :
    lift (g ≫ eqToHom (congrArg P.gG h₁)) h ≫ P.gtG a' b =
      (lift g h ≫ P.gtG a b) ≫ eqToHom (congrArg P.gG (by rw [h₁])) := by
  subst h₁; simp

lemma tG_castR {a : ℕ} {b b' : ℕ} (h₂ : b = b') (g : T ⟶ P.gG a) (h : T ⟶ P.gG b) :
    lift g (h ≫ eqToHom (congrArg P.gG h₂)) ≫ P.gtG a b' =
      (lift g h ≫ P.gtG a b) ≫ eqToHom (congrArg P.gG (by rw [h₂])) := by
  subst h₂; simp

lemma sig_castL {a a' : ℕ} (h : a = a') {b : ℕ} (s : SimplexCategoryᵒᵖ) (x : T ⟶ (P.gX a).obj s)
    (y : T ⟶ (P.gX b).obj s) :
    lift (x ≫ eqToHom (congrArg (fun k => (P.gX k).obj s) h)) y ≫ P.gsig a' b s =
      (lift x y ≫ P.gsig a b s) ≫ eqToHom (congrArg P.gG (by rw [h])) := by
  subst h; simp

/-! The graded laws. -/

lemma g_pt_natural (i : ℕ) {s s' : SimplexCategoryᵒᵖ} (α : s ⟶ s') :
    P.gpt i s ≫ (P.gX i).map α = P.gpt i s' := by
  cases i with
  | zero => exact Category.id_comp _
  | succ i => exact P.pt_natural (i + 1) α

lemma g_act_natural (i : ℕ) {s s' : SimplexCategoryᵒᵖ} (α : s ⟶ s') (x : T ⟶ (P.gX i).obj s)
    (g : T ⟶ P.gG i) :
    lift (x ≫ (P.gX i).map α) g ≫ (P.gact i s').act = (lift x g ≫ (P.gact i s).act) ≫ (P.gX i).map α := by
  cases i with
  | zero => simp [gact]
  | succ i => exact P.act_natural (i + 1) α x g

lemma g_tX_natural (i j : ℕ) {s s' : SimplexCategoryᵒᵖ} (α : s ⟶ s') (x : T ⟶ (P.gX i).obj s)
    (y : T ⟶ (P.gX j).obj s) :
    lift (x ≫ (P.gX i).map α) (y ≫ (P.gX j).map α) ≫ P.gtX i j s' =
      (lift x y ≫ P.gtX i j s) ≫ (P.gX (i + j)).map α := by
  cases i with
  | zero =>
    simp only [gtX, lift_snd_assoc, Category.assoc]
    rw [map_cast P (Nat.zero_add j).symm]
  | succ i =>
    cases j with
    | zero => simp [gtX]
    | succ j => exact P.tX_natural (i + 1) (j + 1) (Nat.succ_pos _) (Nat.succ_pos _) α x y

lemma g_tG_one (i j : ℕ) : lift (1 : T ⟶ P.gG i) (1 : T ⟶ P.gG j) ≫ P.gtG i j = 1 := by
  cases i with
  | zero => simp only [gtG, lift_snd_assoc]; exact P.cast_one (Nat.zero_add j).symm
  | succ i =>
    cases j with
    | zero => simp [gtG]
    | succ j => exact P.tG_one (i + 1) (j + 1) (Nat.succ_pos _) (Nat.succ_pos _)

lemma g_tG_mul (i j : ℕ) (g g' : T ⟶ P.gG i) (h h' : T ⟶ P.gG j) :
    lift (g * g') (h * h') ≫ P.gtG i j = (lift g h ≫ P.gtG i j) * (lift g' h' ≫ P.gtG i j) := by
  cases i with
  | zero => simp only [gtG, lift_snd_assoc]; exact P.cast_mul (Nat.zero_add j).symm _ _
  | succ i =>
    cases j with
    | zero => simp [gtG]
    | succ j => exact P.tG_mul (i + 1) (j + 1) (Nat.succ_pos _) (Nat.succ_pos _) g g' h h'

lemma g_tX_act (i j : ℕ) (s : SimplexCategoryᵒᵖ) (x : T ⟶ (P.gX i).obj s) (y : T ⟶ (P.gX j).obj s)
    (g : T ⟶ P.gG i) (h : T ⟶ P.gG j) :
    lift (lift x g ≫ (P.gact i s).act) (lift y h ≫ (P.gact j s).act) ≫ P.gtX i j s =
      lift (lift x y ≫ P.gtX i j s) (lift g h ≫ P.gtG i j) ≫ (P.gact (i + j) s).act := by
  cases i with
  | zero =>
    simp only [gtX, gtG, lift_snd_assoc]
    rw [act_cast P (Nat.zero_add j).symm]
  | succ i =>
    cases j with
    | zero => simp [gtX, gtG]
    | succ j => exact P.tX_act (i + 1) (j + 1) (Nat.succ_pos _) (Nat.succ_pos _) s x y g h

lemma g_collapse_left (i j : ℕ) (s : SimplexCategoryᵒᵖ) (hi : 0 < i) (hj : 0 < j)
    (y : T ⟶ (P.gX j).obj s) :
    lift (toUnit T ≫ P.gpt i s) y ≫ P.gtX i j s = toUnit T ≫ P.gpt (i + j) s := by
  obtain ⟨i, rfl⟩ : ∃ i', i = i' + 1 := ⟨i - 1, by omega⟩
  obtain ⟨j, rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
  exact P.collapse_left (i + 1) (j + 1) s hi hj y

lemma g_collapse_right (i j : ℕ) (s : SimplexCategoryᵒᵖ) (hi : 0 < i) (hj : 0 < j)
    (x : T ⟶ (P.gX i).obj s) :
    lift x (toUnit T ≫ P.gpt j s) ≫ P.gtX i j s = toUnit T ≫ P.gpt (i + j) s := by
  obtain ⟨i, rfl⟩ : ∃ i', i = i' + 1 := ⟨i - 1, by omega⟩
  obtain ⟨j, rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
  exact P.collapse_right (i + 1) (j + 1) s hi hj x

lemma g_tX_unit_left (j : ℕ) (s : SimplexCategoryᵒᵖ) (u : T ⟶ (P.gX 0).obj s) (y : T ⟶ (P.gX j).obj s) :
    lift u y ≫ P.gtX 0 j s = y ≫ eqToHom (congrArg (fun k => (P.gX k).obj s) (Nat.zero_add j).symm) := by
  simp only [gtX, lift_snd_assoc]

lemma g_tX_unit_right (i : ℕ) (s : SimplexCategoryᵒᵖ) (x : T ⟶ (P.gX i).obj s) (u : T ⟶ (P.gX 0).obj s) :
    lift x u ≫ P.gtX i 0 s = x := by
  cases i with
  | zero =>
    simp only [gtX, lift_snd_assoc]
    rw [eqToHom_refl, Category.comp_id]
    exact P.unit_eq s u x
  | succ i => simp [gtX]

lemma g_tG_unit_left (j : ℕ) (u : T ⟶ P.gG 0) (h : T ⟶ P.gG j) :
    lift u h ≫ P.gtG 0 j = h ≫ eqToHom (congrArg P.gG (Nat.zero_add j).symm) := by
  simp only [gtG, lift_snd_assoc]

lemma g_tG_unit_right (i : ℕ) (g : T ⟶ P.gG i) (u : T ⟶ P.gG 0) : lift g u ≫ P.gtG i 0 = g := by
  cases i with
  | zero =>
    simp only [gtG, lift_snd_assoc]
    rw [eqToHom_refl, Category.comp_id]
    exact P.unitG_eq u g
  | succ i => simp [gtG]

lemma g_tX_assoc (i j k : ℕ) (s : SimplexCategoryᵒᵖ) (x : T ⟶ (P.gX i).obj s)
    (y : T ⟶ (P.gX j).obj s) (z : T ⟶ (P.gX k).obj s) :
    lift (lift x y ≫ P.gtX i j s) z ≫ P.gtX (i + j) k s ≫
        eqToHom (congrArg (fun r => (P.gX r).obj s) (Nat.add_assoc i j k)) =
      lift x (lift y z ≫ P.gtX j k s) ≫ P.gtX i (j + k) s := by
  cases i with
  | zero =>
    rw [g_tX_unit_left, g_tX_unit_left, ← Category.assoc, tX_castL P (Nat.zero_add j).symm]
    simp only [Category.assoc, eqToHom_trans]
  | succ i =>
    cases j with
    | zero =>
      rw [g_tX_unit_right, g_tX_unit_left, tX_castR P (Nat.zero_add k).symm]
      simp only [Category.assoc]
    | succ j =>
      cases k with
      | zero =>
        rw [← Category.assoc, g_tX_unit_right, g_tX_unit_right, eqToHom_refl, Category.comp_id]
      | succ k =>
        exact P.tX_assoc (i + 1) (j + 1) (k + 1) (Nat.succ_pos _) (Nat.succ_pos _)
          (Nat.succ_pos _) s x y z

lemma g_tG_assoc (i j k : ℕ) (g : T ⟶ P.gG i) (h : T ⟶ P.gG j) (l : T ⟶ P.gG k) :
    lift (lift g h ≫ P.gtG i j) l ≫ P.gtG (i + j) k ≫ eqToHom (congrArg P.gG (Nat.add_assoc i j k)) =
      lift g (lift h l ≫ P.gtG j k) ≫ P.gtG i (j + k) := by
  cases i with
  | zero =>
    rw [g_tG_unit_left, g_tG_unit_left, ← Category.assoc, tG_castL P (Nat.zero_add j).symm]
    simp only [Category.assoc, eqToHom_trans]
  | succ i =>
    cases j with
    | zero =>
      rw [g_tG_unit_right, g_tG_unit_left, tG_castR P (Nat.zero_add k).symm]
      simp only [Category.assoc]
    | succ j =>
      cases k with
      | zero =>
        rw [← Category.assoc, g_tG_unit_right, g_tG_unit_right, eqToHom_refl, Category.comp_id]
      | succ k =>
        exact P.tG_assoc (i + 1) (j + 1) (k + 1) (Nat.succ_pos _) (Nat.succ_pos _)
          (Nat.succ_pos _) g h l

lemma g_sig_natural_simp (i j : ℕ) {s s' : SimplexCategoryᵒᵖ} (α : s ⟶ s') (x : T ⟶ (P.gX i).obj s)
    (y : T ⟶ (P.gX j).obj s) :
    lift (x ≫ (P.gX i).map α) (y ≫ (P.gX j).map α) ≫ P.gsig i j s' = lift x y ≫ P.gsig i j s := by
  cases i with
  | zero => rw [gsig_zero_left, gsig_zero_left]
  | succ i =>
    cases j with
    | zero => rw [gsig_zero_right, gsig_zero_right]
    | succ j => exact P.sig_natural_simp (i + 1) (j + 1) (Nat.succ_pos _) (Nat.succ_pos _) α x y

lemma g_sig_tgt (i j : ℕ) (s : SimplexCategoryᵒᵖ) (x : T ⟶ (P.gX i).obj s) (y : T ⟶ (P.gX j).obj s) :
    lift (lift x y ≫ P.gtX i j s) (lift x y ≫ P.gsig i j s) ≫ (P.gact (i + j) s).act =
      lift y x ≫ P.gtX j i s ≫ eqToHom (congrArg (fun r => (P.gX r).obj s) (Nat.add_comm j i)) := by
  cases i with
  | zero =>
    rw [gsig_zero_left, g_tX_unit_left, (P.gact (0 + j) s).act_one]
    cases j with
    | zero => exact P.unit_eq s _ _
    | succ j =>
      rw [← Category.assoc, g_tX_unit_right]
  | succ i =>
    cases j with
    | zero =>
      rw [gsig_zero_right, g_tX_unit_right, (P.gact (i + 1) s).act_one, ← Category.assoc,
        g_tX_unit_left]
      simp only [Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id]
    | succ j => exact P.sig_tgt (i + 1) (j + 1) (Nat.succ_pos _) (Nat.succ_pos _) s x y

lemma g_sig_natural (i j : ℕ) (s : SimplexCategoryᵒᵖ) (x : T ⟶ (P.gX i).obj s)
    (y : T ⟶ (P.gX j).obj s) (g : T ⟶ P.gG i) (h : T ⟶ P.gG j) :
    (lift g h ≫ P.gtG i j) *
        (lift (lift x g ≫ (P.gact i s).act) (lift y h ≫ (P.gact j s).act) ≫ P.gsig i j s) =
      (lift x y ≫ P.gsig i j s) * (lift h g ≫ P.gtG j i ≫ eqToHom (congrArg P.gG (Nat.add_comm j i))) := by
  cases i with
  | zero =>
    rw [gsig_zero_left, gsig_zero_left, g_tG_unit_left, _root_.mul_one, _root_.one_mul]
    cases j with
    | zero => exact P.unitG_eq _ _
    | succ j => rw [← Category.assoc, g_tG_unit_right]
  | succ i =>
    cases j with
    | zero =>
      rw [gsig_zero_right, gsig_zero_right, g_tG_unit_right, _root_.mul_one, _root_.one_mul, ← Category.assoc,
        g_tG_unit_left]
      simp only [Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id]
    | succ j => exact P.sig_natural (i + 1) (j + 1) (Nat.succ_pos _) (Nat.succ_pos _) s x y g h

lemma g_sig_sig (i j : ℕ) (s : SimplexCategoryᵒᵖ) (x : T ⟶ (P.gX i).obj s) (y : T ⟶ (P.gX j).obj s) :
    (lift x y ≫ P.gsig i j s) * (lift y x ≫ P.gsig j i s ≫ eqToHom (congrArg P.gG (Nat.add_comm j i))) = 1 := by
  cases i with
  | zero =>
    rw [gsig_zero_left, ← Category.assoc, gsig_zero_right, cast_one, _root_.one_mul]
    omega
  | succ i =>
    cases j with
    | zero =>
      rw [gsig_zero_right, ← Category.assoc, gsig_zero_left, cast_one, _root_.one_mul]
      omega
    | succ j => exact P.sig_sig (i + 1) (j + 1) (Nat.succ_pos _) (Nat.succ_pos _) s x y

lemma g_hexagon (i j k : ℕ) (s : SimplexCategoryᵒᵖ) (x : T ⟶ (P.gX i).obj s)
    (y : T ⟶ (P.gX j).obj s) (z : T ⟶ (P.gX k).obj s) :
    lift (lift x y ≫ P.gtX i j s) z ≫ P.gsig (i + j) k s ≫ eqToHom (congrArg P.gG (Nat.add_assoc i j k)) =
      (lift 1 (lift y z ≫ P.gsig j k s) ≫ P.gtG i (j + k)) *
        (lift (lift x z ≫ P.gsig i k s) 1 ≫ P.gtG (i + k) j ≫
          eqToHom (congrArg P.gG (rankHex i j k))) := by
  cases i with
  | zero =>
    rw [g_tX_unit_left, ← Category.assoc, sig_castL P (Nat.zero_add j).symm, g_tG_unit_left,
      gsig_zero_left, ← Category.assoc (lift 1 1), g_tG_one, cast_one, _root_.mul_one]
    · simp only [Category.assoc, eqToHom_trans]
    · omega
  | succ i =>
    cases j with
    | zero =>
      rw [g_tX_unit_right, gsig_zero_left, g_tG_one, _root_.one_mul,
        ← Category.assoc (lift (lift x z ≫ P.gsig (i + 1) k s) 1), g_tG_unit_right]
      simp only [Category.assoc, eqToHom_trans]
    | succ j =>
      cases k with
      | zero =>
        rw [← Category.assoc, gsig_zero_right, cast_one, gsig_zero_right, gsig_zero_right, g_tG_one,
          ← Category.assoc (lift 1 1), g_tG_one, cast_one, _root_.mul_one]
        all_goals omega
      | succ k =>
        exact P.hexagon (i + 1) (j + 1) (k + 1) (Nat.succ_pos _) (Nat.succ_pos _)
          (Nat.succ_pos _) s x y z

end laws

/-- The graded permutative category with the literal rank-zero convention. -/
def toGraded : GradedPermCat C where
  X := P.gX
  G := P.gG
  grp := P.gGrp
  pt := P.gpt
  pt_natural i _ _ α := P.g_pt_natural i α
  X_zero _ := isTerminalTensorUnit
  G_zero := isTerminalTensorUnit
  act := P.gact
  act_natural i _ _ α _ x g := P.g_act_natural i α x g
  tX := P.gtX
  tX_natural i j _ _ α _ x y := P.g_tX_natural i j α x y
  tG := P.gtG
  tG_one i j _ := P.g_tG_one i j
  tG_mul i j _ g g' h h' := P.g_tG_mul i j g g' h h'
  tX_act i j s _ x y g h := P.g_tX_act i j s x y g h
  collapse_left i j s hi hj _ y := P.g_collapse_left i j s hi hj y
  collapse_right i j s hi hj _ x := P.g_collapse_right i j s hi hj x
  tX_unit_left j s _ u y := P.g_tX_unit_left j s u y
  tX_unit_right i s _ x u := P.g_tX_unit_right i s x u
  tG_unit_left j _ u h := P.g_tG_unit_left j u h
  tG_unit_right i _ g u := P.g_tG_unit_right i g u
  tX_assoc i j k s _ x y z := P.g_tX_assoc i j k s x y z
  tG_assoc i j k _ g h l := P.g_tG_assoc i j k g h l
  sig := P.gsig
  sig_natural_simp i j _ _ α _ x y := P.g_sig_natural_simp i j α x y
  sig_tgt i j s _ x y := P.g_sig_tgt i j s x y
  sig_natural i j s _ x y g h := P.g_sig_natural i j s x y g h
  sig_unit_left j s _ u y := P.gsig_zero_left j s (lift u y)
  sig_unit_right i s _ x u := P.gsig_zero_right i s (lift x u)
  sig_sig i j s _ x y := P.g_sig_sig i j s x y
  hexagon i j k s _ x y z := P.g_hexagon i j k s x y z

lemma toGraded_X (n : ℕ) : P.toGraded.X (n + 1) = P.X (n + 1) := rfl

lemma toGraded_G (n : ℕ) : P.toGraded.G (n + 1) = P.G (n + 1) := rfl

lemma toGraded_X_zero : P.toGraded.X 0 = (Functor.const _).obj (𝟙_ C) := rfl

lemma toGraded_G_zero : P.toGraded.G 0 = 𝟙_ C := rfl

end PosPermData

end StableAdams.AlgebraicPermutativeCategories

namespace StableAdams.AlgebraicPermutativeCategories

open AlgebraicGeometry

/-- A graded permutative category internal to
schemes over `B` (for the paper, `B = Spec ℂ`) whose object schemes `Xⁱ_s` are locally of finite
type over `B`; `X⁰ = B` and `G_0 = B` (the trivial group) are part of `GradedPermCat`. -/
structure GradedAlgPermCat (B : Scheme.{0}) extends GradedPermCat (Over B) where
  lft : ∀ i (s : SimplexCategoryᵒᵖ), LocallyOfFiniteType ((X i).obj s).hom

/-- Positive-rank local finite type gives local finite type in every rank (`X⁰ = B`). -/
lemma PosPermData.lft_toGraded {B : Scheme.{0}} (P : PosPermData (Over B))
    (h : ∀ n (s : SimplexCategoryᵒᵖ), LocallyOfFiniteType ((P.X (n + 1)).obj s).hom) :
    ∀ i (s : SimplexCategoryᵒᵖ), LocallyOfFiniteType ((P.toGraded.X i).obj s).hom
  | 0, _ => by change LocallyOfFiniteType (𝟙 B); infer_instance
  | n + 1, s => h n s

/-- The graded algebraic permutative category of positive-rank data with locally finite type
positive-rank objects. -/
noncomputable def PosPermData.toAlg {B : Scheme.{0}} (P : PosPermData (Over B))
    (h : ∀ n (s : SimplexCategoryᵒᵖ), LocallyOfFiniteType ((P.X (n + 1)).obj s).hom) :
    GradedAlgPermCat B where
  toGradedPermCat := P.toGraded
  lft := P.lft_toGraded h

end StableAdams.AlgebraicPermutativeCategories
