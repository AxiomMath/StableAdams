module

public import StableAdams.AlgebraicTopology.AdamsConjecture.GradedPermutative.PositiveRank
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.Linter.Style
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Functors of graded permutative categories from positive-rank data

A family of maps of the positive-rank
data compatible with basepoints, actions, tensors, group tensors and symmetry lifts in positive ranks
extends, by identities in rank zero, to a functor of the graded permutative categories with the
literal rank-zero convention.
-/

universe v u

open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj Opposite

namespace StableAdams.AlgebraicPermutativeCategories

namespace PosPermData

variable {C : Type u} [Category.{v} C] [CartesianMonoidalCategory C] [BraidedCategory C]

/-- A map of positive-rank data (the rank-zero entries are ignored). -/
structure PosHom (P P' : PosPermData C) where
  fX : ∀ i, 0 < i → (P.X i ⟶ P'.X i)
  fG : ∀ i, 0 < i → (P.G i ⟶ P'.G i)
  fG_one : ∀ i (hi : 0 < i) {T : C}, (1 : T ⟶ P.G i) ≫ fG i hi = 1
  fG_mul : ∀ i (hi : 0 < i) {T : C} (g h : T ⟶ P.G i), (g * h) ≫ fG i hi = (g ≫ fG i hi) * (h ≫ fG i hi)
  pt : ∀ i (hi : 0 < i) s, P.pt i s ≫ (fX i hi).app s = P'.pt i s
  act : ∀ i (hi : 0 < i) s {T : C} (x : T ⟶ (P.X i).obj s) (g : T ⟶ P.G i),
    (lift x g ≫ (P.act i s).act) ≫ (fX i hi).app s = lift (x ≫ (fX i hi).app s) (g ≫ fG i hi) ≫ (P'.act i s).act
  tX : ∀ i j (hi : 0 < i) (hj : 0 < j) s {T : C} (x : T ⟶ (P.X i).obj s) (y : T ⟶ (P.X j).obj s),
    (lift x y ≫ P.tX i j s) ≫ (fX (i + j) (Nat.add_pos_left hi j)).app s =
      lift (x ≫ (fX i hi).app s) (y ≫ (fX j hj).app s) ≫ P'.tX i j s
  tG : ∀ i j (hi : 0 < i) (hj : 0 < j) {T : C} (g : T ⟶ P.G i) (h : T ⟶ P.G j),
    (lift g h ≫ P.tG i j) ≫ fG (i + j) (Nat.add_pos_left hi j) = lift (g ≫ fG i hi) (h ≫ fG j hj) ≫ P'.tG i j
  sig : ∀ i j (hi : 0 < i) (hj : 0 < j) s {T : C} (x : T ⟶ (P.X i).obj s) (y : T ⟶ (P.X j).obj s),
    (lift x y ≫ P.sig i j s) ≫ fG (i + j) (Nat.add_pos_left hi j) =
      lift (x ≫ (fX i hi).app s) (y ≫ (fX j hj).app s) ≫ P'.sig i j s

variable {P P' : PosPermData C} (F : PosHom P P')

/-- The graded object maps, the identity in rank zero. -/
def PosHom.gfX : ∀ i, P.gX i ⟶ P'.gX i
  | 0 => 𝟙 _
  | n + 1 => F.fX (n + 1) (Nat.succ_pos n)

/-- The graded group maps, the identity in rank zero. -/
def PosHom.gfG : ∀ i, P.gG i ⟶ P'.gG i
  | 0 => 𝟙 _
  | n + 1 => F.fG (n + 1) (Nat.succ_pos n)

variable {T : C}

lemma PosHom.g_one (i : ℕ) : (1 : T ⟶ P.gG i) ≫ F.gfG i = 1 := by
  cases i with
  | zero => exact Category.comp_id _
  | succ n => exact F.fG_one (n + 1) (Nat.succ_pos n)

lemma PosHom.g_mul (i : ℕ) (g h : T ⟶ P.gG i) : (g * h) ≫ F.gfG i = (g ≫ F.gfG i) * (h ≫ F.gfG i) := by
  cases i with
  | zero => show (g * h) ≫ 𝟙 _ = (g ≫ 𝟙 _) * (h ≫ 𝟙 _); simp only [Category.comp_id]
  | succ n => exact F.fG_mul (n + 1) (Nat.succ_pos n) g h

lemma PosHom.gX_cast {a b : ℕ} (h : a = b) (s : SimplexCategoryᵒᵖ) :
    eqToHom (congrArg (fun k => (P.gX k).obj s) h) ≫ (F.gfX b).app s =
      (F.gfX a).app s ≫ eqToHom (congrArg (fun k => (P'.gX k).obj s) h) := by
  subst h; simp

lemma PosHom.gG_cast {a b : ℕ} (h : a = b) :
    eqToHom (congrArg P.gG h) ≫ F.gfG b = F.gfG a ≫ eqToHom (congrArg P'.gG h) := by
  subst h; simp

/-- The functor of graded permutative categories. -/
def PosHom.toHom : GradedPermCat.Hom P.toGraded P'.toGraded where
  fX := F.gfX
  fG := F.gfG
  fG_one i _ := F.g_one i
  fG_mul i _ g h := F.g_mul i g h
  pt i s := by
    cases i with
    | zero => exact Category.comp_id _
    | succ n => exact F.pt (n + 1) (Nat.succ_pos n) s
  act i s _ x g := by
    cases i with
    | zero =>
      show (lift x g ≫ fst _ _) ≫ 𝟙 _ = lift (x ≫ 𝟙 _) (g ≫ 𝟙 _) ≫ fst _ _
      simp
    | succ n => exact F.act (n + 1) (Nat.succ_pos n) s x g
  tX i j s _ x y := by
    match i, j with
    | 0, j =>
      show (lift x y ≫ snd _ _ ≫ eqToHom _) ≫ (F.gfX (0 + j)).app s =
        lift (x ≫ 𝟙 _) (y ≫ (F.gfX j).app s) ≫ snd _ _ ≫ eqToHom _
      rw [lift_snd_assoc, lift_snd_assoc]
      exact (Category.assoc _ _ _).trans ((congrArg (y ≫ ·) (F.gX_cast (Nat.zero_add j).symm s)).trans (Category.assoc _ _ _).symm)
    | n + 1, 0 =>
      show (lift x y ≫ fst _ _) ≫ (F.gfX (n + 1)).app s = lift (x ≫ (F.gfX (n + 1)).app s) (y ≫ 𝟙 _) ≫ fst _ _
      rw [lift_fst, lift_fst]
    | n + 1, m + 1 => exact F.tX (n + 1) (m + 1) (Nat.succ_pos n) (Nat.succ_pos m) s x y
  tG i j _ g h := by
    match i, j with
    | 0, j =>
      show (lift g h ≫ snd _ _ ≫ eqToHom _) ≫ F.gfG (0 + j) = lift (g ≫ 𝟙 _) (h ≫ F.gfG j) ≫ snd _ _ ≫ eqToHom _
      rw [lift_snd_assoc, lift_snd_assoc]
      exact (Category.assoc _ _ _).trans ((congrArg (h ≫ ·) (F.gG_cast (Nat.zero_add j).symm)).trans (Category.assoc _ _ _).symm)
    | n + 1, 0 =>
      show (lift g h ≫ fst _ _) ≫ F.gfG (n + 1) = lift (g ≫ F.gfG (n + 1)) (h ≫ 𝟙 _) ≫ fst _ _
      rw [lift_fst, lift_fst]
    | n + 1, m + 1 => exact F.tG (n + 1) (m + 1) (Nat.succ_pos n) (Nat.succ_pos m) g h
  sig i j s _ x y := by
    match i, j with
    | 0, j =>
      show (lift x y ≫ P.gsig 0 j s) ≫ F.gfG (0 + j) = lift (x ≫ 𝟙 _) (y ≫ (F.gfX j).app s) ≫ P'.gsig 0 j s
      exact (congrArg (· ≫ F.gfG _) (P.gsig_zero_left j s _)).trans ((F.g_one _).trans (P'.gsig_zero_left j s _).symm)
    | n + 1, 0 =>
      show (lift x y ≫ P.gsig (n + 1) 0 s) ≫ F.gfG (n + 1 + 0) =
        lift (x ≫ (F.gfX (n + 1)).app s) (y ≫ 𝟙 _) ≫ P'.gsig (n + 1) 0 s
      exact (congrArg (· ≫ F.gfG _) (P.gsig_zero_right (n + 1) s _)).trans ((F.g_one _).trans (P'.gsig_zero_right (n + 1) s _).symm)
    | n + 1, m + 1 => exact F.sig (n + 1) (m + 1) (Nat.succ_pos n) (Nat.succ_pos m) s x y

end PosPermData

end StableAdams.AlgebraicPermutativeCategories
