module

public import StableAdams.AlgebraicTopology.AdamsConjecture.GradedPermutative.BaseChange.Hom
public import StableAdams.AlgebraicTopology.AdamsConjecture.GradedPermutative.PositiveRank
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.Linter.Style
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Maps over a change of base from positive-rank data

A family of maps over `b : B' ⟶ B` of the positive-rank data, compatible in
positive ranks with the simplicial operators, basepoints, group laws, actions, tensors and symmetry
lifts, extends to a map `BCHom b` of the graded permutative categories with the literal rank-zero
convention: in rank zero the maps are the unique maps to the terminal objects `X⁰ = G_0 = B`,
whose underlying scheme map is `b`.
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj
  AlgebraicGeometry

namespace StableAdams.AlgebraicPermutativeCategories

namespace PosPermData

variable {B B' : Scheme.{0}} (b : B' ⟶ B)

/-- A map of positive-rank data over the change of base `b` (rank-zero entries are ignored). -/
structure PosBC (P' : PosPermData (Over B')) (P : PosPermData (Over B)) where
  φX : ∀ i, 0 < i → ∀ s, (Over.map b).obj ((P'.X i).obj s) ⟶ (P.X i).obj s
  φX_nat : ∀ i (hi : 0 < i) {s s' : SimplexCategoryᵒᵖ} (α : s ⟶ s'),
    (Over.map b).map ((P'.X i).map α) ≫ φX i hi s' = φX i hi s ≫ (P.X i).map α
  φG : ∀ i, 0 < i → ((Over.map b).obj (P'.G i) ⟶ P.G i)
  one : ∀ i (hi : 0 < i) {T : Over B'}, (Over.map b).map (1 : T ⟶ P'.G i) ≫ φG i hi = 1
  mul : ∀ i (hi : 0 < i) {T : Over B'} (g h : T ⟶ P'.G i),
    (Over.map b).map (g * h) ≫ φG i hi = ((Over.map b).map g ≫ φG i hi) * ((Over.map b).map h ≫ φG i hi)
  pt : ∀ i (hi : 0 < i) s {T : Over B'},
    (Over.map b).map (toUnit T ≫ P'.pt i s) ≫ φX i hi s = toUnit _ ≫ P.pt i s
  act : ∀ i (hi : 0 < i) s {T : Over B'} (x : T ⟶ (P'.X i).obj s) (g : T ⟶ P'.G i),
    (Over.map b).map (lift x g ≫ (P'.act i s).act) ≫ φX i hi s =
      lift ((Over.map b).map x ≫ φX i hi s) ((Over.map b).map g ≫ φG i hi) ≫ (P.act i s).act
  tX : ∀ i j (hi : 0 < i) (hj : 0 < j) s {T : Over B'} (x : T ⟶ (P'.X i).obj s)
    (y : T ⟶ (P'.X j).obj s),
    (Over.map b).map (lift x y ≫ P'.tX i j s) ≫ φX (i + j) (Nat.add_pos_left hi j) s =
      lift ((Over.map b).map x ≫ φX i hi s) ((Over.map b).map y ≫ φX j hj s) ≫ P.tX i j s
  tG : ∀ i j (hi : 0 < i) (hj : 0 < j) {T : Over B'} (g : T ⟶ P'.G i) (h : T ⟶ P'.G j),
    (Over.map b).map (lift g h ≫ P'.tG i j) ≫ φG (i + j) (Nat.add_pos_left hi j) =
      lift ((Over.map b).map g ≫ φG i hi) ((Over.map b).map h ≫ φG j hj) ≫ P.tG i j
  sig : ∀ i j (hi : 0 < i) (hj : 0 < j) s {T : Over B'} (x : T ⟶ (P'.X i).obj s)
    (y : T ⟶ (P'.X j).obj s),
    (Over.map b).map (lift x y ≫ P'.sig i j s) ≫ φG (i + j) (Nat.add_pos_left hi j) =
      lift ((Over.map b).map x ≫ φX i hi s) ((Over.map b).map y ≫ φX j hj s) ≫ P.sig i j s

variable {b} {P' : PosPermData (Over B')} {P : PosPermData (Over B)} (F : PosBC b P' P)

/-- The graded object maps; the map to the terminal object in rank zero. -/
noncomputable def PosBC.gφX : ∀ i s, (Over.map b).obj ((P'.gX i).obj s) ⟶ (P.gX i).obj s
  | 0, _ => toUnit _
  | n + 1, s => F.φX (n + 1) (Nat.succ_pos n) s

/-- The graded group maps; the map to the terminal object in rank zero. -/
noncomputable def PosBC.gφG : ∀ i, (Over.map b).obj (P'.gG i) ⟶ P.gG i
  | 0 => toUnit _
  | n + 1 => F.φG (n + 1) (Nat.succ_pos n)

lemma PosBC.gφX_cast {a a' : ℕ} (h : a = a') (s : SimplexCategoryᵒᵖ) :
    (Over.map b).map (eqToHom (congrArg (fun k => (P'.gX k).obj s) h)) ≫ F.gφX a' s =
      F.gφX a s ≫ eqToHom (congrArg (fun k => (P.gX k).obj s) h) := by
  subst h; simp

lemma PosBC.gφG_cast {a a' : ℕ} (h : a = a') :
    (Over.map b).map (eqToHom (congrArg P'.gG h)) ≫ F.gφG a' = F.gφG a ≫ eqToHom (congrArg P.gG h) := by
  subst h; simp

lemma PosBC.g_one (i : ℕ) {T : Over B'} : (Over.map b).map (1 : T ⟶ P'.gG i) ≫ F.gφG i = 1 := by
  cases i with
  | zero => exact P.toGraded.G_zero.hom_ext _ _
  | succ n => exact F.one (n + 1) (Nat.succ_pos n)

/-- The map of graded permutative categories over `b`. -/
noncomputable def PosBC.toBCHom : GradedPermCat.BCHom b P'.toGraded P.toGraded where
  φX := F.gφX
  φX_nat i s s' α := by
    cases i with
    | zero => exact (P.toGraded.X_zero s').hom_ext _ _
    | succ n => exact F.φX_nat (n + 1) (Nat.succ_pos n) α
  φG := F.gφG
  one i _ := F.g_one i
  mul i _ g h := by
    cases i with
    | zero => exact P.toGraded.G_zero.hom_ext _ _
    | succ n => exact F.mul (n + 1) (Nat.succ_pos n) g h
  pt i s _ := by
    cases i with
    | zero => exact (P.toGraded.X_zero s).hom_ext _ _
    | succ n => exact F.pt (n + 1) (Nat.succ_pos n) s
  act i s _ x g := by
    cases i with
    | zero => exact (P.toGraded.X_zero s).hom_ext _ _
    | succ n => exact F.act (n + 1) (Nat.succ_pos n) s x g
  tX i j s _ x y := by
    match i, j with
    | 0, j =>
      show (Over.map b).map (lift x y ≫ snd _ _ ≫ eqToHom _) ≫ F.gφX (0 + j) s =
        lift ((Over.map b).map x ≫ F.gφX 0 s) ((Over.map b).map y ≫ F.gφX j s) ≫ snd _ _ ≫ eqToHom _
      rw [lift_snd_assoc, lift_snd_assoc, Functor.map_comp]
      exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (F.gφX_cast (Nat.zero_add j).symm s)).trans
        (Category.assoc _ _ _).symm)
    | n + 1, 0 =>
      show (Over.map b).map (lift x y ≫ fst _ _) ≫ F.gφX (n + 1) s =
        lift ((Over.map b).map x ≫ F.gφX (n + 1) s) ((Over.map b).map y ≫ F.gφX 0 s) ≫ fst _ _
      rw [lift_fst, lift_fst]
    | n + 1, m + 1 => exact F.tX (n + 1) (m + 1) (Nat.succ_pos n) (Nat.succ_pos m) s x y
  tG i j _ g h := by
    match i, j with
    | 0, j =>
      show (Over.map b).map (lift g h ≫ snd _ _ ≫ eqToHom _) ≫ F.gφG (0 + j) =
        lift ((Over.map b).map g ≫ F.gφG 0) ((Over.map b).map h ≫ F.gφG j) ≫ snd _ _ ≫ eqToHom _
      rw [lift_snd_assoc, lift_snd_assoc, Functor.map_comp]
      exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (F.gφG_cast (Nat.zero_add j).symm)).trans
        (Category.assoc _ _ _).symm)
    | n + 1, 0 =>
      show (Over.map b).map (lift g h ≫ fst _ _) ≫ F.gφG (n + 1) =
        lift ((Over.map b).map g ≫ F.gφG (n + 1)) ((Over.map b).map h ≫ F.gφG 0) ≫ fst _ _
      rw [lift_fst, lift_fst]
    | n + 1, m + 1 => exact F.tG (n + 1) (m + 1) (Nat.succ_pos n) (Nat.succ_pos m) g h
  sig i j s _ x y := by
    match i, j with
    | 0, j =>
      show (Over.map b).map (lift x y ≫ P'.gsig 0 j s) ≫ F.gφG (0 + j) =
        lift ((Over.map b).map x ≫ F.gφX 0 s) ((Over.map b).map y ≫ F.gφX j s) ≫ P.gsig 0 j s
      exact (congrArg (fun w => (Over.map b).map w ≫ F.gφG (0 + j)) (P'.gsig_zero_left j s _)).trans
        ((F.g_one _).trans (P.gsig_zero_left j s _).symm)
    | n + 1, 0 =>
      show (Over.map b).map (lift x y ≫ P'.gsig (n + 1) 0 s) ≫ F.gφG (n + 1 + 0) =
        lift ((Over.map b).map x ≫ F.gφX (n + 1) s) ((Over.map b).map y ≫ F.gφX 0 s) ≫
          P.gsig (n + 1) 0 s
      exact (congrArg (fun w => (Over.map b).map w ≫ F.gφG (n + 1 + 0))
        (P'.gsig_zero_right (n + 1) s _)).trans ((F.g_one _).trans (P.gsig_zero_right (n + 1) s _).symm)
    | n + 1, m + 1 => exact F.sig (n + 1) (m + 1) (Nat.succ_pos n) (Nat.succ_pos m) s x y

lemma PosBC.toBCHom_φX_succ (n : ℕ) (s : SimplexCategoryᵒᵖ) :
    F.toBCHom.φX (n + 1) s = F.φX (n + 1) (Nat.succ_pos n) s := rfl

lemma PosBC.toBCHom_φG_succ (n : ℕ) : F.toBCHom.φG (n + 1) = F.φG (n + 1) (Nat.succ_pos n) := rfl

/-- In rank zero the underlying scheme map is `b`. -/
lemma PosBC.toBCHom_φX_zero_left (s : SimplexCategoryᵒᵖ) : (F.toBCHom.φX 0 s).left = b :=
  Category.id_comp b

/-- In rank zero the underlying scheme map is `b`. -/
lemma PosBC.toBCHom_φG_zero_left : (F.toBCHom.φG 0).left = b := Category.id_comp b

/-- In rank zero both sides are the bases, so the square is a pullback square. -/
lemma PosBC.isPullback_φX_zero (s : SimplexCategoryᵒᵖ) :
    IsPullback (F.toBCHom.φX 0 s).left ((P'.toGraded.X 0).obj s).hom ((P.toGraded.X 0).obj s).hom b := by
  rw [F.toBCHom_φX_zero_left]
  change IsPullback b (𝟙 B') (𝟙 B) b
  exact IsPullback.of_vert_isIso ⟨(Category.comp_id b).trans (Category.id_comp b).symm⟩

/-- In rank zero both sides are the bases, so the square is a pullback square. -/
lemma PosBC.isPullback_φG_zero :
    IsPullback (F.toBCHom.φG 0).left (P'.toGraded.G 0).hom (P.toGraded.G 0).hom b := by
  rw [F.toBCHom_φG_zero_left]
  change IsPullback b (𝟙 B') (𝟙 B) b
  exact IsPullback.of_vert_isIso ⟨(Category.comp_id b).trans (Category.id_comp b).symm⟩

end PosPermData

end StableAdams.AlgebraicPermutativeCategories
