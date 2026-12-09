module

public import StableAdams.AlgebraicTopology.AdamsConjecture.SphereScheme.Action.ConeAction
import Mathlib.Tactic.Lemma
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Points of `D^n` described by a label and a coordinate vector

A point of the
`s`-simplices of `D^n` is described by a label `c : [s] ⟶ [1]` and a coordinate vector in `A_n`
(which lies in `U_n` unless the label is constantly one). The coordinate action of `G_n` scales the
vector and fixes the label; the cone product takes the minimum of the labels and concatenates the
vectors.
-/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite Simplicial MonoidalCategory
  CartesianMonoidalCategory MonObj

namespace StableAdams.AlgebraicPermutativeCategories

variable {B : Scheme.{0}} {T : Scheme.{0}} {n i j : ℕ} {s : SimplexCategory}

/-- Coordinates of the row action: `cd (x g) = cd x · g`. -/
lemma cd_actA (V : T ⟶ AffA B n) (g : T ⟶ (GLn B n).left) (h : V ≫ pA B n = g ≫ glStr B n) :
    cd (pullback.lift V g h ≫ actA B n) =
      Matrix.vecMul (cd V) (glEquiv (Over.mk (V ≫ pA B n)) (Over.homMk g h.symm)).1 :=
  glAct_points (T := Over.mk (V ≫ pA B n)) (Over.homMk V rfl) (Over.homMk g h.symm)

/-- `y` is the point of `D^n_s` with label `c` and coordinate vector `V`. -/
def PtD (n : ℕ) (s : SimplexCategory) (c : s ⟶ ⦋1⦌) (V : T ⟶ AffA B n) (y : T ⟶ DTarget B n s) :
    Prop :=
  (IsConst1 c ∧ y = KA n s V) ∨ ∃ X : T ⟶ AffU B n, X ≫ (puncturedOpens B n).ι = V ∧ y = KU n c X

lemma PtD.unique {c : s ⟶ ⦋1⦌} {V : T ⟶ AffA B n} {y y' : T ⟶ DTarget B n s}
    (h : PtD n s c V y) (h' : PtD n s c V y') : y = y' := by
  have key : ∀ {y y' : T ⟶ DTarget B n s}, IsConst1 c → y = KA n s V → PtD n s c V y' → y = y' := by
    intro y y' h1 hy h'
    rcases h' with ⟨_, rfl⟩ | ⟨X, hX, rfl⟩
    · exact hy
    · rw [hy, KU, lab_const1 n h1, ← hX]; simp only [KA, Category.assoc]
  rcases h with ⟨h1, hy⟩ | ⟨X, hX, rfl⟩
  · exact key h1 hy h'
  · rcases h' with ⟨h1, hy'⟩ | ⟨X', hX', rfl⟩
    · exact (key h1 hy' (Or.inr ⟨X, hX, rfl⟩)).symm
    · have : X = X' := (cancel_mono (puncturedOpens B n).ι).1 (hX.trans hX'.symm)
      rw [this]

lemma PtD.str {c : s ⟶ ⦋1⦌} {V : T ⟶ AffA B n} {y : T ⟶ DTarget B n s} (h : PtD n s c V y) :
    y ≫ splitStr (σD B n s) = V ≫ pA B n := by
  rcases h with ⟨_, rfl⟩ | ⟨X, rfl, rfl⟩
  · exact KA_str n V
  · rw [KU_str, Category.assoc]

lemma PtD.comp {c : s ⟶ ⦋1⦌} {V : T ⟶ AffA B n} {y : T ⟶ DTarget B n s} (h : PtD n s c V y)
    {P : Scheme.{0}} (q : P ⟶ T) : PtD n s c (q ≫ V) (q ≫ y) := by
  rcases h with ⟨h1, rfl⟩ | ⟨X, rfl, rfl⟩
  · exact Or.inl ⟨h1, by simp only [KA, Category.assoc]⟩
  · exact Or.inr ⟨q ≫ X, Category.assoc _ _ _, by simp only [KU, Category.assoc]⟩

/-- The coordinate action of `G_n` scales the vector and fixes the label. -/
lemma PtD.act {c : s ⟶ ⦋1⦌} {V : T ⟶ AffA B n} {y : T ⟶ DTarget B n s} (h : PtD n s c V y)
    (g : T ⟶ (GLn B n).left) (hg : V ≫ pA B n = g ≫ glStr B n) :
    PtD n s c (pullback.lift V g hg ≫ actA B n)
      (pullback.lift y g (by rw [h.str, hg]) ≫ actD B n s) := by
  rcases h with ⟨h1, rfl⟩ | ⟨X, rfl, rfl⟩
  · exact Or.inl ⟨h1, actD_KA V g hg⟩
  · refine Or.inr ⟨pullback.lift X g (by rw [← hg, Category.assoc]) ≫ actU B n, ?_,
      actD_KU c X g _⟩
    rw [Category.assoc, actU_ι, lift_pbMap_assoc]
    exact congrArg (· ≫ actA B n) (liftEq rfl (Category.comp_id _) _)

/-- The cone product takes the minimum of the labels and concatenates the vectors. -/
lemma PtD.prod {b c : s ⟶ ⦋1⦌} {V : T ⟶ AffA B i} {W : T ⟶ AffA B j} {y : T ⟶ DTarget B i s}
    {z : T ⟶ DTarget B j s} (hy : PtD i s b V y) (hz : PtD j s c W z)
    (hyz : y ≫ splitStr (σD B i s) = z ≫ splitStr (σD B j s)) :
    PtD (i + j) s (labelMin b c)
      (pullback.lift V W (by rw [← hy.str, ← hz.str, hyz]) ≫ concatHom B i j)
      (pullback.lift y z hyz ≫ smashQ (σD B i s) (σD B j s) ≫ coneProdApp s) := by
  have hVW : V ≫ pA B i = W ≫ pA B j := by rw [← hy.str, ← hz.str, hyz]
  rcases hy with ⟨hb, rfl⟩ | ⟨X, rfl, rfl⟩
  · rcases hz with ⟨hc, rfl⟩ | ⟨Y, rfl, rfl⟩
    · refine Or.inl ⟨?_, tauK_AA V W hVW⟩
      rw [labelMin_one_left hb]; exact hc
    · refine Or.inr ⟨pullback.lift V Y (by rw [hVW, Category.assoc]) ≫ concatAU B i j, ?_, ?_⟩
      · rw [Category.assoc, concatAU_ι, jAU, lift_pbMap_assoc]
        exact congrArg (· ≫ concatHom B i j) (liftEq (Category.comp_id _) rfl _)
      · rw [tauK_AU V c Y (by rw [hVW, Category.assoc]), labelMin_one_left hb]
  · rcases hz with ⟨hc, rfl⟩ | ⟨Y, rfl, rfl⟩
    · refine Or.inr ⟨pullback.lift X W (by rw [← hVW, Category.assoc]) ≫ concatUA B i j, ?_, ?_⟩
      · rw [Category.assoc, concatUA_ι, jUA, lift_pbMap_assoc]
        exact congrArg (· ≫ concatHom B i j) (liftEq rfl (Category.comp_id _) _)
      · rw [tauK_UA b X W _, labelMin_one_right hc]
    · refine Or.inr ⟨pullback.lift X Y (by simpa only [Category.assoc] using hVW) ≫
        concatUU B i j, ?_, tauK_UU b c X Y _⟩
      rw [Category.assoc, concatUU_ι, jUU, lift_pbMap_assoc]

end StableAdams.AlgebraicPermutativeCategories
