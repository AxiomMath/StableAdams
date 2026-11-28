module

public import StableAdams.AlgebraicGeometry.Analytification.ComplexPoints.Atlas
public import StableAdams.AlgebraicTopology.AdamsConjecture.GradedPermutative.ActionCategory.FixedRankPoints
import Mathlib.Tactic.Linter.Style
import StableAdams.AlgebraicTopology.AdamsConjecture.DiskModel.PointEvaluation.RankDecomposition
import StableAdams.AlgebraicGeometry.Limits.CoproductOnePointMaps
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Rank forms of the tensor and symmetry of test points, and the rank decomposition of complex arrow points

* **`tensMorW_rk`**: the tensor of rank arrows is the rank arrow of the fixed-rank tensor `tensMs`;
* **`symW_rk`**: the symmetry of rank objects is the rank arrow of `symMs` (`ιOO_symT`, `ιMM_tensM`);
* `exists_rankM`, `ptRankM`, `ptMz`: every complex point of the total arrow scheme `TM = ∐ Xⁿ_s ×_B Gₙ` is
  `rkM n z` for a unique `n` and `z : 𝟙 ⟶ Xⁿ_s × Gₙ` (`sigma_point_factor`), **`rkM_ptMz`**, and
  **`ptMz_eq`** (uniqueness).
-/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory
  StableAdams.AlgebraicPermutativeCategories StableAdams.AlgebraicPermutativeCategories.GradedPermCat

noncomputable section

namespace StableAdams.ArithmeticFractureSquare.Coherent

section Generic

variable {B : Scheme.{0}} {P : GradedPermCat (Over B)} {s : SimplexCategoryᵒᵖ} {T : Over B}

/-- **The tensor of rank arrows.** -/
theorem tensMorW_rk {i j : ℕ} (z : T ⟶ P.Ms s i) (z' : T ⟶ P.Ms s j) :
    tensMorW (rkM i z) (rkM j z') = rkM (i + j) (lift z z' ≫ P.tensMs s i j) := by
  apply Subtype.ext
  show pullback.lift (z.left ≫ P.ιM s i) (z'.left ≫ P.ιM s j) _ ≫ P.tensM s =
    (lift z z' ≫ P.tensMs s i j).left ≫ P.ιM s (i + j)
  have e : pullback.lift (z.left ≫ P.ιM s i) (z'.left ≫ P.ιM s j)
      ((rkM i z).2.trans (rkM j z').2.symm) = (lift z z').left ≫ P.ιMM s i j := by
    apply pullback.hom_ext
    · rw [sch_lift_fst, Category.assoc, ιMM_fst, Over.lift_left, sch_lift_fst_assoc]
    · rw [sch_lift_snd, Category.assoc, ιMM_snd, Over.lift_left, sch_lift_snd_assoc]
  rw [e, Category.assoc, ιMM_tensM, ← Category.assoc, Over.comp_left]
  rfl

/-- **The symmetry of rank objects.** -/
theorem symW_rk {i j : ℕ} (y : T ⟶ P.Xs s i) (y' : T ⟶ P.Xs s j) :
    symW (rkO i y) (rkO j y') = rkM (i + j) (lift y y' ≫ P.symMs s i j) := by
  apply Subtype.ext
  show pullback.lift (y.left ≫ P.ιO s i) (y'.left ≫ P.ιO s j) _ ≫ P.symT s =
    (lift y y' ≫ P.symMs s i j).left ≫ P.ιM s (i + j)
  have e : pullback.lift (y.left ≫ P.ιO s i) (y'.left ≫ P.ιO s j)
      ((rkO i y).2.trans (rkO j y').2.symm) = (lift y y').left ≫ P.ιOO s i j := by
    apply pullback.hom_ext
    · rw [sch_lift_fst, Category.assoc, ιOO_fst, Over.lift_left, sch_lift_fst_assoc]
    · rw [sch_lift_snd, Category.assoc, ιOO_snd, Over.lift_left, sch_lift_snd_assoc]
  rw [e, Category.assoc, ιOO_symT, ← Category.assoc, Over.comp_left]
  rfl

end Generic

variable {P : GradedPermCat (Over SpecC)} (s : SimplexCategoryᵒᵖ)

theorem exists_rankM (f : P.PtM s (𝟙_ (Over SpecC)).hom) :
    ∃ n, ∃ z : SpecC ⟶ (P.Ms s n).left, z ≫ P.ιM s n = f.1 :=
  sigma_point_factor (fun n => (P.Ms s n).left) f.1 specPt fun a => specC_eq a specPt

/-- The rank of a complex arrow point. -/
abbrev ptRankM (f : P.PtM s (𝟙_ (Over SpecC)).hom) : ℕ := (exists_rankM s f).choose

theorem ptMleft_spec (f : P.PtM s (𝟙_ (Over SpecC)).hom) :
    (exists_rankM s f).choose_spec.choose ≫ P.ιM s (ptRankM s f) = f.1 :=
  (exists_rankM s f).choose_spec.choose_spec

/-- The rank component of a complex arrow point, as a map over `ℂ`. -/
def ptMz (f : P.PtM s (𝟙_ (Over SpecC)).hom) : 𝟙_ (Over SpecC) ⟶ P.Ms s (ptRankM s f) :=
  Over.homMk (exists_rankM s f).choose_spec.choose (by
    have h2 := f.2
    rw [← ptMleft_spec s f, Category.assoc, ι_pM] at h2
    exact h2)

/-- **Every complex arrow point is a rank arrow.** -/
theorem rkM_ptMz (f : P.PtM s (𝟙_ (Over SpecC)).hom) : rkM (ptRankM s f) (ptMz s f) = f :=
  Subtype.ext (ptMleft_spec s f)

/-- **The rank decomposition of complex arrow points is unique.** -/
theorem ptMz_eq {r : ℕ} (z : 𝟙_ (Over SpecC) ⟶ P.Ms s r) :
    (⟨ptRankM s (rkM r z), ptMz s (rkM r z)⟩ : Σ n, 𝟙_ (Over SpecC) ⟶ P.Ms s n) = ⟨r, z⟩ := by
  have h : (ptMz s (rkM r z)).left ≫ P.ιM s (ptRankM s (rkM r z)) = z.left ≫ P.ιM s r :=
    ptMleft_spec s (rkM r z)
  have hr : ptRankM s (rkM r z) = r :=
    sigma_point_index_unique (fun n => (P.Ms s n).left) _ _ h specPt
  revert h
  generalize ptMz s (rkM r z) = w
  generalize ptRankM s (rkM r z) = k at hr w ⊢
  subst hr
  intro h
  have hw : w = z := Over.OverMorphism.ext (sigma_point_lift_unique (fun n => (P.Ms s n).left) _ _ h)
  subst hw
  rfl

end StableAdams.ArithmeticFractureSquare.Coherent
