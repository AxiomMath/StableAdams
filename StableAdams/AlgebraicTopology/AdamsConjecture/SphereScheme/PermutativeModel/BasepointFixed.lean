module

public import StableAdams.AlgebraicTopology.AdamsConjecture.GradedPermutative.RigidSection.Subcategory
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.Linter.Style
import Mathlib.Tactic.TypeStar
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The sphere models fix their basepoints

Each group
of the three sphere systems `(Dʲ, GLⱼ)`, `(Eʲ, Nⱼ)`, `(Sʲ, Nⱼ)` fixes the basepoint of its sphere
model. Thus the rigid subcategories of their fixed-index models are full subcategories with label
group `K_I`. The scheme-level inputs are the basepoint-summand laws of the cone and wreath actions.
-/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj

namespace StableAdams.AlgebraicPermutativeCategories

open SplitSimplicial

namespace PosPermData

variable {C : Type*} [Category C] [CartesianMonoidalCategory C] [BraidedCategory C] (P : PosPermData C)

omit [BraidedCategory C] in
/-- Positive-rank basepoint fixedness gives basepoint fixedness of the graded category. -/
lemma basepointFixed_toGraded
    (h : ∀ i s {T : C} (g : T ⟶ P.G (i + 1)), lift (toUnit T ≫ P.pt (i + 1) s) g ≫ (P.act (i + 1) s).act =
      toUnit T ≫ P.pt (i + 1) s) :
    ∀ i s {T : C} (g : T ⟶ P.toGraded.G i),
      lift (toUnit T ≫ P.toGraded.pt i s) g ≫ (P.toGraded.act i s).act = toUnit T ≫ P.toGraded.pt i s
  | 0, _, _, _ => lift_fst _ _
  | i + 1, s, _, g => h i s g

end PosPermData

section models

variable (B : Scheme.{0})

lemma DModel.act_pt (n : ℕ) (s : SimplexCategoryᵒᵖ) {T : Over B} (g : T ⟶ GLn B n) :
    lift (toUnit T ≫ DModel.pt B n s) g ≫ (DModel.act B n s).act = toUnit T ≫ DModel.pt B n s := by
  ext1
  have e : (toUnit T ≫ DModel.pt B n s).left = T.hom ≫ coprod.inl := by
    rw [Over.comp_left, Over.toUnit_left]; rfl
  rw [DModel.act_left]
  exact (congrArg (· ≫ DModel.actDO B n s) (liftEq e rfl _)).trans
    ((actD_base B n s.unop T.hom g.left (Over.w g).symm).trans e.symm)

lemma NModel.actPos_pt {K : SplitSimplicial B} (A : SplitAct K (glE B 1) (glM B 1) glE_str glM_str) (m : ℕ)
    (s : SimplexCategoryᵒᵖ) {T : Over B} (g : T ⟶ NOver B (m + 1)) :
    lift (toUnit T ≫ NModel.ptPos K m s) g ≫ (NModel.actPos A m s).act = toUnit T ≫ NModel.ptPos K m s := by
  ext1
  rw [NModel.actPos_left]
  have e' := NModel.toUnit_ptPos_left (K := K) (T := T) m s
  have e : pullback.lift (T.hom ≫ coprod.inl) g.left
      (by rw [Category.assoc, inl_splitStr, Category.comp_id]; exact (Over.w g).symm) =
      pullback.lift (f := coprod.inl ≫ splitStr ((K.smashPow m).p s.unop)) (g := NStr B (m + 1)) T.hom g.left
        (by rw [inl_splitStr, Category.comp_id]; exact (Over.w g).symm) ≫
        pbL₁ (splitStr ((K.smashPow m).p s.unop)) (NStr B (m + 1)) := by
    apply pullback.hom_ext
    · rw [pullback.lift_fst, Category.assoc, pbL₁_fst, pullback.lift_fst_assoc]
    · rw [pullback.lift_snd, Category.assoc, pbL₁_snd, pullback.lift_snd]
  refine (congrArg (· ≫ NModel.actO A m s) (liftEq e' rfl _)).trans ?_
  show pullback.lift (T.hom ≫ coprod.inl) g.left _ ≫ NActPow A m s.unop = _
  rw [e, Category.assoc, NActPow_base, pbTr_fst_assoc, pullback.lift_fst_assoc, e']

end models

namespace GradedPermCat

/-- The `(Dʲ, GLⱼ)` system fixes its
basepoints. -/
theorem basepointFixed_DGL (B : Scheme.{0}) : (sphereDGL B).toGradedPermCat.BasepointFixed :=
  fun i s T g => (DModel.posData B).basepointFixed_toGraded (fun i s T g => DModel.act_pt B (i + 1) s g) i s g

/-- The `(Sʲ, Nⱼ)` system fixes its
basepoints. -/
theorem basepointFixed_SN (B : Scheme.{0}) : (sphereSN B).toGradedPermCat.BasepointFixed :=
  fun i s T g => (NModel.posData (sphereSplitS B) (SAct B)).basepointFixed_toGraded
    (fun i s T g => NModel.actPos_pt B (SAct B) i s g) i s g

/-- The `(Eʲ, Nⱼ)` system fixes its
basepoints. -/
theorem basepointFixed_EN (B : Scheme.{0}) : (sphereEN B).toGradedPermCat.BasepointFixed :=
  fun i s T g => (NModel.posData (sphereSplitD B 1) (DAct1 B)).basepointFixed_toGraded
    (fun i s T g => NModel.actPos_pt B (DAct1 B) i s g) i s g

end GradedPermCat

end StableAdams.AlgebraicPermutativeCategories
