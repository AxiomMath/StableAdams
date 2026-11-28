module

public import StableAdams.AlgebraicTopology.AdamsConjecture.GradedPermutative.Basic
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.Linter.Style
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Symmetry labels constant on grades and the label category

Under this condition the groups `G_i` with their tensor and the constant symmetries form the
label category `Lab P`, a graded permutative category whose objects are all terminal, and the
canonical functor `P ⟶ Lab P` (all object maps to the point, identity on groups) is a functor of
graded permutative categories. Pushing May data along it forgets the singleton objects while
keeping all labels: this is how the comparison labels of the May maps are seen to be independent
of the singleton objects.
-/

universe v u

open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj
  Opposite

namespace StableAdams.AlgebraicPermutativeCategories

variable {C : Type u} [Category.{v} C] [CartesianMonoidalCategory C]

/-- Symmetry labels constant on grades: `σ(x, y) = s_{i,j}` for fixed sections `s_{i,j}`. -/
structure ConstSymm (P : GradedPermCat C) where
  /-- the constant symmetry labels -/
  s : ∀ i j, 𝟙_ C ⟶ P.G (i + j)
  sig_eq : ∀ i j sd {T : C} (w : T ⟶ (P.X i).obj sd ⊗ (P.X j).obj sd), w ≫ P.sig i j sd = toUnit T ≫ s i j

namespace GradedPermCat

variable (P : GradedPermCat C) (h : ConstSymm P)

/-- The constant simplicial point. -/
noncomputable abbrev ptSO : SimplicialObject C := (Functor.const SimplexCategoryᵒᵖ).obj (𝟙_ C)

/-- The trivial action on the point. -/
noncomputable def ptAct (G : C) [GrpObj G] : InternalRightAct (𝟙_ C) G where
  act := toUnit _
  act_one _ := toUnit_unique _ _
  act_mul _ _ _ := toUnit_unique _ _

/-- The label category: terminal objects in every grade, the same groups, tensor and units, and the
constant symmetry labels. -/
noncomputable abbrev Lab : GradedPermCat C where
  X _ := ptSO
  G := P.G
  grp := P.grp
  pt _ _ := 𝟙 _
  pt_natural _ _ _ _ := toUnit_unique _ _
  X_zero _ := isTerminalTensorUnit
  G_zero := P.G_zero
  act i _ := ptAct (P.G i)
  act_natural _ _ _ _ _ _ _ := toUnit_unique _ _
  tX _ _ _ := toUnit _
  tX_natural _ _ _ _ _ _ _ _ := toUnit_unique _ _
  tG := P.tG
  tG_one := P.tG_one
  tG_mul := P.tG_mul
  tX_act _ _ _ _ _ _ _ _ := toUnit_unique _ _
  collapse_left _ _ _ _ _ _ _ := toUnit_unique _ _
  collapse_right _ _ _ _ _ _ _ := toUnit_unique _ _
  tX_unit_left _ _ _ _ _ := toUnit_unique _ _
  tX_unit_right _ _ _ _ _ := toUnit_unique _ _
  tG_unit_left := P.tG_unit_left
  tG_unit_right := P.tG_unit_right
  tX_assoc _ _ _ _ _ _ _ _ := toUnit_unique _ _
  tG_assoc := P.tG_assoc
  sig i j _ := toUnit _ ≫ h.s i j
  sig_natural_simp _ _ _ _ _ _ _ _ := by simp only [comp_toUnit_assoc]
  sig_tgt _ _ _ _ _ _ := toUnit_unique _ _
  sig_natural i j sd T x y g hh := by
    have := P.sig_natural i j sd (toUnit T ≫ P.pt i sd) (toUnit T ≫ P.pt j sd) g hh
    rw [h.sig_eq, h.sig_eq] at this
    simpa only [comp_toUnit_assoc] using this
  sig_unit_left j sd T _ _ := by
    have := P.sig_unit_left j sd (toUnit T ≫ P.pt 0 sd) (toUnit T ≫ P.pt j sd)
    rw [h.sig_eq] at this
    simpa only [comp_toUnit_assoc] using this
  sig_unit_right i sd T _ _ := by
    have := P.sig_unit_right i sd (toUnit T ≫ P.pt i sd) (toUnit T ≫ P.pt 0 sd)
    rw [h.sig_eq] at this
    simpa only [comp_toUnit_assoc] using this
  sig_sig i j sd T _ _ := by
    have := P.sig_sig i j sd (toUnit T ≫ P.pt i sd) (toUnit T ≫ P.pt j sd)
    rw [h.sig_eq, ← Category.assoc, h.sig_eq] at this
    simpa only [comp_toUnit_assoc, Category.assoc] using this
  hexagon i j k sd T _ _ _ := by
    have := P.hexagon i j k sd (toUnit T ≫ P.pt i sd) (toUnit T ≫ P.pt j sd) (toUnit T ≫ P.pt k sd)
    rw [← Category.assoc, h.sig_eq, h.sig_eq, h.sig_eq] at this
    simpa only [comp_toUnit_assoc, Category.assoc] using this

/-- The canonical functor `P ⟶ Lab P`: objects to the point, identity on groups. -/
noncomputable def toLab : GradedPermCat.Hom P (P.Lab h) where
  fX _ := { app := fun _ => toUnit _, naturality := fun _ _ _ => toUnit_unique _ _ }
  fG _ := 𝟙 _
  fG_one _ _ := Category.comp_id _
  fG_mul _ _ _ _ := by erw [Category.comp_id, Category.comp_id, Category.comp_id]
  pt _ _ := toUnit_unique _ _
  act _ _ _ _ _ := toUnit_unique _ _
  tX _ _ _ _ _ _ := toUnit_unique _ _
  tG _ _ _ _ _ := by erw [Category.comp_id, Category.comp_id, Category.comp_id]
  sig i j sd T x y := by
    erw [Category.comp_id, h.sig_eq]
    show _ = lift _ _ ≫ toUnit _ ≫ h.s i j
    rw [comp_toUnit_assoc]

lemma toLab_fG (i : ℕ) : (P.toLab h).fG i = 𝟙 _ := rfl

end GradedPermCat

end StableAdams.AlgebraicPermutativeCategories
