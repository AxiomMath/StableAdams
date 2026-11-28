module

public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Defs
public import Mathlib.CategoryTheory.Monoidal.Braided.Basic
public import Mathlib.CategoryTheory.Monoidal.Closed.Basic
public import Mathlib.Combinatorics.Quiver.ReflQuiver
import Mathlib.CategoryTheory.Monoidal.Closed.Braided
import Mathlib.Tactic.TypeStar
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory Limits Opposite MonoidalCategory MonoidalClosed
noncomputable section
namespace StableAdams.IntervalObjectMappingCone
variable {C : Type*} [Category C] [MonoidalCategory C] [BraidedCategory C]
  [MonoidalClosed C]

theorem internal_pushout {A B D E : C} {f : A ⟶ B} {g : A ⟶ D}
    {i : B ⟶ E} {j : D ⟶ E} (h : IsPushout f g i j) (Z : C) :
    IsPullback ((pre i).app Z) ((pre j).app Z) ((pre f).app Z) ((pre g).app Z) :=
  (h.op.map (internalHom.flip.obj Z)).flip

omit [BraidedCategory C] in
@[simp] theorem pre_comp {A B D : C} (f : A ⟶ B) (g : B ⟶ D) (Z : C) :
    (pre (f ≫ g)).app Z = (pre g).app Z ≫ (pre f).app Z := by
  exact (internalHom.flip.obj Z).map_comp g.op f.op

end StableAdams.IntervalObjectMappingCone
