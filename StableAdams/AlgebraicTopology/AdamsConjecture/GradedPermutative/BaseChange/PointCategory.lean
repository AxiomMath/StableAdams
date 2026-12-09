module

public import StableAdams.AlgebraicTopology.AdamsConjecture.GradedPermutative.BaseChange.ActionCategory
public import StableAdams.AlgebraicTopology.AdamsConjecture.GradedPermutative.ActionCategory.PointCategory
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.Linter.Style
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Maps over a change of base on categories of points
-/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory

namespace StableAdams.AlgebraicPermutativeCategories

namespace GradedPermCat

variable {B B' : Scheme.{0}} {b : B' ⟶ B} {P' : GradedPermCat (Over B')} {P : GradedPermCat (Over B)}
  (β : BCHom b P' P) {s : SimplexCategoryᵒᵖ} {W : Scheme.{0}} {t : W ⟶ B'}

/-- Base change on object points. -/
noncomputable abbrev bcO (x : P'.PtO s t) : P.PtO s (t ≫ b) :=
  ⟨x.1 ≫ TOb β s, by rw [Category.assoc, TOb_pO, ← Category.assoc, x.2]⟩

/-- Base change on arrow points. -/
noncomputable abbrev bcM (f : P'.PtM s t) : P.PtM s (t ≫ b) :=
  ⟨f.1 ≫ TMb β s, by rw [Category.assoc, TMb_pM, ← Category.assoc, f.2]⟩

lemma bc_src (f : P'.PtM s t) : srcW (bcM β f) = bcO β (srcW f) := Subtype.ext (by
  show (f.1 ≫ TMb β s) ≫ P.srcT s = (f.1 ≫ P'.srcT s) ≫ TOb β s
  rw [Category.assoc, Category.assoc, srcT_b])

lemma bc_tgt (f : P'.PtM s t) : tgtW (bcM β f) = bcO β (tgtW f) := Subtype.ext (by
  show (f.1 ≫ TMb β s) ≫ P.tgtT s = (f.1 ≫ P'.tgtT s) ≫ TOb β s
  rw [Category.assoc, Category.assoc, tgtT_b])

lemma bc_ident (a : P'.PtO s t) : bcM β (identW a) = identW (bcO β a) := Subtype.ext (by
  show (a.1 ≫ P'.identT s) ≫ TMb β s = (a.1 ≫ TOb β s) ≫ P.identT s
  rw [Category.assoc, Category.assoc, identT_b])

lemma bc_comp (f g : P'.PtM s t) (h : tgtW f = srcW g) :
    bcM β (compW f g h) = compW (bcM β f) (bcM β g) (by rw [bc_tgt, h, bc_src]) := by
  apply Subtype.ext
  show (pullback.lift f.1 g.1 (condW h) ≫ P'.compT s) ≫ TMb β s =
    pullback.lift (f.1 ≫ TMb β s) (g.1 ≫ TMb β s) _ ≫ P.compT s
  have e : pullback.lift (f.1 ≫ TMb β s) (g.1 ≫ TMb β s)
      (condW (by rw [bc_tgt, h, bc_src] : tgtW (bcM β f) = srcW (bcM β g))) =
      pullback.lift f.1 g.1 (condW h) ≫ Cb β s := by
    apply pullback.hom_ext <;> simp
  rw [e, Category.assoc, Category.assoc, compT_b]

lemma bc_unit : bcO β (unitW P' s t) = unitW P s (t ≫ b) := Subtype.ext (by
  show (t ≫ P'.unitT s) ≫ TOb β s = (t ≫ b) ≫ P.unitT s
  rw [Category.assoc, unitT_b, Category.assoc])

lemma bc_tensO (a c : P'.PtO s t) : bcO β (tensObW a c) = tensObW (bcO β a) (bcO β c) := by
  apply Subtype.ext
  show (ptPairO a c ≫ P'.tensO s) ≫ TOb β s = ptPairO (bcO β a) (bcO β c) ≫ P.tensO s
  have e : ptPairO (bcO β a) (bcO β c) = ptPairO a c ≫ OOb β s := by
    apply pullback.hom_ext <;> simp
  rw [e, Category.assoc, Category.assoc, tensO_b]

lemma bc_tensM (f g : P'.PtM s t) : bcM β (tensMorW f g) = tensMorW (bcM β f) (bcM β g) := by
  apply Subtype.ext
  show (ptPairM f g ≫ P'.tensM s) ≫ TMb β s = ptPairM (bcM β f) (bcM β g) ≫ P.tensM s
  have e : ptPairM (bcM β f) (bcM β g) = ptPairM f g ≫ MMb β s := by
    apply pullback.hom_ext <;> simp
  rw [e, Category.assoc, Category.assoc, tensM_b]

lemma bc_sym (a c : P'.PtO s t) : bcM β (symW a c) = symW (bcO β a) (bcO β c) := by
  apply Subtype.ext
  show (ptPairO a c ≫ P'.symT s) ≫ TMb β s = ptPairO (bcO β a) (bcO β c) ≫ P.symT s
  have e : ptPairO (bcO β a) (bcO β c) = ptPairO a c ≫ OOb β s := by
    apply pullback.hom_ext <;> simp
  rw [e, Category.assoc, Category.assoc, symT_b]

variable (s t) in
/-- A map over the change of base `b` on points, as
a strict symmetric monoidal functor from points over `t` to points over `t ≫ b`. -/
noncomputable def bcW : StrictPermFunctor (P'.pointCatW s t) (P.pointCatW s (t ≫ b)) where
  obj := bcO β
  map := bcM β
  map_src := bc_src β
  map_tgt := bc_tgt β
  map_ident := bc_ident β
  map_comp := bc_comp β
  obj_unit := bc_unit β
  obj_tensor := bc_tensO β
  map_tensor := bc_tensM β
  map_sym := bc_sym β

end GradedPermCat

end StableAdams.AlgebraicPermutativeCategories
