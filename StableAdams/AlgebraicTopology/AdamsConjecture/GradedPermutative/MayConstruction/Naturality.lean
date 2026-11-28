module

public import StableAdams.AlgebraicTopology.AdamsConjecture.GradedPermutative.ActionCategory.Functoriality
public import StableAdams.AlgebraicTopology.AdamsConjecture.GradedPermutative.MayConstruction.RepresentingScheme
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.Linter.Style
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Natural maps of the algebraic May construction
-/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory

namespace StableAdams.AlgebraicPermutativeCategories

namespace GradedPermCat

variable {B : Scheme.{0}} {P Q R : GradedPermCat (Over B)} {s s' s'' : SimplexCategoryᵒᵖ}

/-- A family of strict functors between categories of points, natural in the test object. -/
structure PtNat (P Q : GradedPermCat (Over B)) (s s' : SimplexCategoryᵒᵖ) where
  /-- the functor on `T`-points -/
  F : ∀ T : Over B, StrictPermFunctor (P.PC s T) (Q.PC s' T)
  nat_obj : ∀ {T T' : Over B} (u : T' ⟶ T) (x : (P.PC s T).Ob),
    (Q.bc s' u).obj ((F T).obj x) = (F T').obj ((P.bc s u).obj x)
  nat_map : ∀ {T T' : Over B} (u : T' ⟶ T) (f : (P.PC s T).Mor),
    (Q.bc s' u).map ((F T).map f) = (F T').map ((P.bc s u).map f)

/-! ### The simplicial operators -/

/-! ### Functors of graded permutative categories -/

section hom

variable (F : GradedPermCat.Hom P Q) {W : Scheme.{0}} {t : W ⟶ B}

/-- A functor on object points. -/
noncomputable abbrev homO (x : P.PtO s t) : Q.PtO s t := ⟨x.1 ≫ TOF F s, by rw [Category.assoc, TOF_pO, x.2]⟩

/-- A functor on arrow points. -/
noncomputable abbrev homM (f : P.PtM s t) : Q.PtM s t := ⟨f.1 ≫ TMF F s, by rw [Category.assoc, TMF_pM, f.2]⟩

lemma hom_src (f : P.PtM s t) : srcW (homM F f) = homO F (srcW f) := Subtype.ext (by
  show (f.1 ≫ TMF F s) ≫ Q.srcT s = (f.1 ≫ P.srcT s) ≫ TOF F s
  rw [Category.assoc, Category.assoc, srcT_F])

lemma hom_tgt (f : P.PtM s t) : tgtW (homM F f) = homO F (tgtW f) := Subtype.ext (by
  show (f.1 ≫ TMF F s) ≫ Q.tgtT s = (f.1 ≫ P.tgtT s) ≫ TOF F s
  rw [Category.assoc, Category.assoc, tgtT_F])

lemma hom_ident (a : P.PtO s t) : homM F (identW a) = identW (homO F a) := Subtype.ext (by
  show (a.1 ≫ P.identT s) ≫ TMF F s = (a.1 ≫ TOF F s) ≫ Q.identT s
  rw [Category.assoc, Category.assoc, identT_F])

lemma hom_comp (f g : P.PtM s t) (h : tgtW f = srcW g) :
    homM F (compW f g h) = compW (homM F f) (homM F g) (by rw [hom_tgt, h, hom_src]) := by
  apply Subtype.ext
  show (pullback.lift f.1 g.1 (condW h) ≫ P.compT s) ≫ TMF F s =
    pullback.lift (f.1 ≫ TMF F s) (g.1 ≫ TMF F s) _ ≫ Q.compT s
  have e : pullback.lift (f.1 ≫ TMF F s) (g.1 ≫ TMF F s)
      (condW (by rw [hom_tgt, h, hom_src] : tgtW (homM F f) = srcW (homM F g))) =
      pullback.lift f.1 g.1 (condW h) ≫ CF F s := by
    apply pullback.hom_ext <;> simp
  rw [e, Category.assoc, Category.assoc, compT_F]

lemma hom_unit : homO F (unitW P s t) = unitW Q s t := Subtype.ext (by
  show (t ≫ P.unitT s) ≫ TOF F s = t ≫ Q.unitT s
  rw [Category.assoc, unitT_F])

lemma hom_tensO (a b : P.PtO s t) : homO F (tensObW a b) = tensObW (homO F a) (homO F b) := by
  apply Subtype.ext
  show (ptPairO a b ≫ P.tensO s) ≫ TOF F s = ptPairO (homO F a) (homO F b) ≫ Q.tensO s
  have e : ptPairO (homO F a) (homO F b) = ptPairO a b ≫ OOF F s := by
    apply pullback.hom_ext <;> simp
  rw [e, Category.assoc, Category.assoc, tensO_F]

lemma hom_tensM (f g : P.PtM s t) : homM F (tensMorW f g) = tensMorW (homM F f) (homM F g) := by
  apply Subtype.ext
  show (ptPairM f g ≫ P.tensM s) ≫ TMF F s = ptPairM (homM F f) (homM F g) ≫ Q.tensM s
  have e : ptPairM (homM F f) (homM F g) = ptPairM f g ≫ MMF F s := by
    apply pullback.hom_ext <;> simp
  rw [e, Category.assoc, Category.assoc, tensM_F]

lemma hom_sym (a b : P.PtO s t) : homM F (symW a b) = symW (homO F a) (homO F b) := by
  apply Subtype.ext
  show (ptPairO a b ≫ P.symT s) ≫ TMF F s = ptPairO (homO F a) (homO F b) ≫ Q.symT s
  have e : ptPairO (homO F a) (homO F b) = ptPairO a b ≫ OOF F s := by
    apply pullback.hom_ext <;> simp
  rw [e, Category.assoc, Category.assoc, symT_F]

variable (s t) in
/-- A functor of graded permutative categories on points, as a strict functor. -/
noncomputable def homW : StrictPermFunctor (P.pointCatW s t) (Q.pointCatW s t) where
  obj := homO F
  map := homM F
  map_src := hom_src F
  map_tgt := hom_tgt F
  map_ident := hom_ident F
  map_comp := hom_comp F
  obj_unit := hom_unit F
  obj_tensor := hom_tensO F
  map_tensor := hom_tensM F
  map_sym := hom_sym F

end hom

/-! ### Functoriality of `𝒜(n)` -/

variable (n : ℕ)

end GradedPermCat

end StableAdams.AlgebraicPermutativeCategories
