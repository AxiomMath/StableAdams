module

public import Mathlib.AlgebraicTopology.SimplicialSet.Subcomplex
public import Mathlib.CategoryTheory.Enriched.Basic
public import Mathlib.CategoryTheory.Monoidal.FunctorCategory
import Mathlib.Algebra.Order.Algebra
import Mathlib.Geometry.Convex.ConvexSpace.Defs
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar
import StableAdams.AlgebraicTopology.Quasicategory.Rigidification.FunctorExtension

@[expose] public section

/-!
# Sub-enriched categories cut out by hom subcomplexes

For an `SSet`-enriched category `A` and subcomplexes `S a b ⊆ A(a, b)` containing the identities
and closed under composition, `Sub D` is the enriched category with the same objects and homs
`S a b`; `incl D : Sub D ⥤ A` is the inclusion (homwise the subcomplex inclusions).
-/

open CategoryTheory MonoidalCategory Simplicial Opposite

namespace StableAdams.GammaSpaceHomotopyTheory.InnerHornRigidification

universe w u

variable (A : Type w) [EnrichedCategory SSet.{u} A]

/-- **Hom subcomplexes closed under identities and composition.** -/
structure SubHomData where
  /-- the hom subcomplexes -/
  S : ∀ a b : A, (EnrichedCategory.Hom (V := SSet.{u}) a b).Subcomplex
  id_mem : ∀ (a : A) (U : SimplexCategoryᵒᵖ), (eId SSet.{u} a).app U PUnit.unit ∈ (S a a).obj U
  comp_mem : ∀ (a b c : A) (U : SimplexCategoryᵒᵖ) (f : (EnrichedCategory.Hom (V := SSet.{u}) a b).obj U)
    (g : (EnrichedCategory.Hom (V := SSet.{u}) b c).obj U), f ∈ (S a b).obj U → g ∈ (S b c).obj U →
      (eComp SSet.{u} a b c).app U (f, g) ∈ (S a c).obj U

variable {A}

/-- **The objects of the sub-enriched category.** -/
structure Sub (D : SubHomData A) : Type w where
  /-- the underlying object -/
  as : A

namespace Sub

variable (D : SubHomData A)

/-- Identities of `Sub D`. -/
def idS (x : Sub D) : 𝟙_ SSet.{u} ⟶ (D.S x.as x.as : SSet.{u}) where
  app U := ↾fun z => ⟨(eId SSet.{u} x.as).app U z, D.id_mem x.as U⟩
  naturality _ _ θ := ConcreteCategory.hom_ext _ _ fun z =>
    Subtype.ext (NatTrans.naturality_apply (eId SSet.{u} x.as) θ z)

/-- Composition of `Sub D`. -/
def compS (x y z : Sub D) :
    (D.S x.as y.as : SSet.{u}) ⊗ (D.S y.as z.as : SSet.{u}) ⟶ (D.S x.as z.as : SSet.{u}) where
  app U := ↾fun fg => ⟨(eComp SSet.{u} x.as y.as z.as).app U (fg.1.1, fg.2.1),
    D.comp_mem _ _ _ U _ _ fg.1.2 fg.2.2⟩
  naturality U _ θ := ConcreteCategory.hom_ext _ _ fun fg =>
    Subtype.ext (NatTrans.naturality_apply (eComp SSet.{u} x.as y.as z.as) θ
      ((fg.1.1, fg.2.1) : ((EnrichedCategory.Hom (V := SSet.{u}) x.as y.as : SSet.{u}) ⊗
        EnrichedCategory.Hom (V := SSet.{u}) y.as z.as).obj U))

/-- **`Sub D` is an `SSet`-enriched category.** -/
instance enrichedCategory : EnrichedCategory SSet.{u} (Sub D) where
  Hom x y := (D.S x.as y.as : SSet.{u})
  id x := idS D x
  comp x y z := compS D x y z
  id_comp x y := by
    ext U f
    exact Subtype.ext (congrArg (fun F => F.app U f.1) (e_id_comp SSet.{u} x.as y.as))
  comp_id x y := by
    ext U f
    exact Subtype.ext (congrArg (fun F => F.app U f.1) (e_comp_id SSet.{u} x.as y.as))
  assoc x y z t := by
    ext U f
    exact Subtype.ext (congrArg (fun F => F.app U (f.1.1, (f.2.1.1, f.2.2.1)))
      (e_assoc SSet.{u} x.as y.as z.as t.as))

lemma hom_def (x y : Sub D) : (EnrichedCategory.Hom (V := SSet.{u}) x y) = (D.S x.as y.as : SSet.{u}) :=
  rfl

lemma eId_app_val (x : Sub D) (U : SimplexCategoryᵒᵖ) :
    ((eId SSet.{u} x).app U PUnit.unit).1 = (eId SSet.{u} x.as).app U PUnit.unit := rfl

lemma eComp_app_val (x y z : Sub D) (U : SimplexCategoryᵒᵖ)
    (f : (EnrichedCategory.Hom (V := SSet.{u}) x y).obj U) (g : (EnrichedCategory.Hom (V := SSet.{u}) y z).obj U) :
    ((eComp SSet.{u} x y z).app U (f, g)).1 = (eComp SSet.{u} x.as y.as z.as).app U (f.1, g.1) := rfl

/-- **The inclusion `Sub D ⥤ A`.** -/
def incl : EnrichedFunctor SSet.{u} (Sub D) A where
  obj x := x.as
  map x y := (D.S x.as y.as).ι
  map_id _ := rfl
  map_comp _ _ _ := rfl

lemma incl_map (x y : Sub D) : (incl D).map x y = (D.S x.as y.as).ι := rfl

lemma ext_iff_as {x y : Sub D} : x = y ↔ x.as = y.as :=
  ⟨fun h => h ▸ rfl, fun h => by cases x; cases y; cases h; rfl⟩

lemma heq_of_val_heq {a a' b b' : Sub D} (ha : a = a') (hb : b = b') {U : SimplexCategoryᵒᵖ}
    {z : (EnrichedCategory.Hom (V := SSet.{u}) a b).obj U} {z' : (EnrichedCategory.Hom (V := SSet.{u}) a' b').obj U}
    (h : HEq z.1 z'.1) : HEq z z' := by
  subst ha hb
  exact heq_of_eq (Subtype.ext (eq_of_heq h))

/-- **Enriched functors into `Sub D` are determined by their composites with the inclusion.** -/
lemma ext_of_comp_incl {X : Type*} [EnrichedCategory SSet.{u} X] {G G' : EnrichedFunctor SSet.{u} X (Sub D)}
    (h : G.comp SSet.{u} (incl D) = G'.comp SSet.{u} (incl D)) : G = G' := by
  have hobj : ∀ x, G.obj x = G'.obj x := fun x =>
    (ext_iff_as D).2 (congrArg (fun F => EnrichedFunctor.obj F x) h)
  refine RigidificationAdjunction.enrFun_ext_heq hobj fun x y U z => ?_
  exact heq_of_val_heq D (hobj x) (hobj y) (RigidificationAdjunction.fmap_heq_of_eq h x y z)

end Sub

end StableAdams.GammaSpaceHomotopyTheory.InnerHornRigidification
