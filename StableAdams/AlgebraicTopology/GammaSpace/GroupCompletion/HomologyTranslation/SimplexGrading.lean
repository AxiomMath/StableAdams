module

public import Mathlib.Algebra.Category.ModuleCat.Basic
public import Mathlib.Combinatorics.Quiver.ReflQuiver
public import StableAdams.Topology.Homotopy.WeakHomotopyEquivalence.Basic
import Mathlib.CategoryTheory.Monoidal.Mon
import StableAdams.AlgebraicTopology.GammaSpace.GroupCompletion.HomologyTranslation.PartitionWeakEquiv
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory Limits StableAdams.GammaSpaceHomotopyTheory
open scoped Simplicial

noncomputable section

namespace StableAdams.McDuffSegalGroupCompletion

variable {I : Type 1} {X Y : SSet.{1}}

/-- A simplex grading is constant under the simplicial operators. -/
structure SimplexGrading (X : SSet.{1}) (I : Type 1) where
  degree (K : SimplexCategoryᵒᵖ) : X.obj K → I
  degree_map {K L : SimplexCategoryᵒᵖ} (f : K ⟶ L) (x : X.obj K) :
    degree L (X.map f x) = degree K x

namespace SimplexGrading

def fibre (d : SimplexGrading X I) (i : I) : SSet.{1} where
  obj K := {x : X.obj K // d.degree K x = i}
  map f := TypeCat.ofHom fun x => ⟨X.map f x.val, (d.degree_map f x.val).trans x.property⟩
  map_id _ := ConcreteCategory.hom_ext _ _ fun x => Subtype.ext (Functor.map_id_apply X _ x.val)
  map_comp f g := ConcreteCategory.hom_ext _ _ fun x =>
    Subtype.ext (Functor.map_comp_apply X f g x.val)

def inclusion (d : SimplexGrading X I) (i : I) : d.fibre i ⟶ X where
  app _ := TypeCat.ofHom Subtype.val
  naturality _ _ _ := rfl

def fibreMap {J : Type 1} (d : SimplexGrading X I) (e : SimplexGrading Y J)
    (f : X ⟶ Y) (shift : I → J)
    (hf : ∀ K x, e.degree K (f.app K x) = shift (d.degree K x)) (i : I) :
    d.fibre i ⟶ e.fibre (shift i) where
  app K := TypeCat.ofHom fun x =>
    ⟨f.app K x.val, (hf K x.val).trans (congrArg shift x.property)⟩
  naturality _ _ g := ConcreteCategory.hom_ext _ _ fun x =>
    Subtype.ext (NatTrans.naturality_apply f g x.val)

theorem fibreMap_inclusion {J : Type 1} (d : SimplexGrading X I) (e : SimplexGrading Y J)
    (f : X ⟶ Y) (shift : I → J)
    (hf : ∀ K x, e.degree K (f.app K x) = shift (d.degree K x)) (i : I) :
    d.inclusion i ≫ f = d.fibreMap e f shift hf i ≫ e.inclusion (shift i) := rfl

private def partition (d : SimplexGrading X I) : StableAdams.SectionedFibrationClassification.OpTot.Partition X I where
  P i :=
    { obj K := {x | d.degree K x = i}
      map f x h := (d.degree_map f x).trans h }
  cover K x := ⟨d.degree K x, rfl⟩
  disj _ _ _ _ h h' := h.symm.trans h'

/-- A weak equivalence that preserves the grading restricts to a weak
equivalence on each fibre. -/
theorem fibreMap_weak (d : SimplexGrading X I) (e : SimplexGrading Y I)
    (f : X ⟶ Y) (hf : ∀ K x, e.degree K (f.app K x) = d.degree K x)
    (weak : SSetW.IsWeakEquivalence f) (i : I) :
    SSetW.IsWeakEquivalence (d.fibreMap e f id hf i) :=
  StableAdams.EvenPicardSpectrum.gradedPullback_weak d.partition e.partition f
    (fun _ K x h => (hf K x).trans h) weak i rfl

end SimplexGrading

section Cofan

attribute [local instance] Classical.propDecidable

variable {U V : I → ModuleCat.{1} (ULift.{1} ℤ)} {P Q : ModuleCat.{1} (ULift.{1} ℤ)}
  {a : ∀ i, U i ⟶ P} {b : ∀ i, V i ⟶ Q}

private def cofanProjection (hc : IsColimit (Cofan.mk P a)) (i : I) : P ⟶ U i := by
  classical
  exact Cofan.IsColimit.desc hc fun j =>
    if h : j = i then eqToHom (congrArg U h) else 0

private theorem cofanProjection_inj (hc : IsColimit (Cofan.mk P a)) (i j : I) :
    a j ≫ cofanProjection hc i =
      if h : j = i then eqToHom (congrArg U h) else 0 := by
  classical
  exact Cofan.IsColimit.fac hc _ j

/-- A summand of an isomorphism that maps each source summand into the
corresponding target summand is an isomorphism. -/
theorem isIso_of_cofan_summand (ha : IsColimit (Cofan.mk P a))
    (hb : IsColimit (Cofan.mk Q b)) (f : P ⟶ Q) [IsIso f]
    (g : ∀ i, U i ⟶ V i) (commute : ∀ i, a i ≫ f = g i ≫ b i) (i : I) :
    IsIso (g i) := by
  classical
  have project : cofanProjection ha i ≫ g i = f ≫ cofanProjection hb i := by
    apply Cofan.IsColimit.hom_ext ha
    intro j
    simp only [cofan_mk_inj, ← Category.assoc, cofanProjection_inj, commute]
    rw [Category.assoc, cofanProjection_inj]
    by_cases h : j = i
    · subst j
      simp
    · simp [h]
  refine ⟨b i ≫ inv f ≫ cofanProjection ha i, ?_, ?_⟩
  · rw [← Category.assoc, ← commute, Category.assoc, IsIso.hom_inv_id_assoc,
      cofanProjection_inj]
    simp
  · rw [Category.assoc, Category.assoc, project, IsIso.inv_hom_id_assoc, cofanProjection_inj]
    simp

end Cofan

end StableAdams.McDuffSegalGroupCompletion
