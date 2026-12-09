


module

public import Mathlib.CategoryTheory.MorphismProperty.Retract
public import StableAdams.AlgebraicTopology.ModelCategory.Reedy.FunctorialFactorization.LatchingObject
import Mathlib.Data.Finset.Attr
import Mathlib.Tactic.Lemma

@[expose] public section

/-!
# Relative latching and matching maps are functorial

For fixed `x`, the assignments `f ↦ λ_x(f)` and `f ↦ μ_x(f)` are functors between arrow categories:
a commutative square of diagram maps induces latching/matching squares and, by the pushout or
pullback property, a square of relative arrows. Every functor preserves retracts, so retract
closure of the base classes gives retract closure of `Cof_R`, `Fib_R`, `W_R` and their
intersections.
-/

open CategoryTheory Limits HomotopicalAlgebra MorphismProperty

set_option linter.unusedSectionVars false

namespace StableAdams.GammaSpaceHomotopyTheory.ReedyFunctorialFactorization

namespace Reedy

universe u v' u'

variable {C : Type u'} [Category.{v'} C] [HasColimitsOfSize.{u, u} C] [HasLimitsOfSize.{u, u} C]

attribute [local instance] hasPushouts_of_small hasPullbacks_of_small

variable {R : Type u} [SmallCategory R] {W₁ W₂ : MorphismProperty R}
  [W₁.IsMultiplicative] [W₂.IsMultiplicative] (r : ReedyStructure W₁ W₂ ℕ) (x : R)

section Latch

variable {f g : Arrow (R ⥤ C)} (φ : f ⟶ g)

/-- The map of latching pushouts induced by a square. -/
noncomputable def relLatchLeft :
    pushout (latchMap r f.left x) (latchFMap r f.hom x) ⟶ pushout (latchMap r g.left x) (latchFMap r g.hom x) :=
  pushout.desc (φ.left.app x ≫ pushout.inl _ _) (latchFMap r φ.right x ≫ pushout.inr _ _) (by
    rw [reassoc_of% (latchMap_comm r φ.left x), pushout.condition, ← latchingMap_comp_assoc,
      ← latchingMap_comp_assoc]
    congr 2
    ext y
    exact NatTrans.congr_app (Arrow.w φ) y.obj)

@[reassoc (attr := simp)]
lemma inl_relLatchLeft : pushout.inl _ _ ≫ relLatchLeft r x φ = φ.left.app x ≫ pushout.inl _ _ :=
  pushout.inl_desc _ _ _

@[reassoc (attr := simp)]
lemma inr_relLatchLeft : pushout.inr _ _ ≫ relLatchLeft r x φ = latchFMap r φ.right x ≫ pushout.inr _ _ :=
  pushout.inr_desc _ _ _

lemma relLatchLeft_w : relLatchLeft r x φ ≫ relLatch r g.hom x = relLatch r f.hom x ≫ φ.right.app x := by
  refine pushout.hom_ext ?_ ?_
  · rw [inl_relLatchLeft_assoc]
    erw [inl_relLatchAt, inl_relLatchAt_assoc]
    exact NatTrans.congr_app (Arrow.w φ) x
  · rw [inr_relLatchLeft_assoc]
    erw [inr_relLatchAt, inr_relLatchAt_assoc]
    exact (latchMap_comm r φ.right x).symm

end Latch

/-- **The relative latching map at `x` as a functor on arrows.** -/
noncomputable def relLatchFunctor : Arrow (R ⥤ C) ⥤ Arrow C where
  obj f := Arrow.mk (relLatch r f.hom x)
  map φ := Arrow.homMk (relLatchLeft r x φ) (φ.right.app x) (relLatchLeft_w r x φ)
  map_id f := by
    refine Arrow.hom_ext _ _ ?_ rfl
    refine pushout.hom_ext ?_ ?_
    · erw [inl_relLatchLeft]
      simp
    · erw [inr_relLatchLeft]
      change latchingMap r (Functor.whiskerLeft _ (𝟙 _)) _ ≫ _ = _ ≫ 𝟙 _
      rw [Functor.whiskerLeft_id', latchingMap_id, Category.id_comp, Category.comp_id]
  map_comp φ ψ := by
    refine Arrow.hom_ext _ _ ?_ rfl
    refine pushout.hom_ext ?_ ?_
    · erw [inl_relLatchLeft]
      simp only [Arrow.comp_left, Arrow.homMk_left, inl_relLatchLeft_assoc, NatTrans.comp_app,
        Category.assoc]
      erw [inl_relLatchLeft]
    · erw [inr_relLatchLeft]
      simp only [Arrow.comp_left, Arrow.homMk_left, inr_relLatchLeft_assoc, Arrow.comp_right]
      erw [inr_relLatchLeft]
      change latchingMap r (Functor.whiskerLeft _ (_ ≫ _)) _ ≫ _ = _
      rw [Functor.whiskerLeft_comp, latchingMap_comp_assoc]

section Match

variable {f g : Arrow (R ⥤ C)} (φ : f ⟶ g)

/-- The map of matching pullbacks induced by a square. -/
noncomputable def relMatchRight :
    pullback (matchMap r f.right x) (matchFMap r f.hom x) ⟶ pullback (matchMap r g.right x) (matchFMap r g.hom x) :=
  pullback.lift (pullback.fst _ _ ≫ φ.right.app x) (pullback.snd _ _ ≫ matchFMap r φ.left x) (by
    rw [Category.assoc, matchMap_comm r φ.right x, ← Category.assoc, pullback.condition,
      Category.assoc, Category.assoc, ← matchingMap_comp, ← matchingMap_comp]
    congr 2
    ext y
    exact (NatTrans.congr_app (Arrow.w φ) y.obj).symm)

@[reassoc (attr := simp)]
lemma relMatchRight_fst : relMatchRight r x φ ≫ pullback.fst _ _ = pullback.fst _ _ ≫ φ.right.app x :=
  pullback.lift_fst _ _ _

@[reassoc (attr := simp)]
lemma relMatchRight_snd : relMatchRight r x φ ≫ pullback.snd _ _ = pullback.snd _ _ ≫ matchFMap r φ.left x :=
  pullback.lift_snd _ _ _

lemma relMatchRight_w : relMatch r f.hom x ≫ relMatchRight r x φ = φ.left.app x ≫ relMatch r g.hom x := by
  refine pullback.hom_ext ?_ ?_
  · rw [Category.assoc, Category.assoc, relMatchRight_fst]
    erw [relMatchAt_fst_assoc, relMatchAt_fst]
    exact (NatTrans.congr_app (Arrow.w φ) x).symm
  · rw [Category.assoc, Category.assoc, relMatchRight_snd]
    erw [relMatchAt_snd_assoc, relMatchAt_snd]
    exact (matchMap_comm r φ.left x).symm

end Match

/-- **The relative matching map at `x` as a functor on arrows.** -/
noncomputable def relMatchFunctor : Arrow (R ⥤ C) ⥤ Arrow C where
  obj f := Arrow.mk (relMatch r f.hom x)
  map φ := Arrow.homMk (φ.left.app x) (relMatchRight r x φ) (relMatchRight_w r x φ).symm
  map_id f := by
    refine Arrow.hom_ext _ _ rfl ?_
    refine pullback.hom_ext ?_ ?_
    · erw [relMatchRight_fst]
      simp
    · erw [relMatchRight_snd]
      change _ ≫ matchingMap r (Functor.whiskerLeft _ (𝟙 _)) _ = 𝟙 _ ≫ _
      rw [Functor.whiskerLeft_id', matchingMap_id, Category.id_comp, Category.comp_id]
  map_comp φ ψ := by
    refine Arrow.hom_ext _ _ rfl ?_
    refine pullback.hom_ext ?_ ?_
    · erw [relMatchRight_fst]
      simp only [Arrow.comp_right, Arrow.homMk_right, Category.assoc, relMatchRight_fst,
        NatTrans.comp_app]
      erw [relMatchRight_fst_assoc]
    · erw [relMatchRight_snd]
      simp only [Arrow.comp_right, Arrow.homMk_right, Category.assoc, relMatchRight_snd]
      erw [relMatchRight_snd_assoc]
      change _ ≫ matchingMap r (Functor.whiskerLeft _ (_ ≫ _)) _ = _
      rw [Functor.whiskerLeft_comp, matchingMap_comp]

variable (C)

instance reedyCof_isStableUnderRetracts [CategoryWithCofibrations C]
    [(cofibrations C).IsStableUnderRetracts] : (reedyCof r C).IsStableUnderRetracts where
  of_retract h hg x := (cofibrations C).of_retract (Retract.map h (relLatchFunctor r x)) (hg x)

instance reedyFib_isStableUnderRetracts [CategoryWithFibrations C]
    [(fibrations C).IsStableUnderRetracts] : (reedyFib r C).IsStableUnderRetracts where
  of_retract h hg x := (fibrations C).of_retract (Retract.map h (relMatchFunctor r x)) (hg x)

instance reedyW_isStableUnderRetracts [CategoryWithWeakEquivalences C]
    [(weakEquivalences C).IsStableUnderRetracts] :
    (reedyW (R := R) C).IsStableUnderRetracts where
  of_retract h hg x :=
    (weakEquivalences C).of_retract (Retract.map h ((evaluation R C).obj x).mapArrow) (hg x)

end Reedy

end StableAdams.GammaSpaceHomotopyTheory.ReedyFunctorialFactorization
