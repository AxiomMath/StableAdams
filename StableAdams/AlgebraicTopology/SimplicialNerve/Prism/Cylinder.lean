module

public import StableAdams.AlgebraicTopology.SimplicialNerve.Prism.ColoredGluing
public import Mathlib.Algebra.Group.End
public import Mathlib.Combinatorics.Quiver.ReflQuiver
public import StableAdams.AlgebraicTopology.SimplicialNerve.Binerve
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory MonoidalCategory Opposite Simplicial SSet
open StableAdams.SectionedFibrationClassification.Binerve

noncomputable section

namespace StableAdams.EvenPicardSpectrum.MayRectification

universe u v w

private abbrev PrismOrder (U : SimplexCategoryᵒᵖ) := ULift.{v} (Fin (U.unop.len + 1))

/-- Read the actual cylinder coordinate as the monotone source/target colour. -/
def mayPrismColour {U : SimplexCategoryᵒᵖ} (t : (Δ[1] : SSet.{w}).obj U) :
    PrismOrder.{v} U →o Fin 2 :=
  (stdSimplex.asOrderHom t).uliftLeftMap

theorem mayPrismColour_reindex {U V : SimplexCategoryᵒᵖ} (θ : U ⟶ V)
    (t : (Δ[1] : SSet.{w}).obj U) (a : PrismOrder.{v} V) :
    mayPrismColour ((Δ[1] : SSet.{w}).map θ t) a =
      mayPrismColour.{v,w} t (θ.unop.toOrderHom.uliftMap a) := rfl

variable {C : Type u} [EnrichedCategory SSet.{v} C]
variable {K : SSet.{max u v}} (source target : K ⟶ hcNerve.{v, u} C)

/-- A cylinder datum supplies the mixed comparison interval maps and
their exact outer restriction. Each pure endpoint is already a simplicial map. -/
structure MayMixedCylinderMaps where
  simplex (U : SimplexCategoryᵒᵖ) (x : K.obj U) (t : (Δ[1] : SSet.{max u v}).obj U) :
    MayMixedPrismMaps (mayPrismColour t) (source.app U x) (target.app U x)
  crossing_restriction {U V : SimplexCategoryᵒᵖ} (θ : U ⟶ V)
      (x : K.obj U) (t : (Δ[1] : SSet.{max u v}).obj U)
      (a b : PrismOrder.{v} V)
      (ha : mayPrismColour ((Δ[1] : SSet.{max u v}).map θ t) a = 0)
      (hb : mayPrismColour ((Δ[1] : SSet.{max u v}).map θ t) b ≠ 0) :
    let α : PrismOrder.{v} V →o PrismOrder.{v} U := θ.unop.toOrderHom.uliftMap
    HEq ((simplex V (K.map θ x) ((Δ[1] : SSet.{max u v}).map θ t)).crossing a b ha hb)
      ((SimplicialThickening.functor α).map ⟨a⟩ ⟨b⟩ ≫
        (simplex U x t).crossing (α a) (α b)
          ((mayPrismColour_reindex θ t a).symm.trans ha)
          (fun h => hb ((mayPrismColour_reindex θ t b).trans h)))

namespace MayMixedCylinderMaps

variable {source target} (D : MayMixedCylinderMaps source target)

/-- The actual prism with the given comparison maps on its mixed intervals. -/
def toPrism : K ⊗ (Δ[1] : SSet.{max u v}) ⟶ hcNerve.{v, u} C where
  app U := TypeCat.ofHom fun x => (D.simplex U x.1 x.2).toEnrichedFunctor
  naturality U V θ := ConcreteCategory.hom_ext _ _ fun x =>
    (D.simplex U x.1 x.2).toEnrichedFunctor_reindex θ.unop.toOrderHom.uliftMap
      (D.simplex V (K.map θ x.1) ((Δ[1] : SSet.{max u v}).map θ x.2))
      (mayPrismColour_reindex θ x.2)
      (NatTrans.naturality_apply source θ x.1)
      (NatTrans.naturality_apply target θ x.1)
      (D.crossing_restriction θ x.1 x.2)

theorem toPrism_source : ι₀ ≫ D.toPrism = source := by
  refine NatTrans.ext (funext fun U => ConcreteCategory.hom_ext _ _ fun x => ?_)
  obtain ⟨⟨n⟩⟩ := U
  exact (D.simplex (op ⦋n⦌) x (ι₀.app (op ⦋n⦌) x).2).toEnrichedFunctor_source
    (fun a => ι₀_app_snd_apply x a.down)

theorem toPrism_target : ι₁ ≫ D.toPrism = target := by
  refine NatTrans.ext (funext fun U => ConcreteCategory.hom_ext _ _ fun x => ?_)
  obtain ⟨⟨n⟩⟩ := U
  exact (D.simplex (op ⦋n⦌) x (ι₁.app (op ⦋n⦌) x).2).toEnrichedFunctor_target
    (fun a h => (by decide : (1 : Fin 2) ≠ 0) ((ι₁_app_snd_apply x a.down).symm.trans h))

/-- Read the prescribed crossing on the exact mixed simplex of the prism. -/
theorem toPrism_crossing {U : SimplexCategoryᵒᵖ} (x : K.obj U)
    (t : (Δ[1] : SSet.{max u v}).obj U) {a b : PrismOrder.{v} U}
    (hab : a ≤ b) (ha : mayPrismColour t a = 0) (hb : mayPrismColour t b ≠ 0) :
    HEq ((D.toPrism.app U (x, t)).map ⟨a⟩ ⟨b⟩) ((D.simplex U x t).crossing a b ha hb) :=
  (heq_of_eq ((D.simplex U x t).toIntervalMaps.toEnrichedFunctor_map ⟨a⟩ ⟨b⟩ hab)).trans
    ((D.simplex U x t).intervalMap_crossing hab ha hb)

/-- The vertical edge at a vertex uses the literal degenerate simplex
and the identity parameter of the standard interval. -/
theorem toPrism_vertical_crossing (x : K _⦋0⦌) :
    let U := op ⦋1⦌
    let y := K.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op x
    let t : (Δ[1] : SSet.{max u v}).obj U := stdSimplex.objEquiv.symm (𝟙 ⦋1⦌)
    HEq ((D.toPrism.app U (y, t)).map ⟨ULift.up 0⟩ ⟨ULift.up 1⟩)
      ((D.simplex U y t).crossing (ULift.up 0) (ULift.up 1) rfl (by decide)) :=
  D.toPrism_crossing _ _ (by decide) rfl (by decide)

end MayMixedCylinderMaps

end StableAdams.EvenPicardSpectrum.MayRectification
