module

public import StableAdams.AlgebraicTopology.GammaSpace.MappingTorus.Realization.SimplicialTorus
public import StableAdams.AlgebraicTopology.Spectra.Sequential.MappingTorus.EquivariantMap
import all StableAdams.AlgebraicTopology.GammaSpace.MappingTorus.Realization.IntervalTensor
import all StableAdams.AlgebraicTopology.GammaSpace.MappingTorus.Realization.SimplicialTorus

@[expose] public section

open CategoryTheory Limits Simplicial MonoidalCategory StableAdams.GammaSpaceHomotopyTheory
open StableAdams.GammaSpaceHomotopyTheory.ProdSimplex StableAdams.SequentialMappingCone.SequentialCone
open StableAdams.ArithmeticFractureSquare.ClassicalAdams.SegalInterval

noncomputable section

universe u

namespace StableAdams.ArithmeticFractureSquare.ClassicalAdams.ClosedMappingTorus

set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 4096
set_option quotPrecheck false

open private intervalEnd productInterval_natural from StableAdams.AlgebraicTopology.GammaSpace.MappingTorus.Realization.IntervalTensor
open private bothEnds attachEnds endpoint_zero endpoint_one from StableAdams.AlgebraicTopology.GammaSpace.MappingTorus.Realization.SimplicialTorus

variable {K L : SSet.{u}} (f : K ⟶ K) (g : L ⟶ L) (j : K ⟶ L) (hj : f ≫ j = j ≫ g)

private theorem intervalEnd_map (i : Fin 2) :
    intervalEnd K i ≫ (j ⊗ₘ 𝟙 interval) = j ≫ intervalEnd L i := by
  apply NatTrans.ext
  funext k
  exact ConcreteCategory.hom_ext _ _ fun _ => rfl

include hj

private theorem endPushoutMap_condition :
    bothEnds K ≫ ((j ⊗ₘ 𝟙 interval) ≫ simplicialTorusCylinder g) =
      attachEnds f ≫ (j ≫ simplicialTorusVertex g) := by
  apply coprod.hom_ext
  · simp only [← Category.assoc, bothEnds, attachEnds, coprod.inl_desc, Category.id_comp]
    rw [intervalEnd_map, Category.assoc, endpoint_zero]
  · simp only [← Category.assoc, bothEnds, attachEnds, coprod.inr_desc]
    rw [intervalEnd_map, Category.assoc, endpoint_one, ← Category.assoc, hj]

/-- A strict equivariant simplicial map induces a directed map of literal tori. -/
def simplicialEndPushoutMap : simplicialEndPushout f ⟶ simplicialEndPushout g :=
  pushout.desc ((j ⊗ₘ 𝟙 interval) ≫ simplicialTorusCylinder g)
    (j ≫ simplicialTorusVertex g) (endPushoutMap_condition f g j hj)

theorem simplicialEndPushoutMap_vertex :
    simplicialTorusVertex f ≫ simplicialEndPushoutMap f g j hj =
      j ≫ simplicialTorusVertex g :=
  pushout.inr_desc _ _ _

theorem simplicialEndPushoutMap_cylinder :
    simplicialTorusCylinder f ≫ simplicialEndPushoutMap f g j hj =
      (j ⊗ₘ 𝟙 interval) ≫ simplicialTorusCylinder g :=
  pushout.inl_desc _ _ _

private theorem realized_equivariance (x : SSet.toTop.obj K) :
    SSet.toTop.map j (realizedEnd f x) = realizedEnd g (SSet.toTop.map j x) := by
  have h := congrArg SSet.toTop.map hj
  simp only [Functor.map_comp] at h
  exact ConcreteCategory.congr_hom h x

/-- Realization takes the literal simplicial map to the ordinary map on both entire legs. -/
theorem realizedEndTorusHomeo_natural (z : Torus (realizedEnd f)) :
    SSet.toTop.map (simplicialEndPushoutMap f g j hj) (realizedEndTorusHomeo f z) =
      realizedEndTorusHomeo g (map (realizedEnd f) (realizedEnd g) (SSet.toTop.map j).hom
        (realized_equivariance f g j hj) z) := by
  induction z using Quot.ind with
  | mk z =>
    rcases z with x | ⟨t, x⟩
    · change SSet.toTop.map (simplicialEndPushoutMap f g j hj)
        (realizedEndTorusHomeo f (vertex (realizedEnd f) x)) =
        realizedEndTorusHomeo g (vertex (realizedEnd g) (SSet.toTop.map j x))
      rw [realizedEndTorusHomeo_vertex, realizedEndTorusHomeo_vertex, ← ConcreteCategory.comp_apply,
        ← Functor.map_comp, simplicialEndPushoutMap_vertex, Functor.map_comp, ConcreteCategory.comp_apply]
    · change SSet.toTop.map (simplicialEndPushoutMap f g j hj)
        (realizedEndTorusHomeo f (cylinder (realizedEnd f) (t, x))) =
        realizedEndTorusHomeo g (cylinder (realizedEnd g) (t, SSet.toTop.map j x))
      rw [realizedEndTorusHomeo_cylinder, realizedEndTorusHomeo_cylinder,
        ← ConcreteCategory.comp_apply, ← Functor.map_comp, simplicialEndPushoutMap_cylinder,
        Functor.map_comp, ConcreteCategory.comp_apply]
      exact congrArg (fun w => SSet.toTop.map (simplicialTorusCylinder g) w)
        (productInterval_natural j x t)

end StableAdams.ArithmeticFractureSquare.ClassicalAdams.ClosedMappingTorus
