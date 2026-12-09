module

public import StableAdams.AlgebraicTopology.SimplicialSet.Circle.TwoEdge
import StableAdams.AlgebraicTopology.SimplicialSet.Nerve.Contraction
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory Limits Opposite Simplicial StableAdams.GammaSpaceHomotopyTheory
open StableAdams.SequentialMappingCone.SequentialCone StableAdams.FreeSequentialSpectra.TwoEdges

set_option backward.isDefEq.respectTransparency false

universe u
noncomputable section

namespace StableAdams.TwoEdgeCircle

def toPoint (X : SSet.{u}) : X ⟶ Δ[0] :=
  SSet.stdSimplex.isTerminalObj₀.from X

def boundaryPoint (i : Fin 2) : (Δ[0] : SSet.{u}) ⟶ endpointPair where
  app _ := TypeCat.ofHom fun _ ↦ ⟨i⟩
  naturality _ _ _ := rfl

def circlePoint : (Δ[0] : SSet.{u}) ⟶ PtSSet.toSSet.obj ptCircle where
  app k := TypeCat.ofHom fun _ ↦ (ptCircle.obj k).point
  naturality _ _ θ := by
    ext x
    exact (ptCircle.map θ).map_point.symm

theorem constantCircle_eq : constantCircle.{u} = toPoint interval ≫ circlePoint := rfl

theorem boundaryPoint_toPoint (i : Fin 2) :
    boundaryPoint.{u} i ≫ toPoint endpointPair = 𝟙 _ :=
  SSet.stdSimplex.isTerminalObj₀.hom_ext _ _

theorem circle_condition :
    endpointPairIncl.{u} ≫ CircleQuotient.quot = toPoint endpointPair ≫ circlePoint := by
  ext k i
  exact CircleQuotient.quot_eq_of_const _ (fun _ _ ↦ rfl)

theorem boundaryPoint_vertex (i : Fin 2) :
    boundaryPoint.{u} i ≫ endpointPairIncl =
      CircleQuotient.vertex (if i = 0 then 1 else 0) := by
  ext k x
  change endpoint i k = (CircleQuotient.vertex (if i = 0 then 1 else 0)).app k x
  have h : CircleQuotient.toMono (endpoint i k) =
      CircleQuotient.toMono ((CircleQuotient.vertex (if i = 0 then 1 else 0)).app k x) := by
    ext j
    rw [CircleQuotient.vertex_app_toMono]
    fin_cases i <;> rfl
  exact (CircleQuotient.ofMono_toMono _).symm.trans
    ((congrArg CircleQuotient.ofMono h).trans (CircleQuotient.ofMono_toMono _))

theorem circlePushout :
    IsPushout endpointPairIncl.{u} (toPoint endpointPair) CircleQuotient.quot circlePoint := by
  apply IsPushout.of_isColimit (c := PushoutCocone.mk CircleQuotient.quot circlePoint circle_condition)
  apply PushoutCocone.isColimitAux'
  intro s
  have hv (i : Fin 2) :
      boundaryPoint i ≫ endpointPairIncl ≫ s.inl = s.inr := by
    rw [s.condition, ← Category.assoc, boundaryPoint_toPoint, Category.id_comp]
  have hc : CircleQuotient.vertex 0 ≫ s.inl = CircleQuotient.vertex 1 ≫ s.inl := by
    have h0 := hv 0
    have h1 := hv 1
    rw [← Category.assoc, boundaryPoint_vertex] at h0 h1
    simpa using h1.trans h0.symm
  let m : PtSSet.toSSet.obj ptCircle ⟶ s.pt := CircleQuotient.isColimit.desc (Cofork.ofπ s.inl hc)
  have hm : CircleQuotient.quot ≫ m = s.inl :=
    Cofork.IsColimit.π_desc CircleQuotient.isColimit
  refine ⟨m, hm, ?_, ?_⟩
  · change circlePoint ≫ m = s.inr
    have hbase : boundaryPoint 0 ≫ endpointPairIncl ≫ CircleQuotient.quot = circlePoint := by
      rw [circle_condition, ← Category.assoc, boundaryPoint_toPoint, Category.id_comp]
    rw [← hbase, Category.assoc, Category.assoc, hm]
    exact hv 0
  · intro z hz _
    apply Cofork.IsColimit.hom_ext CircleQuotient.isColimit
    exact hz.trans hm.symm

theorem interval_toPoint_weak : SSetW.IsWeakEquivalence (toPoint interval.{u}) :=
  RelativeCategoryHammocks.DeltaComma.isWeakEquivalence_toPoint_of_contraction
    (RelativeCategoryHammocks.DeltaComma.lastVertex 1) _ (RelativeCategoryHammocks.DeltaComma.ι₀_stdContraction 1)
      (RelativeCategoryHammocks.DeltaComma.ι₁_stdContraction 1)

end StableAdams.TwoEdgeCircle
