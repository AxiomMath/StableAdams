module

public import StableAdams.AlgebraicTopology.SimplicialSet.Realization.Circle
public import StableAdams.AlgebraicTopology.SimplicialSet.Circle.TwoEdge
import StableAdams.AlgebraicTopology.SimplicialSet.Circle.OneEdgePushout
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory Limits Opposite Simplicial Topology StableAdams.GammaSpaceHomotopyTheory
open scoped unitInterval Topology.Homotopy
open StableAdams.SequentialMappingCone.SequentialCone StableAdams.FreeSequentialSpectra.TwoEdges
open PtSSet RealizationPiZero Spectrum

set_option backward.isDefEq.respectTransparency false

universe u
noncomputable section
namespace StableAdams.TwoEdgeCircle

private instance : Inhabited (stdSimplex ℝ (Fin (0 + 1))) :=
  inferInstanceAs (Inhabited (stdSimplex ℝ (Fin 1)))

theorem interval_endpoint (i : Fin 2) :
    intervalHomeo.{u} (if i = 0 then 0 else 1) =
      simplex (endpoint i (op ⦋0⦌)) default := by
  have h := congrArg (fun f : (Δ[0] : SSet.{u}) ⟶ interval ↦
    f.app (op ⦋0⦌) (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋0⦌))) (boundaryPoint_vertex.{u} i)
  change endpoint i (op ⦋0⦌) = _ at h
  rw [h]
  fin_cases i
  · exact intervalHomeo_zero
  · exact intervalHomeo_one

def realVertex (e : Equiv.Perm (Fin 2)) (i : Fin 2) : |shape.{u} e| :=
  simplex (vertex e i (op ⦋0⦌)) default

theorem first_endpoint (e : Equiv.Perm (Fin 2)) (i : Fin 2) :
    SSet.toTop.map (first.{u} e) (intervalHomeo (if i = 0 then 0 else 1)) =
      realVertex e i := by
  rw [interval_endpoint, simplex_naturality]
  rfl

theorem second_endpoint (e : Equiv.Perm (Fin 2)) (i : Fin 2) :
    SSet.toTop.map (second.{u} e) (intervalHomeo (if e i = 0 then 0 else 1)) =
      realVertex e i := by
  rw [interval_endpoint, simplex_naturality]
  rw [← glued_endpoints]
  rfl

theorem realVertex_zero (e : Equiv.Perm (Fin 2)) :
    realVertex.{u} e 0 = realBase (pointed e) := by
  have hz : stdSimplexHomeo.{u} 0 default =
      simplex (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋0⦌)) default := by
    rw [simplex_stdSimplex]
    congr 1
    exact Subsingleton.elim _ _
  rw [realBase, hz, simplex_naturality]
  rfl

def firstPath (e : Equiv.Perm (Fin 2)) :
    Path (realVertex.{u} e 0) (realVertex e 1) where
  toFun t := SSet.toTop.map (first e) (intervalHomeo t)
  continuous_toFun := (SSet.toTop.map _).hom.continuous.comp intervalHomeo.continuous
  source' := first_endpoint e 0
  target' := first_endpoint e 1

def oppositeSecond :
    Path (realVertex.{u} (Equiv.swap 0 1) 1) (realVertex (Equiv.swap 0 1) 0) where
  toFun t := SSet.toTop.map (second (Equiv.swap 0 1)) (intervalHomeo t)
  continuous_toFun := (SSet.toTop.map _).hom.continuous.comp intervalHomeo.continuous
  source' := by simpa using second_endpoint (Equiv.swap 0 1) 1
  target' := by simpa using second_endpoint (Equiv.swap 0 1) 0

def oppositeLoop : Path (realBase O.{u}) (realBase O) :=
  ((firstPath (Equiv.swap 0 1)).trans oppositeSecond).cast
    (realVertex_zero _).symm (realVertex_zero _).symm

theorem edge_endpoint {t : I} (ht : t = 0 ∨ t = 1) :
    CircleRealization.edge.{u} t = realBase ptCircle := by
  apply CircleRealization.circleHomeo.injective
  rw [CircleRealization.circleHomeo_edge, CircleRealization.circleHomeo_realBase]
  exact Quot.sound ⟨ht, Or.inl rfl⟩

def circleLoop : Path (realBase ptCircle.{u}) (realBase ptCircle) where
  toFun := CircleRealization.edge
  continuous_toFun := CircleRealization.edge.continuous
  source' := edge_endpoint (Or.inl rfl)
  target' := edge_endpoint (Or.inr rfl)

theorem realize_constantCircle (t : I) :
    SSet.toTop.map constantCircle.{u} (intervalHomeo t) = realBase ptCircle :=
  toTop_map_const_eq_realBase _ (fun _ _ ↦ rfl) _

theorem first_collapseFirst_real (e : Equiv.Perm (Fin 2)) (t : I) :
    SSet.toTop.map (collapseFirstRaw.{u} e) (firstPath e t) = circleLoop t := by
  change SSet.toTop.map (collapseFirstRaw e) (SSet.toTop.map (first e) _) = _
  rw [← ConcreteCategory.comp_apply, ← Functor.map_comp, first_collapseFirst]
  rfl

theorem second_collapseFirst_real (e : Equiv.Perm (Fin 2)) (t : I) :
    SSet.toTop.map (collapseFirstRaw.{u} e)
      (SSet.toTop.map (second e) (intervalHomeo t)) = realBase ptCircle := by
  rw [← ConcreteCategory.comp_apply, ← Functor.map_comp, second_collapseFirst]
  exact realize_constantCircle t

def pointedPathMap {K L : PtSSet.{u}} (f : K ⟶ L)
    (a : Path (realBase K) (realBase K)) : Path (realBase L) (realBase L) where
  toFun t := SSet.toTop.map (toSSet.map f) (a t)
  continuous_toFun := (SSet.toTop.map _).hom.continuous.comp a.continuous
  source' := by rw [a.source, realBase_naturality]
  target' := by rw [a.target, realBase_naturality]

theorem opposite_cO :
    pointedPathMap cO.{u} oppositeLoop = circleLoop.trans (Path.refl _) := by
  apply Path.ext
  funext t
  change SSet.toTop.map (collapseFirstRaw _) ((firstPath _).trans oppositeSecond t) = _
  rw [Path.trans_apply, Path.trans_apply]
  split_ifs
  · exact first_collapseFirst_real _ _
  · exact second_collapseFirst_real _ _

def opposite_cO_homotopy : (pointedPathMap cO.{u} oppositeLoop).Homotopy circleLoop :=
  (Path.Homotopy.transRefl circleLoop).cast opposite_cO.symm rfl

end StableAdams.TwoEdgeCircle
