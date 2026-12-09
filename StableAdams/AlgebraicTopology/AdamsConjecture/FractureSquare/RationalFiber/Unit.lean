module

public import StableAdams.AlgebraicTopology.AdamsConjecture.FractureSquare.RationalFiber.BasePoint
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory Simplicial StableAdams.ArithmeticFractureSquare StableAdams.ArithmeticFractureSquare.BKRational
open StableAdams.GammaSpaceHomotopyTheory.RealizationPiZero

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
universe u
namespace StableAdams.RankOneFiberDegree

def rationalSourceUnit (K : SSet.{u}) :
    SSet.toTop.obj K ⟶ rationalSourceRealization.obj K :=
  SSet.toTop.map (ratCompletionUnit K ≫ sSetTopAdj.unit.app (ratCompletionFunctor.obj K))

theorem rationalSourceUnit_natural {K L : SSet.{u}} (f : K ⟶ L) :
    SSet.toTop.map f ≫ rationalSourceUnit L =
      rationalSourceUnit K ≫ rationalSourceRealization.map f := by
  have h := (ratCompletionUnitNatTrans ≫
    Functor.whiskerLeft ratCompletionFunctor sSetTopAdj.unit).naturality f
  simpa only [NatTrans.comp_app, Functor.whiskerLeft_app, ratCompletionUnitNatTrans,
    rationalSourceUnit, rationalSourceRealization, Functor.comp_map,
    Functor.id_map, Functor.map_comp] using congrArg SSet.toTop.map h

theorem rationalSourceUnit_vertex (K : SSet.{u}) (x : K _⦋0⦌) :
    rationalSourceUnit K (vertex x) = rationalSourcePoint K x := by
  let v0 : (Δ[0] : SSet.{u}) _⦋0⦌ := SSet.stdSimplex.obj₀Equiv.symm 0
  have hv : SSet.toTop.map (SSet.const x : (Δ[0] : SSet.{u}) ⟶ K) (vertex v0) =
      vertex x := by
    simpa [SSet.const] using (vertex_naturality (SSet.const x) v0).symm
  rw [← hv]
  change (SSet.toTop.map (SSet.const x) ≫ rationalSourceUnit K) (vertex v0) = _
  rw [rationalSourceUnit_natural]
  change rationalSourceRealization.map (SSet.const x) _ = _
  let _ := rationalSourceTerminal_subsingleton.{u}
  exact congrArg (rationalSourceRealization.map (SSet.const x : (Δ[0] : SSet.{u}) ⟶ K))
    (Subsingleton.elim _ rationalSourceTerminalPoint)

end StableAdams.RankOneFiberDegree
