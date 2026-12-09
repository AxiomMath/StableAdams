module

public import StableAdams.AlgebraicTopology.SimplicialSet.Retractive.RealizedBasepoint
public import StableAdams.AlgebraicTopology.SimplicialSet.Retractive.Limits
public import StableAdams.AlgebraicTopology.SimplicialSet.Retractive.BasedDiagram

@[expose] public section

open CategoryTheory Limits Simplicial Opposite Topology Set
open StableAdams.ArithmeticFractureSquare.RetBar StableAdams.RetractiveCofiber.OrdinaryFibreBar
noncomputable section
namespace StableAdams.RetractiveCofiber.OrdinarySpanFibre

def pointSing (X : TopCat.{0}) (p : X) : Ret (Δ[0] : SSet.{0}) where
  E := TopCat.toSSet.obj X
  s := sSetTopAdj.homEquiv _ _ (TopCat.ofHom (ContinuousMap.const _ p))
  p := SSet.stdSimplex.isTerminalObj₀.from _
  sp := SSet.stdSimplex.isTerminalObj₀.hom_ext _ _

def pointSingMap {X Y : TopCat.{0}} {p : X} {q : Y} (f : X ⟶ Y) (h : f p = q) :
    pointSing X p ⟶ pointSing Y q where
  f := TopCat.toSSet.map f
  hs := by
    change sSetTopAdj.homEquiv _ _ (TopCat.ofHom (ContinuousMap.const _ p)) ≫
      TopCat.toSSet.map f = sSetTopAdj.homEquiv _ _ (TopCat.ofHom (ContinuousMap.const _ q))
    rw [← sSetTopAdj.homEquiv_naturality_right]
    apply congrArg (sSetTopAdj.homEquiv _ _)
    apply TopCat.hom_ext
    apply ContinuousMap.ext
    intro t
    exact h
  hp := SSet.stdSimplex.isTerminalObj₀.hom_ext _ _

variable {J : Type} [PartialOrder J] (D : BasedDiagram J)

end StableAdams.RetractiveCofiber.OrdinarySpanFibre
