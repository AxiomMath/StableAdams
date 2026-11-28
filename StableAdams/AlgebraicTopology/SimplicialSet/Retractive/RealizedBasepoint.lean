module

public import Mathlib.AlgebraicTopology.SimplicialSet.TopAdj
public import StableAdams.AlgebraicTopology.HomotopyLimit.RetractiveBar.Basic
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory Limits Simplicial Opposite Topology Set
open StableAdams.ArithmeticFractureSquare.RetBar
noncomputable section
namespace StableAdams.RetractiveCofiber.OrdinaryFibreBar

variable {ι : Type} (F : ι → Ret (Δ[0] : SSet.{0}))

abbrev realizedWedgePoint (i : ι) := SSet.toTop.map (F i).s
  (default : SSet.toTop.obj (Δ[0] : SSet.{0}))

end StableAdams.RetractiveCofiber.OrdinaryFibreBar
