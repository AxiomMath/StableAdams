module

public import StableAdams.AlgebraicTopology.GammaSpace.Basic
public import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Levelwise connected Γ-spaces

A Γ-space `P` is *levelwise connected* (`IsConnectedG P`) when every `|P(T)|` is path-connected.
-/

open CategoryTheory Limits Opposite Simplicial

universe u

noncomputable section

namespace StableAdams.GammaSpaceHomotopyTheory.GammaSpaceConnectedCover

open StableAdams.GammaSpaceHomotopyTheory.PtSSet

/-- **Levelwise connected Γ-spaces**: every `|P(T)|` is path-connected. -/
def IsConnectedG (P : GammaSpace.{u}) : Prop :=
  ∀ T : FinPt, Subsingleton (ZerothHomotopy |toSSet.obj (P.obj.obj T)|)

end StableAdams.GammaSpaceHomotopyTheory.GammaSpaceConnectedCover
