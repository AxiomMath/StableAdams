module

public import Mathlib.Topology.Homotopy.HomotopyGroup
public import TauCeti.AlgebraicTopology.Homotopy.Hurewicz.One.Basic
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Degree-one Hurewicz for a path-connected space with abelian fundamental group

`h1HurewiczOfComm`: for a path-connected space `X` and an isomorphism `θ : π₁(X, x) ≃* G` onto a
commutative group, `G` is additively equivalent to `H₁(X; ℤ)`, via
`HurewiczOne.hurewiczHomologyAddEquiv`.
-/

noncomputable section

open CategoryTheory Metric

namespace StableAdams.ConnectiveComplexKTheory.KGeom

/-- **Degree-one Hurewicz for an abelian fundamental group.** -/
def h1HurewiczOfComm {X : Type} [TopologicalSpace X] [PathConnectedSpace X] (x : X) {G : Type} [CommGroup G]
    (θ : HomotopyGroup (Fin 1) X x ≃* G) :
    Additive G ≃+ ((TauCeti.singularChains ℤ).obj (TopCat.of X)).homology 1 :=
  let e : FundamentalGroup X x ≃* G := HomotopyGroup.pi1MulEquivFundamentalGroup.symm.trans θ
  let a : Group.Abelianization (FundamentalGroup X x) ≃* G :=
    e.abelianizationCongr.trans Group.Abelianization.equivOfComm.symm
  (MulEquiv.toAdditive a).symm.trans
    (TauCeti.HurewiczOne.hurewiczHomologyAddEquiv (X := TopCat.of X) x (RingEquiv.refl ℤ))

end StableAdams.ConnectiveComplexKTheory.KGeom
