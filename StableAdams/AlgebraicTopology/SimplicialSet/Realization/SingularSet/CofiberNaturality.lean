module

public import StableAdams.AlgebraicTopology.SimplicialSet.Realization.SingularSet.Cofiber
public import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The induced map of quotients for a map of pairs

For a continuous `f : T ⟶ T'` with `f(A) ⊆ A'`, `qMap : T/A ⟶ T'/A'` is the induced map of ordinary
quotients (`pushMap`). It commutes with the quotient maps (`qMap_quotMap`) and carries the quotient
point to the quotient point (`qMap_pt`).
-/

open CategoryTheory Limits MonoidalCategory Simplicial Set
open StableAdams.ArithmeticFractureSquare.RetBar StableAdams.ArithmeticFractureSquare.NDR StableAdams.SimplicialSpaceRealization
open StableAdams.ArithmeticFractureSquare.StrictFibreGluing StableAdams.RetractiveCofiber.RetractiveSpanBar StableAdams.RetractiveCofiber.OrdinarySpanFibre
open scoped ZeroObject

set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace StableAdams.ConnectiveComplexKTheory.CWTransport

variable {T T' : TopCat.{0}} {A : Set T} {A' : Set T'} {p : T} {p' : T'} (hp : p ∈ A) (hp' : p' ∈ A')
  (f : T ⟶ T') (hf : MapsTo f A A') (hfp : f p = p')

/-- **The actual induced map of ordinary quotients** `T/A ⟶ T'/A'`. -/
def qMap : quot T A ⟶ quot T' A' :=
  TopCat.ofHom (pushMap (collapseAttach T A) (collapseAttach T' A') (ContinuousMap.id _) f.hom hf (fun _ => rfl))

theorem qMap_quotMap : quotMap T A ≫ qMap f hf = f ≫ quotMap T' A' := rfl

theorem qMap_pt : qMap f hf (quotPt T A) = quotPt T' A' := rfl

variable (q : ℕ)

end StableAdams.ConnectiveComplexKTheory.CWTransport
