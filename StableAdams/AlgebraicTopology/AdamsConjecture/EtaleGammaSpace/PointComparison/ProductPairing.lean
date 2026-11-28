module

public import StableAdams.AlgebraicTopology.AdamsConjecture.EtaleGammaSpace.PointComparison.Basic
public import StableAdams.AlgebraicGeometry.EtaleHomotopy.ComplexPoints.NaturalPairing
public import StableAdams.AlgebraicTopology.Completion.Product.Pairing
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The Bousfield–Kan product pairing as the `ProductPairing` of the prescribed `η`

The pairing of `StableAdams.ArithmeticFractureSquare.Totalization` is reused:

* `completionPP₀ p : ProductPairing (completionFunctor₀ p)` from the literal `𝔽_p = ZMod p`
  universe-zero pairing `completionPairing₀` and its naturality `completionPairing₀_natural`;
* `ProductPairing.toNatural`: the bridge `NaturalPairing` (its naturality has the opposite
  orientation), and **`eta_eq_bridge_etaH`**: the prescribed `PointsToEtaleType.eta` is literally the
  bridge comparison `StableAdams.ComplexPointsEtaleComparison.etaH`.

No weak-equivalence, Kan, or holim-invariance property of the completion is used or asserted here.
-/

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite MonoidalCategory MonoidalClosed

namespace StableAdams.AlgebraicPermutativeCategories

namespace PointsToEtaleType

open StableAdams.EtaleHomotopyType StableAdams.ArithmeticFractureSquare.Totalization

/-- The bridge pairing of a `ProductPairing` (naturality reversed). -/
def ProductPairing.toNatural {C : SSet.{u} ⥤ SSet.{u}} (pp : ProductPairing C) :
    StableAdams.ComplexPointsEtaleComparison.NaturalPairing C where
  μ := pp.pair
  naturality f g := (pp.natural f g).symm

variable (p : ℕ) [Fact p.Prime]

/-- **The literal `𝔽_p` completion pairing**, universe `0`. -/
noncomputable def completionPP₀ : ProductPairing (completionFunctor₀ p) where
  pair := completionPairing₀ p
  natural f g := completionPairing₀_natural p f g

variable {k Ω : Type u} [Field k] [IsAlgClosed k] [Field Ω] {C : SSet.{u} ⥤ SSet.{u}}

/-- **The prescribed `η` is the bridge comparison.** -/
theorem eta_eq_bridge_etaH (pp : ProductPairing C) (X : SimplicialObject Scheme.{u})
    (π : X ⟶ (SimplicialObject.const Scheme.{u}).obj (Spec (.of k))) [∀ n, IsLocallyNoetherian (X.obj (op n))] :
    eta (Ω := Ω) pp X π = StableAdams.ComplexPointsEtaleComparison.etaH Ω C pp.toNatural X π := by
  unfold eta etaRaw pairDisc StableAdams.ComplexPointsEtaleComparison.etaH StableAdams.ComplexPointsEtaleComparison.etaPair
  rw [tensorHom_id]
  rfl

end PointsToEtaleType

end StableAdams.AlgebraicPermutativeCategories
