module

public import StableAdams.AlgebraicTopology.BarConstruction.TwoSidedGrothendieck.FixedObjectBarColumns
import Mathlib.Tactic.Lemma
import StableAdams.AlgebraicTopology.SimplicialSet.Realization.UniverseLift
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Explicit coproducts of simplicial sets over a small index type

Heterogeneous-universe version of the explicit coproducts of `StableAdams.GammaSpaceHomotopyTheory.TwoSidedGrothendieckInvariance.FixedObj`:
for `ι : Type v` and `X : ι → SSet.{w}`, `SigmaSS X` has `k`-simplices `Σ i, (X i)_k` (in
`Type (max v w)`), with the induced maps `sigmaMapSS`; coproducts of weak maps are weak
(`weak_sigmaMapSS`, reduced to `TwoSidedGrothendieckInvariance.FixedObj.weak_sigmaMapSS` by reindexing along `ULift`). Used by the
universe-general effective filtration, whose index types (`Lists n p`) stay in
`Type` while the labels live in `SSet.{u}`.
-/

open CategoryTheory Limits Opposite Simplicial

universe v w

namespace StableAdams.GammaSpaceHomotopyTheory.UniverseGeneralGammaRectification

variable {ι : Type v}

/-- The explicit coproduct `k ↦ Σ i, (X i)_k`. -/
def SigmaSS (X : ι → SSet.{w}) : SSet.{max v w} where
  obj k := Σ i, (X i).obj k
  map θ := TypeCat.ofHom fun e => ⟨e.1, (X e.1).map θ e.2⟩
  map_id k := by
    refine ConcreteCategory.hom_ext _ _ fun e => ?_
    exact Sigma.ext rfl (heq_of_eq (Functor.map_id_apply (X e.1) _ e.2))
  map_comp θ θ' := by
    refine ConcreteCategory.hom_ext _ _ fun e => ?_
    exact Sigma.ext rfl (heq_of_eq (Functor.map_comp_apply (X e.1) θ θ' e.2))

/-- The induced map of explicit coproducts. -/
def sigmaMapSS {X Y : ι → SSet.{w}} (f : ∀ i, X i ⟶ Y i) : SigmaSS X ⟶ SigmaSS Y where
  app k := TypeCat.ofHom fun e => ⟨e.1, (f e.1).app k e.2⟩
  naturality k k' θ := by
    refine ConcreteCategory.hom_ext _ _ fun e => ?_
    change (⟨e.1, (f e.1).app k' ((X e.1).map θ e.2)⟩ : Σ i, (Y i).obj k') =
      ⟨e.1, (Y e.1).map θ ((f e.1).app k e.2)⟩
    exact Sigma.ext rfl (heq_of_eq (ConcreteCategory.congr_hom ((f e.1).naturality θ) e.2))

/-- Reindexing along `ULift`: the heterogeneous coproduct is the coproduct `TwoSidedGrothendieckInvariance.FixedObj.SigmaSS` of the
`ULift`-indexed family of `ULift`ed values. -/
def sigmaReindex (X : ι → SSet.{w}) :
    SigmaSS X ≅ TwoSidedGrothendieckInvariance.FixedObj.SigmaSS (fun i : ULift.{max v w} ι =>
      SSet.uliftFunctor.{max v w}.obj (X i.down)) :=
  NatIso.ofComponents (fun k => Equiv.toIso
    { toFun := fun e => ⟨ULift.up e.1, ULift.up e.2⟩
      invFun := fun e => ⟨e.1.down, e.2.down⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }) fun _ => rfl

lemma sigmaReindex_naturality {X Y : ι → SSet.{w}} (f : ∀ i, X i ⟶ Y i) :
    sigmaMapSS f ≫ (sigmaReindex Y).hom = (sigmaReindex X).hom ≫
      TwoSidedGrothendieckInvariance.FixedObj.sigmaMapSS (fun i => SSet.uliftFunctor.{max v w}.map (f i.down)) := rfl

/-- **Coproducts of weak maps are weak.** -/
theorem weak_sigmaMapSS {X Y : ι → SSet.{w}} (f : ∀ i, X i ⟶ Y i)
    (hf : ∀ i, SSetW.IsWeakEquivalence (f i)) : SSetW.IsWeakEquivalence (sigmaMapSS f) := by
  refine TwoSidedGrothendieckInvariance.FixedObj.weak_of_conj (sigmaReindex X) (sigmaReindex Y)
    (sigmaReindex_naturality f) (TwoSidedGrothendieckInvariance.FixedObj.weak_sigmaMapSS _ fun i => ?_)
  exact MixedVarianceBarComparison.ULiftReal.isWeakEquivalence_ulift.{max v w} (f i.down) (hf i.down)

end StableAdams.GammaSpaceHomotopyTheory.UniverseGeneralGammaRectification
