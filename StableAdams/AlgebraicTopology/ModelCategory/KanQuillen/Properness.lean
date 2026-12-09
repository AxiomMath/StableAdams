module

public import StableAdams.AlgebraicTopology.ModelCategory.BousfieldFriedlander.Localization.Rectification
public import StableAdams.AlgebraicTopology.ModelCategory.KanQuillen.ModelStructure
import StableAdams.AlgebraicTopology.SimplicialSet.KanFibration.BaseChange
import StableAdams.AlgebraicTopology.ModelCategory.KanQuillen.WeakEquivalenceComparison
import StableAdams.AlgebraicTopology.SimplicialSet.WeakHomotopyEquivalence.PushoutGluing
import StableAdams.AlgebraicTopology.SimplicialSet.Realization.SingularSet.RealizationReplacement
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Properness of the Kan–Quillen model structure

* `isWeakEquivalence_of_isPullback_fibration`: in a
  pullback square of simplicial sets, the pullback of a weak equivalence along a Kan fibration
  is a weak equivalence. No Kan hypothesis on the objects. Proof via `Q = R_o L_o`, which
  preserves the pullback and the fibration, detects weak equivalences by Riou's `W`, and lands
  in Kan complexes, where the Kan base-change lemma applies.
* instances `ProperModelDerivedPullback.IsRightProper SSet` and `ProperModelDerivedPullback.IsLeftProper SSet` for
  `KanQuillen.modelCategory`.
-/

open CategoryTheory Limits HomotopicalAlgebra Simplicial

universe u

namespace StableAdams.GammaSpaceHomotopyTheory.PuncturedCellRetraction

open SSet SSet.modelCategoryQuillen StableAdams.GammaSpaceHomotopyTheory.ProperModelDerivedPullback

/-- **Right properness of the Kan–Quillen structure**.
For a pullback square `P = E ×_Y X` with `f : X ⟶ Y` a weak equivalence and `p : E ⟶ Y` a Kan
fibration, the projection `P ⟶ E` is a weak equivalence. -/
theorem isWeakEquivalence_of_isPullback_fibration {P X Y E : SSet.{u}} {fst : P ⟶ X}
    {snd : P ⟶ E} {f : X ⟶ Y} {p : E ⟶ Y} (h : IsPullback fst snd f p)
    (hf : SSetW.IsWeakEquivalence f) [Fibration p] : SSetW.IsWeakEquivalence snd := by
  rw [← SimplicialModelFunctionComplex.legacyWSSet_iff_isWeakEquivalence] at hf ⊢
  change Models.Riou.W (Qo.map f) at hf
  change Models.Riou.W (Qo.map snd)
  have hQ : IsPullback (Qo.map snd) (Qo.map fst) (Qo.map p) (Qo.map f) :=
    Qo.map_isPullback h.flip
  have : Fibration (Qo.map p) := fibration_Qo_map p
  have hfw : SSetW.IsWeakEquivalence (Qo.map f) := (SimplicialModelFunctionComplex.riouW_iff_isWeakEquivalence _).1 hf
  have hb := KanQuillen.kan_baseChange_weakEquivalence (Qo.map p) (Qo.map f) hfw
  have e : hQ.isoPullback.hom ≫ pullback.fst (Qo.map p) (Qo.map f) = Qo.map snd :=
    hQ.isoPullback_hom_fst
  rw [SimplicialModelFunctionComplex.riouW_iff_isWeakEquivalence, ← e]
  exact (SSetW.isWeakEquivalence_of_isIso _).comp hb

attribute [local instance] KanQuillen.modelCategory

/-- The Kan–Quillen model structure is right proper. -/
instance isRightProper : IsRightProper SSet.{u} where
  weakEquivalence_of_isPullback {P X Y B fst snd f g} h hf hg := by
    rw [KanQuillen.weakEquivalence_iff] at hf ⊢
    exact isWeakEquivalence_of_isPullback_fibration h hf

/-- The Kan–Quillen model structure is left proper. -/
instance isLeftProper : IsLeftProper SSet.{u} where
  weakEquivalence_of_isPushout {A B X P t l r b} h ht hl := by
    rw [KanQuillen.weakEquivalence_iff] at ht ⊢
    have : Mono l := (modelCategoryQuillen.cofibration_iff l).1 hl
    exact SimplicialModelFunctionComplex.isWeakEquivalence_of_isPushout_of_mono h.flip ht

end StableAdams.GammaSpaceHomotopyTheory.PuncturedCellRetraction
