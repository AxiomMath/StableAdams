module

public import StableAdams.AlgebraicTopology.Quasicategory.Rectification.Basic
import Mathlib.Tactic.Lemma
import StableAdams.AlgebraicTopology.ModelCategory.KanQuillen.Anodyne
import StableAdams.AlgebraicTopology.SimplicialSet.Cardinality.WeakMonoDeformation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Weak subcomplex inclusions over `N B`

For `p : Y → N B`, `W ⊆ Y` lies weakly in `Y` (`WLY W`) when every image `LBsub W (b) ⊆ L_B Y (b)` is a weak
inclusion; this is `W → Y ∈ W_L`. It is stable under directed unions and under adjoining `V` with `W ∩ V → V` in
`W_L` (pushout of a weak monomorphism, i.e. of an anodyne extension).
-/

open CategoryTheory Limits Simplicial Opposite MorphismProperty

namespace StableAdams.SectionedFibrationClassification

universe u

namespace KanFill

open SSet CommaRect StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.KanQuillen

variable {B : Type u} [SmallCategory B] {Y : SSet.{u}} (p : Y ⟶ nerve B)

/-- The comparison isomorphism `L_B W (b) ≅ LBsub W (b)`. -/
noncomputable abbrev eW (W : Y.Subcomplex) (b : B) := Subcomplex.toRange (LBf (p' := p) W.ι rfl b)

/-- A weak monomorphism has weak pushouts. -/
lemma weak_of_isPushout {P Q R S : SSet.{u}} {t : P ⟶ Q} {l : P ⟶ R} {r : Q ⟶ S} {d : R ⟶ S}
    (sq : IsPushout t l r d) [Mono l] (hl : SSetW.IsWeakEquivalence l) : SSetW.IsWeakEquivalence r := by
  have ha : anodyneExtensions l := anodyne_of_mono_weak l hl
  have hr : anodyneExtensions r := anodyneExtensions.of_isPushout sq ha
  exact anodyneExtensions_le_weakEquivalences _ hr

end KanFill

end StableAdams.SectionedFibrationClassification
