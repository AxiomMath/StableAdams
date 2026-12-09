module

public import Mathlib.AlgebraicTopology.SimplicialSet.KanComplex
public import Mathlib.CategoryTheory.Sites.LocalSite
public import StableAdams.AlgebraicTopology.ModelCategory.KanQuillen.KeyFacts
import Mathlib.Tactic.Lemma
import StableAdams.AlgebraicTopology.ModelCategory.KanQuillen.ModelStructure
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Kan–Quillen trivial fibrations

With the Kan–Quillen model structure `StableAdams.GammaSpaceHomotopyTheory.KanQuillen.modelCategory` (cofibrations the
monomorphisms, fibrations `J.rlp`, weak equivalences `SSetW.IsWeakEquivalence`):

* a map with the right lifting property against all monomorphisms (equivalently all boundary
  inclusions) is an actual trivial fibration, i.e. a Kan fibration and a weak equivalence;
* conversely a Kan fibration which is a weak equivalence lifts against every monomorphism;
* for a Kan complex `K`, `K → ∗` is a weak equivalence iff it lifts against every boundary inclusion.

Applied to `EqArr(Y) → Y`, this completes `quasicategory-powers-and-equivalence-arrow-evaluations`.
-/

open CategoryTheory Limits MorphismProperty HomotopicalAlgebra Simplicial

namespace StableAdams.SectionedFibrationClassification

universe u

namespace KQ

open StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.KanQuillen SSet SSet.modelCategoryQuillen

/-- Lifting against all monomorphisms is lifting against the boundary inclusions. -/
lemma rlp_mono_iff {X Y : SSet.{u}} (p : X ⟶ Y) : (monomorphisms SSet.{u}).rlp p ↔ I.rlp p := by
  rw [rlp_monomorphisms]

/-- **A map lifting against all monomorphisms is a Kan–Quillen trivial fibration.** -/
theorem trivialFibration_of_rlp_mono {X Y : SSet.{u}} (p : X ⟶ Y) (hp : (monomorphisms SSet.{u}).rlp p) :
    J.rlp p ∧ SSetW.IsWeakEquivalence p :=
  rlp_I_le_trivialFibrations _ ((rlp_mono_iff p).1 hp)

/-- **A Kan fibration which is a weak equivalence lifts against every monomorphism.** -/
theorem rlp_mono_of_trivialFibration {X Y : SSet.{u}} (p : X ⟶ Y) (hJ : J.rlp p)
    (hW : SSetW.IsWeakEquivalence p) : (monomorphisms SSet.{u}).rlp p :=
  (rlp_mono_iff p).2 (keyFacts.trivialFibration_of_fibration p hJ hW)

/-- **Trivial fibrations are exactly the maps lifting against all monomorphisms.** -/
theorem trivialFibration_iff {X Y : SSet.{u}} (p : X ⟶ Y) :
    (J.rlp p ∧ SSetW.IsWeakEquivalence p) ↔ (monomorphisms SSet.{u}).rlp p :=
  ⟨fun h => rlp_mono_of_trivialFibration p h.1 h.2, trivialFibration_of_rlp_mono p⟩

/-- In the model-category language of `modelCategory`. -/
theorem fibration_weakEquivalence_iff {X Y : SSet.{u}} (p : X ⟶ Y) :
    (Fibration p ∧ WeakEquivalence p) ↔ (monomorphisms SSet.{u}).rlp p := by
  rw [weakEquivalence_iff, ← trivialFibration_iff, fibration_iff]

/-- **A Kan complex is weakly contractible iff `K → ∗` lifts against every boundary inclusion.** -/
theorem kan_toTerminal_weak_iff (K : SSet.{u}) [KanComplex K] {T : SSet.{u}} (hT : IsTerminal T) :
    SSetW.IsWeakEquivalence (hT.from K) ↔ ∀ n : ℕ, HasLiftingProperty (∂Δ[n] : (Δ[n] : SSet.{u}).Subcomplex).ι (hT.from K) := by
  have hJ : J.rlp (hT.from K) := by
    rw [← fibration_iff]
    exact (isFibrant_iff_of_isTerminal (hT.from K) hT).1 inferInstance
  constructor
  · intro hW n
    exact keyFacts.trivialFibration_of_fibration _ hJ hW _ ⟨n⟩
  · intro h
    refine (rlp_I_le_trivialFibrations _ ?_).2
    rintro _ _ _ ⟨n⟩
    exact h n

/-- The same with the chosen terminal object. -/
theorem kan_terminal_weak_iff (K : SSet.{u}) [KanComplex K] :
    SSetW.IsWeakEquivalence (terminal.from K) ↔
      ∀ n : ℕ, HasLiftingProperty (∂Δ[n] : (Δ[n] : SSet.{u}).Subcomplex).ι (terminal.from K) :=
  kan_toTerminal_weak_iff K terminalIsTerminal

end KQ

end StableAdams.SectionedFibrationClassification
