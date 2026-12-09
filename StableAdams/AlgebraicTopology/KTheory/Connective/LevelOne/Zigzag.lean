module

public import StableAdams.AlgebraicTopology.KTheory.Connective.LevelOne.GeneralLinearBarCoproduct
public import StableAdams.AlgebraicTopology.ModelCategory.KanQuillen.Coproduct
public import StableAdams.AlgebraicTopology.KTheory.Connective.OrthogonalProjectionGammaSpace
import StableAdams.AlgebraicTopology.KTheory.Connective.OrthogonalProjectionLevelOne
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The level-one comparison `KGeom(𝟏) ≃ orthGamma(𝟏)` through the classifying zigzag

* `sigmaMap_eq`: the summandwise map of tagged unions used here is definitionally
  `StableAdams.ArithmeticFractureSquare.SimplicialModel.sigmaSSetMap`;
* `isWeakEquivalence_sigmaMap'`: summandwise weak equivalences give a weak equivalence
  (`isWeakEquivalence_sigmaSSetMap`);
* **`levelOneZigzag`**: the explicit zigzag of Kan–Quillen weak equivalences and isomorphisms
  `KGeom(𝟏) ≅ ∐ₙ singBar U(n) ← ∐ₙ W_n → ∐ₙ Sing G∞(n) ≅ orthGamma(𝟏)`, the middle legs being the summandwise
  `bundleProj` and `rightLeg` of `classifyingComparison`.
-/

noncomputable section

open CategoryTheory Opposite Simplicial StableAdams.SectionedFibrationClassification StableAdams.GammaSpaceHomotopyTheory

namespace StableAdams.ConnectiveComplexKTheory.KGeom

theorem sigmaMap_eq {X Y : ℕ → SSet.{0}} (f : ∀ n, X n ⟶ Y n) :
    (sigmaMap f : sigmaSSet X ⟶ sigmaSSet Y) = (StableAdams.ArithmeticFractureSquare.SimplicialModel.sigmaSSetMap f : StableAdams.ArithmeticFractureSquare.SimplicialModel.sigmaSSet X ⟶ _) := rfl

/-- Summandwise weak equivalences give a weak equivalence of tagged unions. -/
theorem isWeakEquivalence_sigmaMap' {X Y : ℕ → SSet.{0}} (f : ∀ n, X n ⟶ Y n)
    (hf : ∀ n, SSetW.IsWeakEquivalence (f n)) : SSetW.IsWeakEquivalence (sigmaMap f) := by
  rw [sigmaMap_eq]
  exact StableAdams.ArithmeticFractureSquare.SimplicialModel.isWeakEquivalence_sigmaSSetMap f hf

/-- The tagged union of the frame-action nerves. -/
abbrev WSig : SSet.{0} := sigmaSSet fun n => (frameAction n).actionCat.singNerve

/-- The summandwise left leg `∐ W_n → ∐ singBar U(n)`. -/
abbrev leftSig : WSig ⟶ sigmaSSet (fun n => singBar (UG (Fin n))) := sigmaMap fun n => bundleProj (frameAction n)

/-- The summandwise right leg `∐ W_n → ∐ Sing G∞(n)`. -/
abbrev rightSig : WSig ⟶ sigmaSSet (fun n => TopCat.toSSet.obj (TopCat.of (Ginf n))) := sigmaMap rightLeg

/-- **The level-one comparison**: an explicit zigzag `KGeom(𝟏) ≅ ∐ singBar U(n) ← ∐ W_n → ∐ Sing G∞(n) ≅
orthGamma(𝟏)` whose middle legs are Kan–Quillen weak equivalences. -/
theorem levelOneZigzag :
    Nonempty (PtSSet.toSSet.obj (KGeom.obj.obj (FinPt.of 1)) ≅ sigmaSSet (fun n => singBar (UG (Fin n)))) ∧
      SSetW.IsWeakEquivalence leftSig ∧ SSetW.IsWeakEquivalence rightSig ∧
      Nonempty (PtSSet.toSSet.obj (orthGamma.obj.obj (FinPt.of 1)) ≅
        sigmaSSet (fun n => TopCat.toSSet.obj (TopCat.of (Ginf n)))) :=
  ⟨⟨kgeomOneIso⟩, isWeakEquivalence_sigmaMap' _ fun n => (classifyingComparison n).1,
    isWeakEquivalence_sigmaMap' _ fun n => (classifyingComparison n).2, ⟨orthOneIso⟩⟩

end StableAdams.ConnectiveComplexKTheory.KGeom
