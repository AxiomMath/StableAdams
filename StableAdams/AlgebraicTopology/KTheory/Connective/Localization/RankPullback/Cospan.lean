module

public import StableAdams.AlgebraicTopology.KTheory.Connective.Localization.RankPullback.CoefficientMap
public import StableAdams.AlgebraicTopology.KTheory.Connective.StableModelSpectrum
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The actual rank cospan and its homotopy pullback `C = k ×ʰ_{H R} Hℤ`

In the actual Bousfield–Friedlander stable model `SpQ = QLoc stableData` (`SequentialStableModelStructure.stableModelCategory`), with its
chosen functorial (trivial cofibration, fibration) factorization `qLocFactTrivCof` and its right properness
(`TwoSidedNerveBarComparison.QLocalModel.isRightProper`):

* `weakEquivalence_iff_stable`: weak equivalences of `SpQ` are the stable weak equivalences;
* **`rankPb a c = k ×ʰ_{H R} Hℤ`** (`ProperModelDerivedPullback.hPullback`) for any `a : k ⟶ H R` and the actual coefficient
  `coefMap c : Hℤ ⟶ H R`, with its first projection **`rankPbFst`** to `k`;
* **`rankPbCmp e w : kuLoc L ⟶ rankPb a c`**, the comparison from the actual componentwise-localized source along
  a strict square `e ≫ a = kuLocToHZ ≫ coefMap c` (`ProperModelDerivedPullback.comparison`), with **`rankPbCmp_fst`**;
  **`IsRankCartesian e w`**: the square is homotopy cartesian (`ProperModelDerivedPullback.IsHomotopyCartesian`), equivalently
  **`isRankCartesian_iff`** the comparison is a stable weak equivalence.
-/

open CategoryTheory Limits MorphismProperty HomotopicalAlgebra StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.MonoidGamma StableAdams.ConnectiveComplexKTheory.HZ
  StableAdams.ConnectiveComplexKTheory.KGeom StableAdams.GammaSpaceHomotopyTheory.StableDerivedMappingSpace StableAdams.GammaSpaceHomotopyTheory.ProperModelDerivedPullback StableAdams.GammaSpaceHomotopyTheory.SequentialStableModelStructure StableAdams.GammaSpaceHomotopyTheory.StablePushoutMayerVietoris
  StableAdams.ConnectiveComplexKTheory.HZ.Postnikov

noncomputable section

namespace StableAdams.AlgebraicPermutativeCategories.RankLocal

attribute [local instance] StrictSequentialSpectrumModel.StrictModel.strictModel SequentialStableModelStructure.stableModelCategory

instance stableRightProper : ProperModelDerivedPullback.IsRightProper SpQ.{0} :=
  TwoSidedNerveBarComparison.QLocalModel.isRightProper stableData_A4 stableData_A5 stableData_A6

/-- The chosen functorial (trivial cofibration, fibration) factorization of the stable model. -/
abbrev stF : FunctorialFactorizationData (trivialCofibrations SpQ.{0}) (fibrations SpQ.{0}) :=
  qLocFactTrivCof stableData stableData_A4 stableData_A5 stableData_A6

/-- Weak equivalences of the stable model are the stable weak equivalences. -/
theorem weakEquivalence_iff_stable {E F : SpQ.{0}} (f : E ⟶ F) :
    WeakEquivalence f ↔ Spectrum.IsStableWeakEquivalence (f : (E : Spectrum.{0}) ⟶ F) :=
  (weakEquivalence_iff f).trans (wQ_iff f)

variable {R : Type} [AddCommGroup R] (c : ℤ →+ R) {k : SpQ.{0}} (a : k ⟶ spQ (HR R))

/-- The coefficient leg in `SpQ`. -/
abbrev coefQ : spQ HZ ⟶ spQ (HR R) := spQMap (coefMap c)

/-- **The homotopy pullback `C = k ×ʰ_{H R} Hℤ` of the rank cospan.** -/
abbrev rankPb : SpQ.{0} := hPullback stF a (coefQ c)

/-- Its first projection to `k`. -/
abbrev rankPbFst : rankPb c a ⟶ k := pullback.fst _ _

variable {L : SSet.{0} ⥤ SSet.{0}}

/-- The integral rank in `SpQ`. -/
abbrev rankQ (L : SSet.{0} ⥤ SSet.{0}) : spQ (kuLoc L) ⟶ spQ HZ := spQMap (kuLocToHZ L)

/-- **The comparison from the componentwise-localized source** along a strict rank square. -/
abbrev rankPbCmp (e : spQ (kuLoc L) ⟶ k) (w : e ≫ a = rankQ L ≫ coefQ c) : spQ (kuLoc L) ⟶ rankPb c a :=
  comparison stF a (coefQ c) e (rankQ L) w

theorem rankPbCmp_fst (e : spQ (kuLoc L) ⟶ k) (w : e ≫ a = rankQ L ≫ coefQ c) :
    rankPbCmp c a e w ≫ rankPbFst c a = e :=
  comparison_fst _ _ _ _ _ _

/-- **The rank square is homotopy cartesian.** -/
def IsRankCartesian (e : spQ (kuLoc L) ⟶ k) (w : e ≫ a = rankQ L ≫ coefQ c) : Prop :=
  IsHomotopyCartesian stF a (coefQ c) e (rankQ L) w

theorem isRankCartesian_iff (e : spQ (kuLoc L) ⟶ k) (w : e ≫ a = rankQ L ≫ coefQ c) :
    IsRankCartesian c a e w ↔ Spectrum.IsStableWeakEquivalence (rankPbCmp c a e w : (kuLoc L : Spectrum.{0}) ⟶ _) :=
  (weakEquivalence_iff _).symm.trans (weakEquivalence_iff_stable _)

end StableAdams.AlgebraicPermutativeCategories.RankLocal
