module

public import StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.RankGrading.RankFiber
public import StableAdams.AlgebraicTopology.SimplicialSet.WeakHomotopyEquivalence.Partition
public import StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.RankGrading.Subdivision.Augmentation
public import StableAdams.Tactic.Extensions
public import StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.HomologyStabilization.RankAugmentation

@[expose] public section

open CategoryTheory StableAdams.GammaSpaceHomotopyTheory StableAdams.SectionedFibrationClassification StableAdams.SectionedFibrationClassification.OpTot
open StableAdams.ConnectiveComplexKTheory.GammaSpaceRigidSections StableAdams.ConnectiveComplexKTheory.MayGamma StableAdams.SectionedFibrationClassification.BFGamma StableAdams.SectionedFibrationClassification.CBar

noncomputable section
namespace StableAdams.EvenPicardSpectrum.MayRectification

variable (p : ℕ) [Fact p.Prime]
private abbrev X := singularLocalTwoSphere p
private abbrev S := nativeMayLabelSubdivision (X p) 1
private abbrev f : S p ⟶ originalMayUnary p := nativeMaySubdivisionInclude (X p) 1

private def ranks : Partition (originalMayUnary p) (ULift.{1} ℕ) where
  P k := { obj := fun K => {s | originalMayUnaryGrade p K s = k.down}
           map := fun g _ h => (originalMayUnaryGrade_map p g _).trans h }
  cover K s := ⟨⟨originalMayUnaryGrade p K s⟩, rfl⟩
  disj _ _ _ _ hi hj := ULift.ext (hi.symm.trans hj)

private def subRanks : Partition (S p) (ULift.{1} ℕ) where
  P k := ((ranks p).P k).preimage (f p)
  cover K s := (ranks p).cover K ((f p).app K s)
  disj K s i j hi hj := (ranks p).disj K ((f p).app K s) i j hi hj

abbrev nativeMaySubdivisionGrade (k : ℕ) := ((subRanks p).P (ULift.up k)).toSSet

def nativeMaySubdivisionGradeInclude (k : ℕ) :
    nativeMaySubdivisionGrade p k ⟶ originalMayUnaryFiber p k :=
  restrict (subRanks p) (ranks p) (f p) (fun _ _ _ h => h) (ULift.up k)

theorem nativeMaySubdivisionGradeInclude_weak (k : ℕ) :
    SSetW.IsWeakEquivalence (nativeMaySubdivisionGradeInclude p k) :=
  restrict_weak (subRanks p) (ranks p) (f p) (fun _ _ _ h => h)
    (nativeMaySubdivisionInclude_weak (X p) 1) (ULift.up k)

theorem nativeMaySubdivisionGradeRight (k : ℕ) :
    nativeMaySubdivisionGradeInclude p k ≫ originalMayStrictEvenUnaryFiberMap p k ≫
        strictEvenRankUnaryFiberInclusion p (ULift.up (Int.ofNat k)) =
      ((subRanks p).P (ULift.up k)).ι ≫ f p ≫ originalMayStrictEvenUnary p := rfl

end StableAdams.EvenPicardSpectrum.MayRectification
