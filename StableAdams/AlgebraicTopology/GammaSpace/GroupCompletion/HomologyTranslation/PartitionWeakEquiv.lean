module

public import StableAdams.AlgebraicTopology.SimplicialSet.WeakHomotopyEquivalence.Partition
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import Mathlib.Data.Sym.Sym2.Init
import Mathlib.Tactic.Measurability.Init
import Mathlib.Tactic.NormNum.GCD

@[expose] public section

open CategoryTheory StableAdams.GammaSpaceHomotopyTheory StableAdams.SectionedFibrationClassification.OpTot

noncomputable section
namespace StableAdams.EvenPicardSpectrum

universe u
variable {A B : SSet.{u}} {I : Type u}

/-- Restriction of a weak map along matching simplicial grading fibres. -/
theorem gradedPullback_weak (P : Partition A I) (Q : Partition B I) (f : A ⟶ B)
    (h : ∀ i K s, s ∈ (P.P i).obj K → f.app K s ∈ (Q.P i).obj K)
    (hf : SSetW.IsWeakEquivalence f) (i : I) {g : (P.P i).toSSet ⟶ (Q.P i).toSSet}
    (hg : g ≫ (Q.P i).ι = (P.P i).ι ≫ f) : SSetW.IsWeakEquivalence g := by
  have he : g = restrict P Q f h i := (cancel_mono (Q.P i).ι).1 hg
  exact he ▸ restrict_weak P Q f h hf i

end StableAdams.EvenPicardSpectrum
