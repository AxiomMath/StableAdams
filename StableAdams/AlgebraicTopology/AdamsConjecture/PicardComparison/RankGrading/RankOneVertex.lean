module

public import StableAdams.AlgebraicTopology.GammaSpace.Permutative.TensorByObject
public import StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.Zigzag.Augmentation
public import StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.EvenDegree.StableLegs
public import StableAdams.Tactic.Extensions

@[expose] public section

noncomputable section

open CategoryTheory Opposite Simplicial SSet StableAdams.GammaSpaceHomotopyTheory StableAdams.SectionedFibrationClassification.CBar
open StableAdams.McDuffSegalGroupCompletion StableAdams.ConnectiveComplexKTheory.MayGamma StableAdams.ConnectiveComplexKTheory.ContData
open StableAdams.GammaSpaceHomotopyTheory.SegalSpectrification.CoherentGamma StableAdams.GammaSpaceHomotopyTheory.SpectrificationSegalCondition

namespace StableAdams.EvenPicardSpectrum.MayRectification

variable (p : ℕ) [Fact p.Prime]

private abbrev X := singularLocalTwoSphere p
private abbrev A := sphereMayOperatorBarGamma p
private abbrev d₀ := op ⦋0⦌

/-- The arity-one simplicial map of the actual May augmentation. -/
abbrev originalMayUnaryAugmentation : (A p).level 1 ⟶ (mayZeroSectionGamma (X p)).level 1 :=
  PtSSet.toSSet.map ((mayOperatorBarAugmentation (X p)).hom.app (FinPt.of 1))

theorem originalMayUnaryAugmentation_weak : SSetW.IsWeakEquivalence (originalMayUnaryAugmentation p) :=
  mayOperatorBarAugmentation_levelWeak (X p) (FinPt.of 1)

theorem originalMayRankOneVertex_exists :
    ∃ v : (A p).level 1 _⦋0⦌,
      (originalMayUnaryAugmentation p).app d₀ v = mayZeroSectionGammaRankOneVertex (X p) := by
  let w := mayZeroSectionGammaRankOneVertex (X p)
  obtain ⟨c, hc⟩ := (originalMayUnaryAugmentation_weak p).bijective_mapπ₀.2 (SSet.π₀.mk w)
  obtain ⟨v, rfl⟩ := SSet.π₀.mk_surjective c
  exact ⟨v, mayZeroSectionGammaVertexComponent_injective (X p) hc⟩

/-- A vertex of the rectified source over the literal rank-one identity. -/
def originalMayRankOneVertex : (A p).level 1 _⦋0⦌ :=
  Classical.choose (originalMayRankOneVertex_exists p)

theorem originalMayRankOneVertex_aug :
    (originalMayUnaryAugmentation p).app d₀ (originalMayRankOneVertex p) =
      mayZeroSectionGammaRankOneVertex (X p) :=
  Classical.choose_spec (originalMayRankOneVertex_exists p)

end StableAdams.EvenPicardSpectrum.MayRectification
