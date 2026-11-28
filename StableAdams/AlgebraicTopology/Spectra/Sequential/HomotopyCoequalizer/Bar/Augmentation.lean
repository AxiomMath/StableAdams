module

public import StableAdams.AlgebraicTopology.AdamsConjecture.AdamsOrbit.Bar.CoequalizerComparison
public import StableAdams.AlgebraicTopology.ModelCategory.BousfieldFriedlander.Stable.DerivedMappingSpace
import StableAdams.AlgebraicTopology.Spectra.Sequential.HomotopyCoequalizer.DegreewiseCoequalizer.DisjointImagesOfMono
import StableAdams.AlgebraicTopology.Spectra.Sequential.HomotopyCoequalizer.DegreewiseCoequalizer.Spectrum
import StableAdams.AlgebraicTopology.Spectra.Sequential.HomotopyCoequalizer.DegreewiseCoequalizer.ReducedBarWeakEquivalence
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite Simplicial StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.Spectrum
open StableAdams.SequentialDerivedCoequalizer StableAdams.ArithmeticFractureSquare.ParallelPairModel
open WalkingParallelPair WalkingParallelPairHom

noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace StableAdams.PLocalStableAdamsConjecture.OrbitIndex.Ray

/-- A two-arrow diagram whose degreewise pointed latching maps are monic has
level-weak augmentation from the actual pointed reduced bar to its coequalizer. -/
theorem twoArrowBarAugmentation_levelWeak (X : WalkingParallelPair ⥤ Stable.{1})
    (hm : ∀ k, Mono (PtSSet.toSSet.map ((pairArrow X).f k))) :
    IsLevelWeakEquivalence (twoArrowBarAugmentation X) := by
  intro k
  let _ := hm k
  let F := X ⋙ Spectrum.level k
  let c : Cocone X := Cocone.ofCofork (coequalizer.cofork (X.map left) (X.map right))
  let c' := (Spectrum.level k).mapCocone c
  have hc : c.ι.app one = coequalizer.π (X.map left) (X.map right) := by
    rw [Cocone.ofCofork_ι]
    exact Category.id_comp _
  have h := twoArrowReducedBarCocone_weak F c' (fun n => pairImagesDisjoint_of_pairArrow_mono X k n)
    (fun n => spectrumDegreeCoequalizerIso (X.map left) (X.map right) k n
      (pairImagesDisjoint_of_pairArrow_mono X k n)) (by
        intro n
        change (((c.ι.app one).f k).app n) ≫ _ = _
        rw [hc]
        exact spectrumDegreeCoequalizerIso_projection (X.map left) (X.map right) k n
          (pairImagesDisjoint_of_pairArrow_mono X k n))
  have eq := reducedBarCoconeDiag_eq (c'.whisker pairDown)
    ((twoArrowBarAugmentation X).f k) (fun n σ x =>
      barSpectrumDesc_cell (c.whisker pairDown) k n σ x)
  rw [eq] at h
  exact h

/-- The genuine pointed bar of a monic-latched pair augments by a stable
weak equivalence to the coequalizer of the pair. -/
theorem twoArrowBarAugmentation_weak (X : WalkingParallelPair ⥤ Stable.{1})
    (hm : ∀ k, Mono (PtSSet.toSSet.map ((pairArrow X).f k))) :
    IsStableWeakEquivalence (twoArrowBarAugmentation X) :=
  isStableWeakEquivalence_of_isLevelWeakEquivalence (twoArrowBarAugmentation_levelWeak X hm)

/-- Applied to the actual projective replacement, the bar augmentation is
unconditionally stable weak. -/
theorem replacementBarToDerived_weak (X : WalkingParallelPair ⥤ Stable.{1}) :
    IsStableWeakEquivalence (replacementBarToDerived X) :=
  twoArrowBarAugmentation_weak (replacementFunctor.obj X) (fun k =>
    replacement_pair_mono X k)

/-- The actual pointed nonnegative Adams bar represents the named orbit of Theorem 5.12. -/
def markedOrbitBarIso (p q : ℕ) [Fact p.Prime] [Fact q.Prime] :
    Ho.obj (markedMonoidBar p q) ≅ Ho.obj (homotopyOrbits (fractureAdamsOperation p q) : Spectrum.{1}) :=
  markedOrbitBarIso_of_augmentation_weak p q (replacementBarToDerived_weak (markedPairDiagram p q))

end StableAdams.PLocalStableAdamsConjecture.OrbitIndex.Ray
