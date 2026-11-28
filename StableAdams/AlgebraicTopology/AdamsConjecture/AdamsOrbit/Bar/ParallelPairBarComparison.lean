module

import all StableAdams.AlgebraicTopology.AdamsConjecture.AdamsOrbit.Bar.ParallelPairBarClassifier
import all StableAdams.AlgebraicTopology.Spectra.Sequential.HomotopyCoequalizer.Bar.ToDerivedCoequalizer
public import StableAdams.AlgebraicTopology.AdamsConjecture.AdamsOrbit.Bar.ParallelPairBarClassifier
public import StableAdams.AlgebraicTopology.Spectra.Sequential.HomotopyCoequalizer.Cylinder.CofibrantReplacement

@[expose] public section

open CategoryTheory Limits StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.Spectrum StableAdams.SequentialDerivedCoequalizer
open StableAdams.FreeSequentialSpectra StableAdams.SequentialMappingCone.SequentialCone
open StableAdams.ArithmeticFractureSquare.ClassicalAdams.RankOneFractureMappingTorus

noncomputable section
namespace StableAdams.PLocalStableAdamsConjecture.OrbitIndex.Ray
set_option backward.isDefEq.respectTransparency false
open private markedF QX from StableAdams.AlgebraicTopology.AdamsConjecture.AdamsOrbit.Bar.ParallelPairBarClassifier
open private reindexIso barRepIso from StableAdams.AlgebraicTopology.Spectra.Sequential.HomotopyCoequalizer.Bar.ToDerivedCoequalizer

private theorem pairBar_isIso (X : WalkingParallelPair ⥤ Stable.{1})
    (h : IsStableWeakEquivalence (replacementBarToDerived X)) : IsIso (pairBarToDerived X) := by
  let e := Localization.isoOfHom Ho RelativeCategoryHammocks.stableWeakEquivalences _ h
  change IsIso ((barRepIso X).inv ≫ e.hom)
  infer_instance

variable (p q : ℕ) [Fact p.Prime] [Fact q.Prime] (hpq : p ≠ q)

abbrev markedQPairDiagram := QX (markedF p q)

end StableAdams.PLocalStableAdamsConjecture.OrbitIndex.Ray
