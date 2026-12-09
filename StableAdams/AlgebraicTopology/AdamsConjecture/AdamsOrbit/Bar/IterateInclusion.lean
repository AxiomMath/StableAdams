module

public import StableAdams.AlgebraicTopology.AdamsConjecture.StableJHomomorphism.Defs
public import StableAdams.AlgebraicTopology.Spectra.Sequential.HomotopyCoequalizer.Cylinder.DerivedCoequalizerIso
public import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory Limits StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.Spectrum
open StableAdams.SequentialDerivedCoequalizer StableAdams.SequentialMappingCone.SequentialCone StableAdams.FreeSequentialSpectra
open WalkingParallelPair WalkingParallelPairHom

noncomputable section
namespace StableAdams.PLocalStableAdamsConjecture.OrbitIndex.Ray
set_option backward.isDefEq.respectTransparency false

private abbrev derivedIncl (X : WalkingParallelPair ⥤ Stable.{1}) :=
  Ho.map (base (X.map left) (X.map right)) ≫ (derivedIso X Ho).hom

variable (p q : ℕ) [Fact p.Prime] [Fact q.Prime]

end StableAdams.PLocalStableAdamsConjecture.OrbitIndex.Ray
