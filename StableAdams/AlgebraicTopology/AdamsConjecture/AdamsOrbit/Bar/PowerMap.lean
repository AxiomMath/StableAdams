module

public import StableAdams.AlgebraicTopology.HomotopyLimit.Cofinality.ParallelPair.ULift
public import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.Spectrum
open CategoryTheory.Limits.WalkingParallelPair
noncomputable section
namespace StableAdams.PLocalStableAdamsConjecture.OrbitIndex.Ray
set_option backward.isDefEq.respectTransparency false
private abbrev down : AsSmall.{1} Iterates ⥤ Iterates := AsSmall.down
private abbrev v := largePair.obj (AsSmall.up.obj one)
variable {E : Spectrum.{1}} (a : End E) (r : ℕ)

end StableAdams.PLocalStableAdamsConjecture.OrbitIndex.Ray
