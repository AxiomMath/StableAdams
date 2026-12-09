module

public import StableAdams.AlgebraicTopology.AdamsConjecture.GeneratorDegree.OrbitGenerator.TorusClass
import StableAdams.AlgebraicTopology.Spectra.Sequential.StableLoopClass.LoopHomotopyInvariance
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.Spectrum StableAdams.MappingTorusLoopClass
open StableAdams.ArithmeticFractureSquare.ClassicalAdams StableAdams.ArithmeticFractureSquare.ClassicalAdams.SegalInterval

namespace StableAdams.PLocalStableAdamsConjecture.LeftLegTrace

theorem torusClass_eq_of_closingHomotopic {row : GammaSpace.{1}} (action : row ⟶ row)
    (vertex : realizedZero (row.nabla : Spectrum.{1}))
    {first second : Path (ClosedMappingTorus.realizedEnd
      (PtSSet.toSSet.map ((GammaSpace.nablaMap action).f 0)) vertex) vertex}
    (homotopy : first.Homotopic second) :
    torusClass action vertex first = torusClass action vertex second := by
  unfold torusClass
  apply congrArg
  apply stableTrace_eq_of_loopHomotopic
  apply Path.Homotopic.map
  exact (Path.Homotopic.refl _).hcomp (homotopy.map (ClosedMappingTorus.vertex _))

end StableAdams.PLocalStableAdamsConjecture.LeftLegTrace
