module

import all StableAdams.AlgebraicTopology.AdamsConjecture.GeneratorDegree.TorusToOrbits.UpperArrow
import all StableAdams.AlgebraicTopology.AdamsConjecture.GeneratorDegree.RankOneTorus.ZeroSectionTorusHomeomorph
import all StableAdams.AlgebraicTopology.SimplicialSet.Realization.HomotopicMaps
import all StableAdams.AlgebraicTopology.AdamsConjecture.GeneratorDegree.TorusToOrbits.FractureTorusToCylinder
import all StableAdams.AlgebraicTopology.AdamsConjecture.ZeroSpace.ClassicalJ
import all StableAdams.AlgebraicTopology.AdamsConjecture.AdamsOrbit.BifibrantModel.ZeroSpace
import all StableAdams.AlgebraicTopology.AdamsConjecture.AdamsOrbit.BifibrantModel.ZeroSpaceRealization
import all StableAdams.AlgebraicTopology.AdamsConjecture.ZeroSpace.AdamsOrbits
public import Mathlib.Data.Nat.Notation
public import StableAdams.AlgebraicTopology.AdamsConjecture.GeneratorDegree.TorusToOrbits.CylinderComparison

@[expose] public section

open CategoryTheory Limits StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.Spectrum
open StableAdams.ArithmeticFractureSquare.ClassicalAdams.ClosedMappingTorus
open StableAdams.ArithmeticFractureSquare.ClassicalAdams.SegalInterval StableAdams.SequentialDerivedCoequalizer

noncomputable section

namespace StableAdams.PLocalStableAdamsConjecture

set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 8192
set_option maxHeartbeats 2600000

open private originalAdams originalDerived from StableAdams.AlgebraicTopology.AdamsConjecture.GeneratorDegree.TorusToOrbits.UpperArrow
open private a from StableAdams.AlgebraicTopology.AdamsConjecture.GeneratorDegree.RankOneTorus.ZeroSectionTorusHomeomorph
open private realized_homotopy from StableAdams.AlgebraicTopology.SimplicialSet.Realization.HomotopicMaps
open private diagram gammaSpec spaceHo singMap singMap_comp from StableAdams.AlgebraicTopology.AdamsConjecture.GeneratorDegree.TorusToOrbits.FractureTorusToCylinder
open private zeroSSet from StableAdams.AlgebraicTopology.AdamsConjecture.ZeroSpace.ClassicalJ
open private entrance from StableAdams.AlgebraicTopology.AdamsConjecture.AdamsOrbit.BifibrantModel.ZeroSpace
open private singularRealizedZeroUnit from StableAdams.AlgebraicTopology.AdamsConjecture.AdamsOrbit.BifibrantModel.ZeroSpaceRealization
open private representative_into_kan from StableAdams.AlgebraicTopology.AdamsConjecture.ZeroSpace.AdamsOrbits

variable (p q : ℕ) [Fact p.Prime] [Fact q.Prime]

private abbrev roofLeft :=
  augmentedCylinder.app (diagram p q) ≫ endomorphismComparison (originalAdams p q)
private abbrev roofRight := collapsedCylinder.app (diagram p q)
private abbrev roofIso := endomorphismDerivedIso (originalAdams p q) Ho

private theorem singularNaturality {A B : SSet.{1}} (F : A ⟶ B) :
    spaceHo.map (sSetTopAdj.unit.app A) ≫ singMap (SSet.toTop.map F).hom =
      spaceHo.map F ≫ spaceHo.map (sSetTopAdj.unit.app B) :=
  (spaceHo.map_comp _ _).symm.trans
    ((congrArg spaceHo.map (sSetTopAdj.unit.naturality F).symm).trans (spaceHo.map_comp _ _))

end StableAdams.PLocalStableAdamsConjecture
