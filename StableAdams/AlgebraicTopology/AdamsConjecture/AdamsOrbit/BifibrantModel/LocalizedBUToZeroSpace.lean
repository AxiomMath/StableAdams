module

public import StableAdams.AlgebraicTopology.AdamsConjecture.AdamsOrbit.BifibrantModel.ZeroSpace
import all StableAdams.AlgebraicTopology.AdamsConjecture.AdamsOrbit.BifibrantModel.ZeroSpace
import all StableAdams.AlgebraicTopology.AdamsConjecture.ZeroSpace.AdamsOrbits
public import StableAdams.AlgebraicTopology.AdamsConjecture.AdamsOrbit.BifibrantModel.CylinderClassifier
public import StableAdams.AlgebraicTopology.AdamsConjecture.AdamsOrbit.Bar.IterateBarHomotopy
public import StableAdams.AlgebraicTopology.AdamsConjecture.AdamsOrbit.GammaMappingCylinder.StableHomotopyGroup
public import StableAdams.AlgebraicTopology.AdamsConjecture.ZeroSpace.AdamsOrbits
public import StableAdams.AlgebraicTopology.HomotopyLimit.BousfieldKan.LeftAdjoint

@[expose] public section

open CategoryTheory HomotopicalAlgebra StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.Spectrum StableAdams.SequentialDerivedCoequalizer StableAdams.EtaleHomotopyType
noncomputable section
namespace StableAdams.PLocalStableAdamsConjecture
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 4096
attribute [local instance] StrictSequentialSpectrumModel.StrictModel.strictModel SequentialStableModelStructure.stableModelCategory
open private raw spaceHo from StableAdams.AlgebraicTopology.AdamsConjecture.AdamsOrbit.BifibrantModel.ZeroSpace
open private representative_into_kan from StableAdams.AlgebraicTopology.AdamsConjecture.ZeroSpace.AdamsOrbits

variable (p : ℕ) [Fact p.Prime]
private instance : SSet.KanComplex (raw (placKuBifibrant p)) :=
  ((SequentialStableModelStructure.isFibrant_stable_iff (placKuBifibrant p)).1 inferInstance).2 0

def placVirtualBUToBifibrantZero : intTimesLocalBU p ⟶ raw (placKuBifibrant p) :=
  (representative_into_kan (X := intTimesLocalBU p) (Y := raw (placKuBifibrant p))
    (placKuBifibrantZeroBUIso p).inv).choose

theorem placVirtualBUToBifibrantZero_map :
    spaceHo.map (placVirtualBUToBifibrantZero p) = (placKuBifibrantZeroBUIso p).inv :=
  (representative_into_kan (X := intTimesLocalBU p) (Y := raw (placKuBifibrant p))
    (placKuBifibrantZeroBUIso p).inv).choose_spec

end StableAdams.PLocalStableAdamsConjecture
