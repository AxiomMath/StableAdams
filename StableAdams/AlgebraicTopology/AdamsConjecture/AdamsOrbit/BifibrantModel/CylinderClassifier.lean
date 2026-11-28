module

public import StableAdams.AlgebraicTopology.AdamsConjecture.AdamsOrbit.BifibrantModel.OrbitClassifier
import all StableAdams.AlgebraicTopology.AdamsConjecture.AdamsOperation.StableHomotopyGroup.PositiveEvenDegree
import Batteries.Tactic.OpenPrivate
import StableAdams.AlgebraicTopology.Spectra.Sequential.HomotopyCoequalizer.Cylinder.StableCofibrancy

@[expose] public section

open CategoryTheory HomotopicalAlgebra StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.Spectrum StableAdams.SequentialDerivedCoequalizer
open StableAdams.SequentialMappingCone.SequentialCone StableAdams.FreeSequentialSpectra
noncomputable section
namespace StableAdams.PLocalStableAdamsConjecture
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 4096
attribute [local instance] StrictSequentialSpectrumModel.StrictModel.strictModel SequentialStableModelStructure.stableModelCategory
open private markedSpectrum from StableAdams.AlgebraicTopology.AdamsConjecture.AdamsOperation.StableHomotopyGroup.PositiveEvenDegree

variable (p q : ℕ) [Fact p.Prime] [Fact q.Prime]
  (s : Ho.obj (markedSpectrum p q : Spectrum.{1}) ≅ Ho.obj (kuLocalRankPullback p : Spectrum.{1}))

private abbrev E := (placKuBifibrant p : Spectrum.{1})
private abbrev a := (placStrictConjAdams p q s : Spectrum.Hom _ _)

abbrev placStrictAdamsCylinder := parallelCylinder (𝟙 (E p)) (a p q s)
def placStrictAdamsCylinderIso : Ho.obj (placStrictAdamsCylinder p q s) ≅ Ho.obj (homotopyOrbits (placStrictConjAdams p q s) : Spectrum.{1}) :=
  derivedIso (adamsPair (placStrictConjAdams p q s)) Ho

variable (hpq : p ≠ q)

private theorem existsCylinderClassifier :
    ∃ k : placStrictAdamsCylinder p q s ⟶ evenPicardSpectrum p,
      Ho.map k = (placStrictAdamsCylinderIso p q s).hom ≫ placProjectiveStrictOrbitJ p q s hpq := by
  let _ : IsCofibrant (C := Stable.{1}) (placStrictAdamsCylinder p q s) :=
    StableAdams.SuspensionBoundaryPushout.stable_cylinder_cof (𝟙 (placKuBifibrant p)) (placStrictConjAdams p q s)
  let _ : IsFibrant (C := Stable.{1}) (evenPicardSpectrum p) :=
    (SequentialStableModelStructure.isFibrant_stable_iff _).2 (StableAdams.EvenPicardSpectrum.evenPicard_kanOmega p)
  exact stableHomotopyGroupMap_surjective_on_cofibrant_fibrant _ _ _

def placStrictCylinderClassifier := (existsCylinderClassifier p q s hpq).choose

end StableAdams.PLocalStableAdamsConjecture
