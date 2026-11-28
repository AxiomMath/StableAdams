module

public import StableAdams.AlgebraicTopology.AdamsConjecture.GeneratorDegree.TorusToOrbits.UpperArrow
public import StableAdams.AlgebraicTopology.AdamsConjecture.AdamsOrbit.BifibrantModel.ZeroSpaceRealization
import all StableAdams.AlgebraicTopology.AdamsConjecture.GeneratorDegree.RankOneTorus.ZeroSectionTorusHomeomorph
import all StableAdams.AlgebraicTopology.AdamsConjecture.GeneratorDegree.TorusToOrbits.UpperArrow
import all StableAdams.AlgebraicTopology.AdamsConjecture.AdamsOrbit.BifibrantModel.ZeroSpaceRealization
import all StableAdams.AlgebraicTopology.AdamsConjecture.AdamsOrbit.BifibrantModel.ZeroSpace
public import StableAdams.AlgebraicTopology.AdamsConjecture.GeneratorDegree.TorusToOrbits.IntegralRank.OrdinaryCylinderFundamentalGroup
public import StableAdams.AlgebraicTopology.GammaSpace.MappingTorus.Spectrification.DerivedCoequalizer
import StableAdams.Topology.Homotopy.MappingTorus.DescReparametrization

@[expose] public section

open CategoryTheory Limits StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.Spectrum
open StableAdams.ArithmeticFractureSquare StableAdams.ArithmeticFractureSquare.ClassicalAdams
open StableAdams.ArithmeticFractureSquare.ClassicalAdams.ClosedMappingTorus
open StableAdams.ArithmeticFractureSquare.ClassicalAdams.RankOneFractureMappingTorus
open StableAdams.ArithmeticFractureSquare.ClassicalAdams.SegalInterval
open StableAdams.EtaleHomotopyType.Straighten

noncomputable section

namespace StableAdams.PLocalStableAdamsConjecture

set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 8192
set_option maxHeartbeats 2500000

open private a b from StableAdams.AlgebraicTopology.AdamsConjecture.GeneratorDegree.RankOneTorus.ZeroSectionTorusHomeomorph
open private originalBase originalAdams originalDerived E from StableAdams.AlgebraicTopology.AdamsConjecture.GeneratorDegree.TorusToOrbits.UpperArrow
open private singularRealizedZeroUnit from StableAdams.AlgebraicTopology.AdamsConjecture.AdamsOrbit.BifibrantModel.ZeroSpaceRealization
open private entrance from StableAdams.AlgebraicTopology.AdamsConjecture.AdamsOrbit.BifibrantModel.ZeroSpace

private abbrev spaceHo := SSetW.weakEquivalences.{1}.Q

private abbrev singMap {X Y : Type 1} [TopologicalSpace X] [TopologicalSpace Y]
    (f : C(X, Y)) := spaceHo.map (TopCat.toSSet.map (TopCat.ofHom f))

private theorem singMap_comp {X Y Z : Type 1} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace Z] (f : C(X, Y)) (g : C(Y, Z)) :
    singMap (g.comp f) = singMap f ≫ singMap g := by
  change spaceHo.map (TopCat.toSSet.map (TopCat.ofHom f ≫ TopCat.ofHom g)) = _
  rw [Functor.map_comp, Functor.map_comp]

private def clockHomotopy {X : Type 1} [TopologicalSpace X] (f : C(X, X)) :
    (ContinuousMap.id (Torus f)).Homotopy (DerivedKappa.reparam f) := by
  let H : (vertex f).Homotopy ((vertex f).comp f) :=
    ⟨cylinder f, cylinder_zero f, cylinder_one f⟩
  let h₁ := DerivedKappa.double_of_half_le (t := 1) (by norm_num)
  let A := descReparamRel f (vertex f) H DerivedKappa.double DerivedKappa.double_zero h₁
  have h : descHomotopy f (vertex f) H = ContinuousMap.id (Torus f) := by
    ext z
    induction z using Quot.ind with
    | mk z => cases z <;> rfl
  change (ContinuousMap.id (Torus f)).Homotopy
    (descHomotopy f (vertex f)
      (homotopyReparam f (vertex f) H DerivedKappa.double DerivedKappa.double_zero h₁))
  rw [← h]
  exact A.toHomotopy

private theorem singMap_reparam {X Y : Type 1} [TopologicalSpace X] [TopologicalSpace Y]
    (f : C(X, X)) (g : C(Torus f, Y)) :
    singMap (g.comp (DerivedKappa.reparam f)) = singMap g := by
  exact (StableAdams.EtaleHomotopyType.Q_map_eq_of_homotopy (TopCat.Homotopy.toSSet
    ((ContinuousMap.Homotopy.refl g).comp (clockHomotopy f)))).symm

variable (p q : ℕ) [Fact p.Prime] [Fact q.Prime]

private abbrev diagram := parallelPair (C := StableAdams.SequentialDerivedCoequalizer.Stable.{1})
  (𝟙 (originalBase p q).nabla) (GammaSpace.nablaMap (originalAdams p q))

private abbrev gammaSpec := (gammaCylinder (𝟙 (originalBase p q)) (originalAdams p q)).nabla

private abbrev ordinary := compare p (wittComplexEmbedding q) (completedPointBaseVertex p) (pairingBaseVertex p) (etaleBaseVertex p) (etaleBaseVertex p) (etaleBaseVertex p)

private abbrev lift := kappaTilde p (wittComplexEmbedding q) (completedPointBaseVertex p) (pairingBaseVertex p) (etaleBaseVertex p) (etaleBaseVertex p) (etaleBaseVertex p)

/-- The whole marked localized rank-one torus map to the realized original Γ pushout. -/
def placMarkedLocalizedRankOneToOriginalGammaCylinder :
    C(Torus (a p q), SSet.toTop.obj (PtSSet.toSSet.obj ((gammaSpec p q).E 0))) :=
  (segalOriginalOrdinaryCompare p (wittComplexEmbedding q) (completedPointBaseVertex p) (pairingBaseVertex p) (etaleBaseVertex p) (etaleBaseVertex p) (etaleBaseVertex p)).comp
    (E p q)

/-- The singular complex of the actual original Ω zero space identifies with its derived zero space. -/
def placOriginalOrbitOmegaEntrance :
    spaceHo.obj (TopCat.toSSet.obj (SSet.toTop.obj (PtSSet.toSSet.obj ((originalDerived p q).qSpectrum.E 0)))) ≅
      derivedZeroSpace.obj (Ho.obj (originalDerived p q)) :=
  (singularRealizedZeroUnit (originalDerived p q).qSpectrum).symm ≪≫
    (derivedZeroSpaceFacIso.app (originalDerived p q)).symm

private theorem omegaEntrance_unit :
    singMap (realizedSpectrumMap (originalDerived p q).qUnitHom) ≫ (placOriginalOrbitOmegaEntrance p q).hom =
      placSingularRealizedZeroEntrance (originalDerived p q) := by
  let D := originalDerived p q
  let f := PtSSet.toSSet.map (D.qUnitHom.f 0)
  let u := singularRealizedZeroUnit D
  let v := singularRealizedZeroUnit D.qSpectrum
  let i := (derivedZeroSpaceFacIso.app D).inv
  have h : u.hom ≫ singMap (realizedSpectrumMap D.qUnitHom) = spaceHo.map f ≫ v.hom := by
    exact (spaceHo.map_comp _ _).symm.trans
      ((congrArg spaceHo.map (sSetTopAdj.unit.naturality f).symm).trans (spaceHo.map_comp _ _))
  apply (cancel_epi u.hom).1
  change u.hom ≫ singMap (realizedSpectrumMap D.qUnitHom) ≫ v.inv ≫ i =
      u.hom ≫ (u.inv ≫ spaceHo.map f ≫ i)
  rw [← Category.assoc u.hom, h]
  simp only [Category.assoc, Iso.hom_inv_id_assoc]

/-- The whole original upper map, compared through the unchanged Γ interval pushout.
The comparison removes the seam-preserving clock by a homotopy on the entire torus. -/
theorem placMarkedLocalizedRankOneToOriginalOrbitOmega_fromGammaCylinder :
    singMap (placMarkedLocalizedRankOneToOriginalOrbitOmega p q) ≫ (placOriginalOrbitOmegaEntrance p q).hom =
      singMap (placMarkedLocalizedRankOneToOriginalGammaCylinder p q) ≫
        placSingularRealizedZeroEntrance (gammaSpec p q) ≫
          derivedZeroSpace.map (endomorphismDerivedIso (originalAdams p q) Ho).hom := by
  let d := diagram p q
  let A := StableAdams.SequentialDerivedCoequalizer.augmentedCylinder.app d
  let B := StableAdams.SequentialDerivedCoequalizer.collapsedCylinder.app d
  let C := endomorphismComparison (originalAdams p q)
  let K := lift p q
  let U := E p q
  let S := StableAdams.SequentialDerivedCoequalizer.derivedIso d Ho
  let F := endomorphismDerivedIso (originalAdams p q) Ho
  have hK : (realizedSpectrumMap A).comp K =
      (ordinary p q).comp (DerivedKappa.reparam (b p q)) :=
    kappaTilde_augmented p (wittComplexEmbedding q) (completedPointBaseVertex p) (pairingBaseVertex p) (etaleBaseVertex p) (etaleBaseVertex p) (etaleBaseVertex p)
  have hF : Ho.map C ≫ F.hom = S.hom := by
    change (Ho.mapIso (asIso C)).hom ≫ ((Ho.mapIso (asIso C)).inv ≫ S.hom) = _
    exact Iso.hom_inv_id_assoc _ _
  have hS : Ho.map A ≫ S.hom = Ho.map B :=
    StableAdams.SequentialDerivedCoequalizer.augmentation_derivedIso d Ho
  have natural {S T : Spectrum.{1}} (f : S ⟶ T) :
      singMap (realizedSpectrumMap f) ≫ placSingularRealizedZeroEntrance T =
        placSingularRealizedZeroEntrance S ≫ derivedZeroSpace.map (Ho.map f) :=
    placSingularRealizedZeroEntrance_natural f
  have hRoof : singMap (realizedSpectrumMap B) ≫ placSingularRealizedZeroEntrance (originalDerived p q) =
      singMap (realizedSpectrumMap A) ≫
        placSingularRealizedZeroEntrance (StableAdams.SequentialDerivedCoequalizer.cylinderStableFunctor.obj d) ≫
          derivedZeroSpace.map S.hom := by
    rw [natural B, ← Category.assoc, natural A, Category.assoc, ← Functor.map_comp, hS]
  have hΓ : singMap (realizedSpectrumMap C) ≫
      placSingularRealizedZeroEntrance (gammaSpec p q) ≫ derivedZeroSpace.map F.hom =
        placSingularRealizedZeroEntrance (StableAdams.SequentialDerivedCoequalizer.cylinderStableFunctor.obj d) ≫
          derivedZeroSpace.map S.hom := by
    rw [← Category.assoc, natural C, Category.assoc, ← Functor.map_comp, hF]
    rfl
  change singMap ((realizedSpectrumMap (originalDerived p q).qUnitHom).comp
      ((realizedSpectrumMap B).comp (K.comp U))) ≫ (placOriginalOrbitOmegaEntrance p q).hom =
    singMap ((realizedSpectrumMap C).comp ((ordinary p q).comp U)) ≫
      placSingularRealizedZeroEntrance (gammaSpec p q) ≫ derivedZeroSpace.map F.hom
  simp only [singMap_comp, Category.assoc, omegaEntrance_unit]
  rw [hRoof, hΓ, ← Category.assoc (singMap K), ← singMap_comp, hK, singMap_reparam]

end StableAdams.PLocalStableAdamsConjecture
