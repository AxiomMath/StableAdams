module

public import StableAdams.AlgebraicTopology.AdamsConjecture.GeneratorDegree.RankOneSquare.EvenPicardSquare
import all StableAdams.AlgebraicTopology.AdamsConjecture.GeneratorDegree.TorusToOrbits.FractureTorusToCylinder
import all StableAdams.AlgebraicTopology.AdamsConjecture.GeneratorDegree.TorusToOrbits.UpperArrow
import all StableAdams.AlgebraicTopology.AdamsConjecture.GeneratorDegree.TorusToOrbits.SingularUnitNaturality
import all StableAdams.AlgebraicTopology.AdamsConjecture.AdamsOrbit.BifibrantModel.ZeroSpaceRealization
import all StableAdams.AlgebraicTopology.AdamsConjecture.AdamsOrbit.BifibrantModel.ZeroSpace
import all StableAdams.AlgebraicTopology.AdamsConjecture.ZeroSpace.ClassicalJ
import all StableAdams.AlgebraicTopology.AdamsConjecture.GeneratorDegree.RankOneTorus.BarTorusLoop
import all StableAdams.AlgebraicTopology.AdamsConjecture.GeneratorDegree.RankOneTorus.BarSimplicialTorus
import all StableAdams.AlgebraicTopology.AdamsConjecture.GeneratorDegree.RankOneTorus.SingularFiberInclusion
import all StableAdams.AlgebraicTopology.AdamsConjecture.GeneratorDegree.RankOneTorus.SingularHomotopyEquiv
import all StableAdams.AlgebraicTopology.SimplicialSet.Realization.HomotopicMaps
import all StableAdams.AlgebraicTopology.AdamsConjecture.GeneratorDegree.RankOneSquare.EvenPicardSquare
public import StableAdams.AlgebraicTopology.AdamsConjecture.GeneratorDegree.TorusToOrbits.SingularCylinderHomotopy
import StableAdams.AlgebraicTopology.AdamsConjecture.GeneratorDegree.TorusToOrbits.SimplicialTorusRealization
import StableAdams.AlgebraicTopology.AdamsConjecture.GeneratorDegree.TorusToOrbits.UpperArrowClass

@[expose] public section

open CategoryTheory StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.Spectrum
open StableAdams.ArithmeticFractureSquare StableAdams.ArithmeticFractureSquare.ClassicalAdams.ClosedMappingTorus
open StableAdams.ArithmeticFractureSquare.ClassicalAdams.SegalInterval
open StableAdams.ArithmeticFractureSquare.ClassicalAdams.RankOneFractureMappingTorus
open StableAdams.SectionedFibrationClassification.CBar StableAdams.PLocalStableAdamsConjecture.LeftLegTrace

noncomputable section

namespace StableAdams.PLocalStableAdamsConjecture

set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000
set_option quotPrecheck false

open private spaceHo singMap singMap_comp from StableAdams.AlgebraicTopology.AdamsConjecture.GeneratorDegree.TorusToOrbits.FractureTorusToCylinder
open private originalDerived from StableAdams.AlgebraicTopology.AdamsConjecture.GeneratorDegree.TorusToOrbits.UpperArrow
open private singularNaturality from StableAdams.AlgebraicTopology.AdamsConjecture.GeneratorDegree.TorusToOrbits.SingularUnitNaturality
open private singularRealizedZeroUnit from StableAdams.AlgebraicTopology.AdamsConjecture.AdamsOrbit.BifibrantModel.ZeroSpaceRealization
open private entrance from StableAdams.AlgebraicTopology.AdamsConjecture.AdamsOrbit.BifibrantModel.ZeroSpace
open private zeroSSet from StableAdams.AlgebraicTopology.AdamsConjecture.ZeroSpace.ClassicalJ
open private unaryAdams from StableAdams.AlgebraicTopology.AdamsConjecture.GeneratorDegree.RankOneTorus.BarTorusLoop
open private fibreAdams from StableAdams.AlgebraicTopology.AdamsConjecture.GeneratorDegree.RankOneTorus.BarSimplicialTorus
open private unaryIso from StableAdams.AlgebraicTopology.AdamsConjecture.GeneratorDegree.RankOneTorus.SingularFiberInclusion
open private endTorus_hasCWType from StableAdams.AlgebraicTopology.AdamsConjecture.GeneratorDegree.RankOneTorus.SingularHomotopyEquiv
open private realized_homotopy from StableAdams.AlgebraicTopology.SimplicialSet.Realization.HomotopicMaps
open private upperClass from StableAdams.AlgebraicTopology.AdamsConjecture.GeneratorDegree.RankOneSquare.EvenPicardSquare

variable (p q : ℕ) [Fact p.Prime] [Fact q.Prime] (hpq : p ≠ q)

local notation "E" => wittComplexEmbedding q
local notation "Bpre" => arithmeticFractureBGL p E (completedPointBaseVertex p) (pairingBaseVertex p) (etaleBaseVertex p) (etaleBaseVertex p) (etaleBaseVertex p)
local notation "A" => fracAdamsMap p E (completedPointBaseVertex p) (pairingBaseVertex p) (etaleBaseVertex p) (etaleBaseVertex p) (etaleBaseVertex p)
local notation "X" => singularLocalTwoSphere p
local notation "hR" => isSectioned_reedyFibrant_arithmeticFractureBGL p q hpq
local notation "hA" => fractureAdamsOperation_isEquiv p q hpq
local notation "C" => rfZeroRigidBarGamma Bpre X hR
local notation "c" => rfZeroRigidBarGammaAdams Bpre A X hR hA
local notation "CYL" => gammaCylinder (𝟙 C) c
local notation "M" => placNamedOrbitToGammaCylinderIso p q hpq
local notation "K" => simplicialEndPushout (fibreAdams p q hpq)
local notation "H" => realizedEndTorusHomeo (fibreAdams p q hpq)
local notation "U" => placCorrectedRankOneUnaryToOriginalOrbitOmega p q hpq
local notation "J" => (placCorrectedRankOneUnaryIntervalProductIso p q hpq).hom
local notation "F" => placCorrectedRankOneSimplicialTorusToGamma p q hpq

/-- The actual named upper map on the ordinary corrected torus uses the
full strict unary interval already used to define the physical loop. -/
def placCorrectedRankOneTorusToNamedOrbitOmega :
    C(Torus (unaryAdams p q hpq), SSet.toTop.obj (zeroSSet.obj (originalDerived p q))) :=
  (SSet.toTop.map U).hom.comp (placCorrectedRankOneUnaryIntervalTorusMap p q hpq)

private theorem segalUnit_class :
    placSegalZeroUnit CYL = spaceHo.map (unaryIso CYL) ≫ entrance (CYL).nabla := by
  unfold placSegalZeroUnit SegalGroupCompletionComparison.srcCmp entrance
  rw [Functor.map_comp, Functor.map_comp, Category.assoc]
  rfl

private theorem namedSimplicialClass :
    spaceHo.map (J ≫ U) ≫ (derivedZeroSpaceFacIso.app (originalDerived p q)).inv =
      spaceHo.map F ≫ entrance (CYL).nabla ≫ derivedZeroSpace.map (M).inv := by
  rw [Functor.map_comp, placCorrectedRankOneUnaryToOriginalOrbitOmega_map,
    placCorrectedRankOneSimplicialTorusToGamma_unary]
  unfold upperClass
  rw [segalUnit_class p q hpq]
  simp only [Functor.map_comp, Category.assoc, Iso.hom_inv_id, Category.comp_id]

private theorem namedRealizedClass :
    singMap (SSet.toTop.map (J ≫ U)).hom ≫ (placOriginalOrbitOmegaEntrance p q).hom =
      singMap (SSet.toTop.map F).hom ≫ placSingularRealizedZeroEntrance (CYL).nabla ≫
        derivedZeroSpace.map (M).inv := by
  let u := spaceHo.map (sSetTopAdj.unit.app K)
  have : IsIso u := Localization.inverts spaceHo SSetW.weakEquivalences _
    (KanQuillen.isWeakEquivalence_unit _)
  let Y := originalDerived p q
  let e := singularRealizedZeroUnit Y.qSpectrum
  let i := derivedZeroSpaceFacIso.app Y
  let d := singularRealizedZeroUnit (CYL).nabla
  have h₁ : u ≫ singMap (SSet.toTop.map (J ≫ U)).hom = spaceHo.map (J ≫ U) ≫ e.hom :=
    singularNaturality (J ≫ U)
  have h₂ : u ≫ singMap (SSet.toTop.map F).hom = spaceHo.map F ≫ d.hom :=
    singularNaturality F
  apply (cancel_epi u).1
  change u ≫ (singMap (SSet.toTop.map (J ≫ U)).hom ≫ e.inv ≫ i.inv) =
    u ≫ (singMap (SSet.toTop.map F).hom ≫ (d.inv ≫ entrance (CYL).nabla) ≫
      derivedZeroSpace.map (M).inv)
  rw [← Category.assoc u (singMap (SSet.toTop.map (J ≫ U)).hom), h₁,
    ← Category.assoc u (singMap (SSet.toTop.map F).hom), h₂]
  simpa only [Category.assoc, Iso.hom_inv_id_assoc] using namedSimplicialClass p q hpq

/-- The exact existing named upper arrow has the same whole Γ class
on the ordinary corrected source. -/
theorem placCorrectedRankOneTorusToNamedOrbitOmega_fromGamma :
    singMap (placCorrectedRankOneTorusToNamedOrbitOmega p q hpq) ≫
      (placOriginalOrbitOmegaEntrance p q).hom =
    singMap (placCorrectedRankOneTorusToGamma p q hpq) ≫
      placSingularRealizedZeroEntrance (CYL).nabla ≫ derivedZeroSpace.map (M).inv := by
  let h : C(Torus (unaryAdams p q hpq), SSet.toTop.obj K) := (H : C(_, _))
  have hn : placCorrectedRankOneTorusToNamedOrbitOmega p q hpq =
      (SSet.toTop.map (J ≫ U)).hom.comp h := by
    apply ContinuousMap.ext
    intro z
    change SSet.toTop.map U (placCorrectedRankOneUnaryIntervalTorusMap p q hpq z) =
      SSet.toTop.map (J ≫ U) (H z)
    rw [← placCorrectedRankOneUnaryIntervalTorusHomeo_map p q hpq z, Functor.map_comp]
    rfl
  rw [hn]
  change singMap ((SSet.toTop.map (J ≫ U)).hom.comp h) ≫ _ =
    singMap ((SSet.toTop.map F).hom.comp h) ≫ _
  simpa only [singMap_comp, Category.assoc] using
    congrArg (singMap h ≫ ·) (namedRealizedClass p q hpq)

/-- The whole raw paper κQ upper arrow and the actual named upper arrow are
continuously homotopic on the same ordinary corrected rank-one torus. -/
theorem placCorrectedRankOneTorusUpperOrbit_homotopy :
    ((placMarkedLocalizedRankOneToOriginalOrbitOmega p q).comp
      (placCorrectedRankOneUnaryToOriginalLocalizedTorus p q hpq)).Homotopic
      (placCorrectedRankOneTorusToNamedOrbitOmega p q hpq) := by
  let T := TopCat.of (Torus (unaryAdams p q hpq))
  let Y := SSet.toTop.obj (zeroSSet.obj (originalDerived p q))
  let f : C(T, Y) := (placMarkedLocalizedRankOneToOriginalOrbitOmega p q).comp
    (placCorrectedRankOneUnaryToOriginalLocalizedTorus p q hpq)
  let g : C(T, Y) := placCorrectedRankOneTorusToNamedOrbitOmega p q hpq
  have hClass : singMap f = singMap g :=
    (cancel_mono (placOriginalOrbitOmegaEntrance p q).hom).1
      ((placCorrectedRankOneTorusToOriginalOrbitOmega_fromGamma p q hpq).trans
        (placCorrectedRankOneTorusToNamedOrbitOmega_fromGamma p q hpq).symm)
  have hS : Nonempty (SSet.Homotopy (TopCat.toSSet.map (TopCat.ofHom f))
      (TopCat.toSSet.map (TopCat.ofHom g))) :=
    StableAdams.EtaleHomotopyType.homotopy_of_toHo_map_eq hClass
  let e := (sSetTopAdj.counit.app T).hom
  let d := (sSetTopAdj.counit.app Y).hom
  have hNat (j : C(T, Y)) :
      d.comp (SSet.toTop.map (TopCat.toSSet.map (TopCat.ofHom j))).hom = j.comp e :=
    congrArg TopCat.Hom.hom (sSetTopAdj.counit.naturality (TopCat.ofHom j))
  have hReal : (f.comp e).Homotopic (g.comp e) :=
    ⟨((ContinuousMap.Homotopy.refl d).comp (realized_homotopy hS.some).some).cast (hNat f) (hNat g)⟩
  obtain ⟨W, hW⟩ := CWHEP.homotopyEquiv_of_weakEquivalence_cwType
    (RealizationCW.hasCWType (TopCat.toSSet.obj T)) (endTorus_hasCWType (fibreAdams p q hpq)) e
    (SingularCounitTriad.isCubicalWeakEquivalence_counit T)
  have hf : (f.comp (W.toFun.comp W.invFun)).Homotopic f := by
    simpa only [ContinuousMap.comp_id] using (ContinuousMap.Homotopic.refl f).comp W.right_inv
  have hg : (g.comp (W.toFun.comp W.invFun)).Homotopic g := by
    simpa only [ContinuousMap.comp_id] using (ContinuousMap.Homotopic.refl g).comp W.right_inv
  rw [← hW] at hReal
  exact hf.symm.trans ((hReal.comp (ContinuousMap.Homotopic.refl W.invFun)).trans hg)

end StableAdams.PLocalStableAdamsConjecture
