module

public import StableAdams.AlgebraicTopology.AdamsConjecture.GeneratorDegree.RankOneTorus.BarTorusLoop
public import StableAdams.AlgebraicTopology.AdamsConjecture.GeneratorDegree.RankOneSquare.SelfEquivalenceSquare
import all StableAdams.AlgebraicTopology.AdamsConjecture.GeneratorDegree.RankOneTorus.BarSimplicialTorus
import all StableAdams.AlgebraicTopology.AdamsConjecture.GeneratorDegree.RankOneTorus.BarTorusLoop
import all StableAdams.AlgebraicTopology.AdamsConjecture.GeneratorDegree.TorusToOrbits.TorusClassGenerator
import all StableAdams.AlgebraicTopology.Spectra.Sequential.MappingTorus.Realization
import StableAdams.AlgebraicTopology.GammaSpace.MappingTorus.Spectrification.RealizedBaseComparison
import StableAdams.AlgebraicTopology.GammaSpace.GroupCompletion.SegalComparison

@[expose] public section

attribute [local irreducible] StableAdams.AlgebraicPermutativeCategories.bisimplicialDiag StableAdams.SectionedFibrationClassification.ContArrowCat.internalNerve TopCat.toSSet StableAdams.SectionedFibrationClassification.ContArrowFunctor.nerveMap StableAdams.AlgebraicPermutativeCategories.realizedData StableAdams.SectionedFibrationClassification.KBar.KArrowCat.internalNerve

open CategoryTheory Limits Opposite Simplicial StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.Spectrum
open StableAdams.GammaSpaceHomotopyTheory.RealizationPiZero StableAdams.GammaSpaceHomotopyTheory.ProdSimplex StableAdams.SequentialMappingCone.SequentialCone
open StableAdams.SectionedFibrationClassification.BFGamma StableAdams.SectionedFibrationClassification.CBar StableAdams.ConnectiveComplexKTheory.GammaSpaceRigidSections
open StableAdams.ArithmeticFractureSquare.RigidReedyU StableAdams.ArithmeticFractureSquare.ClassicalAdams.SegalInterval
open StableAdams.ArithmeticFractureSquare.ClassicalAdams StableAdams.ArithmeticFractureSquare.ClassicalAdams.RankOneFractureMappingTorus
open scoped MonoidalCategory

noncomputable section

namespace StableAdams.PLocalStableAdamsConjecture

set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 8192
set_option quotPrecheck false

open private fibreAdams fibreInclusion unary intervalToTensor from StableAdams.AlgebraicTopology.AdamsConjecture.GeneratorDegree.RankOneTorus.BarSimplicialTorus
open private unaryFibre unaryReal unaryAdams unaryVertex unaryPrism baseLeg intervalLeg
  from StableAdams.AlgebraicTopology.AdamsConjecture.GeneratorDegree.RankOneTorus.BarTorusLoop
open private RankOneFrame framePoint from StableAdams.AlgebraicTopology.AdamsConjecture.GeneratorDegree.TorusToOrbits.TorusClassGenerator
open private cylinderMap smashSimplex from StableAdams.AlgebraicTopology.Spectra.Sequential.MappingTorus.Realization

variable (p q : ℕ) [Fact p.Prime] [Fact q.Prime] (hpq : p ≠ q)

local notation "E" => StableAdams.ArithmeticFractureSquare.wittComplexEmbedding q
local notation "Bpre" => arithmeticFractureBGL p E (completedPointBaseVertex p) (pairingBaseVertex p) (etaleBaseVertex p) (etaleBaseVertex p) (etaleBaseVertex p)
local notation "a" => fracAdamsMap p E (completedPointBaseVertex p) (pairingBaseVertex p) (etaleBaseVertex p) (etaleBaseVertex p) (etaleBaseVertex p)
local notation "X" => singularLocalTwoSphere p
local notation "hR" => isSectioned_reedyFibrant_arithmeticFractureBGL p q hpq
local notation "hA" => fractureAdamsOperation_isEquiv p q hpq
local notation "Z" => rfZeroRigidBarGamma Bpre X hR
local notation "src" => originalRFZeroGradedGamma Bpre X hR
local notation "m" => rfZeroRigidBarGammaAdams Bpre a X hR hA
local notation "C" => gammaCylinder (𝟙 Z) m
local notation "s" => GammaSpace.nablaMap m
local notation "r₁" => RankOneFractureZero.rankOne
local notation "ι" => placCorrectedRankOneUnaryIntervalInclusion p q hpq

/-- The marked corrected fibre enters the actual corrected spectrum at its literal zero level. -/
def placCorrectedRankOneUnaryFrameInclusion :
    unaryFibre p q hpq ⟶ PtSSet.toSSet.obj ((Z).nabla.E 0) :=
  fibreInclusion src r₁ ≫ PtSSet.toSSet.map (Z).nablaZeroIso.inv

private abbrev frameInclusionReal := (SSet.toTop.map (placCorrectedRankOneUnaryFrameInclusion p q hpq)).hom
private abbrev fullAdams := ClosedMappingTorus.realizedEnd (PtSSet.toSSet.map ((s).f 0))

private theorem frameInclusion_adams :
    fibreAdams p q hpq ≫ placCorrectedRankOneUnaryFrameInclusion p q hpq =
      placCorrectedRankOneUnaryFrameInclusion p q hpq ≫ PtSSet.toSSet.map ((s).f 0) := by
  let h := congrArg PtSSet.toSSet.map (ParametrizedSpectrification.nablaZeroIso_inv_naturality m)
  simp only [Functor.map_comp] at h
  exact (Category.assoc _ _ _).trans (congrArg (fibreInclusion src r₁ ≫ ·) h.symm)

private theorem frameInclusion_adams_real (x : unaryReal p q hpq) :
    frameInclusionReal p q hpq (unaryAdams p q hpq x) = fullAdams p q hpq (frameInclusionReal p q hpq x) := by
  have h := congrArg SSet.toTop.map (frameInclusion_adams p q hpq)
  rw [Functor.map_comp, Functor.map_comp] at h
  exact ConcreteCategory.congr_hom h x

private def toGammaZero :
    placCorrectedRankOneUnaryInterval p q hpq ⟶ PtSSet.toSSet.obj ((C).nabla.E 0) :=
  ι ≫ PtSSet.toSSet.map (C).nablaZeroIso.inv

private theorem toGammaZero_base :
    baseLeg p q hpq ≫ toGammaZero p q hpq =
      placCorrectedRankOneUnaryFrameInclusion p q hpq ≫
        PtSSet.toSSet.map ((GammaSpace.nablaMap (gammaBase (𝟙 Z) m)).f 0) := by
  have h := congrArg PtSSet.toSSet.map (ParametrizedSpectrification.nablaZeroIso_inv_naturality (gammaBase (𝟙 Z) m))
  simp only [Functor.map_comp] at h
  unfold toGammaZero placCorrectedRankOneUnaryFrameInclusion
  rw [← Category.assoc]
  change (pushout.inr _ _ ≫ ι) ≫ _ = _
  rw [placCorrectedRankOneUnaryIntervalInclusion, pushout.inr_desc]
  simp only [Category.assoc]
  exact congrArg (fibreInclusion src r₁ ≫ ·) h.symm

private theorem toGammaZero_interval :
    intervalLeg p q hpq ≫ toGammaZero p q hpq =
      (placCorrectedRankOneUnaryFrameInclusion p q hpq ⊗ₘ 𝟙 interval) ≫ cylinderMap (s) ≫
        PtSSet.toSSet.map ((endomorphismComparison m).f 0) := by
  unfold toGammaZero cylinderMap
  rw [← Category.assoc]
  change (pushout.inl _ _ ≫ ι) ≫ _ = _
  rw [placCorrectedRankOneUnaryIntervalInclusion, pushout.inl_desc]
  simp only [Category.assoc]
  let b := gammaHomotopy (𝟙 Z) m
  have h := congrArg PtSSet.toSSet.map (ParametrizedSpectrification.nablaZeroIso_inv_naturality b)
  simp only [Functor.map_comp] at h
  rw [show unary.map b = PtSSet.toSSet.map (b.hom.app (FinPt.of 1)) from rfl, ← h]
  have hi := congrArg (fun f : ((Z).nabla.tensor interval) ⟶ (C).nabla => PtSSet.toSSet.map (f.f 0))
    (endomorphismComparison_interval m)
  simp only [Spectrum.comp_f, Functor.map_comp] at hi
  let f := (placCorrectedRankOneUnaryFrameInclusion p q hpq ⊗ₘ 𝟙 interval) ≫ smashSimplex (Z).nabla
  let i := PtSSet.toSSet.map ((nablaTensInv Z interval).f 0)
  let c := PtSSet.toSSet.map ((GammaSpace.nablaMap b).f 0)
  have h0 : intervalToTensor p q hpq interval ≫ PtSSet.toSSet.map (tensObj Z interval).nablaZeroIso.inv =
      f ≫ i := rfl
  calc
    _ = (intervalToTensor p q hpq interval ≫ PtSSet.toSSet.map (tensObj Z interval).nablaZeroIso.inv) ≫ c :=
      (Category.assoc _ _ _).symm
    _ = (f ≫ i) ≫ c := congrArg (· ≫ c) h0
    _ = f ≫ i ≫ c := Category.assoc _ _ _
    _ = f ≫ PtSSet.toSSet.map ((StableAdams.FreeSequentialSpectra.homotopy (𝟙 (Z).nabla) (s)).f 0) ≫
      PtSSet.toSSet.map ((endomorphismComparison m).f 0) := congrArg (f ≫ ·) hi.symm
    _ = _ := Category.assoc _ _ _

private theorem product_transport {A B : SSet.{1}} (f : A ⟶ B)
    (x : SSet.toTop.obj A) (t : unitInterval) :
    SSet.toTop.map (f ⊗ₘ 𝟙 interval)
        ((productHomeoOfCompact A interval).symm (x, intervalHomeo t)) =
      (productHomeoOfCompact B interval).symm (SSet.toTop.map f x, intervalHomeo t) := by
  let z := (productHomeoOfCompact A interval).symm (x, intervalHomeo t)
  apply (productHomeoOfCompact B interval).injective
  rw [Homeomorph.apply_symm_apply]
  change coordEquiv B interval (SSet.toTop.map (f ⊗ₘ 𝟙 interval) z) = _
  rw [coordEquiv_apply, coord_naturality, ← coordEquiv_apply]
  change Prod.map (SSet.toTop.map f) (SSet.toTop.map (𝟙 interval)) (productHomeoOfCompact A interval z) = _
  rw [Homeomorph.apply_symm_apply, SSet.toTop.map_id]
  rfl

private abbrev torusIntoFull := ClosedMappingTorus.map (unaryAdams p q hpq) (fullAdams p q hpq)
  (frameInclusionReal p q hpq) (frameInclusion_adams_real p q hpq)

private abbrev gammaSpectrumTorus :=
  (ClosedMappingTorus.realizedSpectrumMap (endomorphismComparison m)).comp
    (ClosedMappingTorus.spectrumCompare (s))

/-- The complete ordinary unary torus comparison agrees with the corrected spectrum torus on both legs. -/
theorem placCorrectedRankOneUnaryIntervalTorusMap_toGamma :
    ((SSet.toTop.map (toGammaZero p q hpq)).hom.comp
      (placCorrectedRankOneUnaryIntervalTorusMap p q hpq)) =
      (gammaSpectrumTorus p q hpq).comp (torusIntoFull p q hpq) := by
  apply ClosedMappingTorus.continuousMap_ext (unaryAdams p q hpq)
  · intro x
    simp only [ContinuousMap.comp_apply, placCorrectedRankOneUnaryIntervalTorusMap_vertex,
      ClosedMappingTorus.map_vertex, ClosedMappingTorus.spectrumCompare_vertex]
    have h := congrArg SSet.toTop.map (toGammaZero_base p q hpq)
    simp only [Functor.map_comp] at h
    exact (ConcreteCategory.congr_hom h x).trans
      (endomorphismComparison_base_real m (frameInclusionReal p q hpq x)).symm
  · intro t x
    simp only [ContinuousMap.comp_apply, placCorrectedRankOneUnaryIntervalTorusMap_cylinder,
      ClosedMappingTorus.map_cylinder, ClosedMappingTorus.spectrumCompare_cylinder]
    let z := (productHomeoOfCompact (unaryFibre p q hpq) interval).symm (x, intervalHomeo t)
    have h := congrArg (fun f => SSet.toTop.map f z) (toGammaZero_interval p q hpq)
    simp only [Functor.map_comp, ConcreteCategory.comp_apply] at h
    rw [product_transport] at h
    exact h

private abbrev unaryFrame (frame : RankOneFrame p q) : (unaryFibre p q hpq) _⦋0⦌ :=
  ⟨⟨r₁, frame⟩, rfl⟩

private abbrev frameVertex (frame : RankOneFrame p q) :=
  RealizationPiZero.vertex (unaryFrame p q hpq frame)

private theorem frame_inclusion_vertex (frame : RankOneFrame p q) :
    frameInclusionReal p q hpq (frameVertex p q hpq frame) = framePoint p q hpq frame := by
  rw [← vertex_naturality]
  rfl

private def includedClosing (frame : RankOneFrame p q)
    (c : Path (unaryAdams p q hpq (frameVertex p q hpq frame)) (frameVertex p q hpq frame)) :
    Path (fullAdams p q hpq (framePoint p q hpq frame)) (framePoint p q hpq frame) :=
  (ClosedMappingTorus.mapClosingPath _ _ (frameInclusionReal p q hpq)
    (frameInclusion_adams_real p q hpq) _ c).cast
      (congrArg (fullAdams p q hpq) (frame_inclusion_vertex p q hpq frame)).symm
      (frame_inclusion_vertex p q hpq frame).symm

private theorem toGammaOmega_factor :
    placCorrectedRankOneUnaryToGammaOmegaSimplicial p q hpq =
      toGammaZero p q hpq ≫ PtSSet.toSSet.map (((C).nabla.qUnitHom).f 0) := by
  change ι ≫ PtSSet.toSSet.map (SegalGroupCompletionComparison.srcCmp C) = _
  unfold toGammaZero SegalGroupCompletionComparison.srcCmp
  rw [CategoryTheory.Functor.map_comp, Category.assoc]
  rfl

private abbrev gammaOmegaReal := (SSet.toTop.map (placCorrectedRankOneUnaryToGammaOmegaSimplicial p q hpq)).hom

private theorem forward_basepoint (frame : RankOneFrame p q) :
    gammaOmegaReal p q hpq (unaryVertex p q hpq (frameVertex p q hpq frame)) =
      placGammaCylinderOmegaRankOnePoint p q hpq frame := by
  have h := congrArg SSet.toTop.map (toGammaZero_base p q hpq)
  simp only [CategoryTheory.Functor.map_comp] at h
  have eq := ConcreteCategory.congr_hom h (frameVertex p q hpq frame)
  change (SSet.toTop.map (placCorrectedRankOneUnaryToGammaOmegaSimplicial p q hpq)).hom
    (unaryVertex p q hpq (frameVertex p q hpq frame)) = _
  rw [toGammaOmega_factor, SSet.toTop.map_comp]
  let A := ClosedMappingTorus.realizedSpectrumMap (C).nabla.qUnitHom
  let B := ClosedMappingTorus.realizedSpectrumMap (GammaSpace.nablaMap (gammaBase (𝟙 Z) m))
  exact (congrArg A eq).trans
    (congrArg (fun x => A (B x)) (frame_inclusion_vertex p q hpq frame))

/-- The whole unary forward loop maps to the same physical forward and return path in the corrected Q orbit. -/
theorem placCorrectedRankOneUnaryForwardLoop_toGamma (frame : RankOneFrame p q)
    (c : Path (unaryAdams p q hpq (frameVertex p q hpq frame)) (frameVertex p q hpq frame)) :
    ((placCorrectedRankOneUnaryForwardLoop p q hpq (frameVertex p q hpq frame) c).map
      (gammaOmegaReal p q hpq).continuous).cast (forward_basepoint p q hpq frame).symm
        (forward_basepoint p q hpq frame).symm =
      placGammaCylinderOmegaForwardLoop p q hpq frame (includedClosing p q hpq frame c) := by
  apply Path.ext
  funext t
  let v := frameVertex p q hpq frame
  let L := ClosedMappingTorus.loop (unaryAdams p q hpq) v c
  let A := ClosedMappingTorus.realizedSpectrumMap (C).nabla.qUnitHom
  have hm := ClosedMappingTorus.map_loop (unaryAdams p q hpq) (fullAdams p q hpq)
    (frameInclusionReal p q hpq) (frameInclusion_adams_real p q hpq) v c
  have hEval := congrArg (fun f => f t) hm
  have hPath : torusIntoFull p q hpq (L t) =
      ClosedMappingTorus.loop (fullAdams p q hpq) (framePoint p q hpq frame)
        (includedClosing p q hpq frame c) t := by
    refine hEval.trans ?_
    simp only [ClosedMappingTorus.loop, Path.trans_apply]
    split_ifs
    · exact congrArg (fun u => ClosedMappingTorus.cylinder (fullAdams p q hpq) (_, u))
        (frame_inclusion_vertex p q hpq frame)
    · rfl
  calc
    _ = A (((SSet.toTop.map (toGammaZero p q hpq)).hom.comp
        (placCorrectedRankOneUnaryIntervalTorusMap p q hpq)) (L t)) := by
      change (SSet.toTop.map (placCorrectedRankOneUnaryToGammaOmegaSimplicial p q hpq)).hom
        (placCorrectedRankOneUnaryIntervalTorusMap p q hpq (L t)) = _
      rw [toGammaOmega_factor, SSet.toTop.map_comp]
      rfl
    _ = A (gammaSpectrumTorus p q hpq (torusIntoFull p q hpq (L t))) :=
      congrArg A (ContinuousMap.congr_fun (placCorrectedRankOneUnaryIntervalTorusMap_toGamma p q hpq) (L t))
    _ = _ := congrArg (fun z => A (gammaSpectrumTorus p q hpq z)) hPath

end StableAdams.PLocalStableAdamsConjecture
