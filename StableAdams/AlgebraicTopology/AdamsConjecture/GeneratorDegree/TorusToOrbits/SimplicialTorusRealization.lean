module

public import StableAdams.AlgebraicTopology.AdamsConjecture.GeneratorDegree.TorusToOrbits.SimplicialTorusToCylinder
public import StableAdams.AlgebraicTopology.AdamsConjecture.GeneratorDegree.RankOneTorus.BarTorusHomeomorph
import all StableAdams.AlgebraicTopology.AdamsConjecture.GeneratorDegree.RankOneTorus.ZeroSectionTorusHomeomorph
import all StableAdams.AlgebraicTopology.AdamsConjecture.GeneratorDegree.TorusToOrbits.UpperArrow
import all StableAdams.AlgebraicTopology.AdamsConjecture.GeneratorDegree.RankOneTorus.SingularFiberInclusion
import all StableAdams.AlgebraicTopology.AdamsConjecture.GeneratorDegree.RankOneTorus.BarSimplicialTorus
import all StableAdams.AlgebraicTopology.GammaSpace.MappingTorus.Realization.IntervalTensor
import all StableAdams.AlgebraicTopology.GammaSpace.MappingTorus.Realization.SimplicialTorusComparison
public import StableAdams.AlgebraicTopology.AdamsConjecture.GeneratorDegree.TorusToOrbits.IntegralRank.OrdinaryCylinderFundamentalGroup
import StableAdams.AlgebraicTopology.AdamsConjecture.GeneratorDegree.TorusToOrbits.IntegralRank.OrdinaryCylinderTorusMap

@[expose] public section

open CategoryTheory Limits Simplicial MonoidalCategory StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.Spectrum
open StableAdams.ArithmeticFractureSquare StableAdams.ArithmeticFractureSquare.ClassicalAdams
open StableAdams.ArithmeticFractureSquare.ClassicalAdams.ClosedMappingTorus
open StableAdams.ArithmeticFractureSquare.ClassicalAdams.SegalInterval
open StableAdams.ArithmeticFractureSquare.ClassicalAdams.RankOneFractureMappingTorus
open StableAdams.SequentialMappingCone.SequentialCone StableAdams.SectionedFibrationClassification.BFGamma StableAdams.SectionedFibrationClassification.CBar StableAdams.PLocalStableAdamsConjecture.LeftLegTrace

noncomputable section

namespace StableAdams.PLocalStableAdamsConjecture

set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 8192
set_option maxHeartbeats 2600000
set_option quotPrecheck false

open private f b from StableAdams.AlgebraicTopology.AdamsConjecture.GeneratorDegree.RankOneTorus.ZeroSectionTorusHomeomorph
open private originalBase originalAdams from StableAdams.AlgebraicTopology.AdamsConjecture.GeneratorDegree.TorusToOrbits.UpperArrow
open private originalEntrance unaryIso from StableAdams.AlgebraicTopology.AdamsConjecture.GeneratorDegree.RankOneTorus.SingularFiberInclusion
open private fibreAdams from StableAdams.AlgebraicTopology.AdamsConjecture.GeneratorDegree.RankOneTorus.BarSimplicialTorus
open private productInterval_natural from StableAdams.AlgebraicTopology.GammaSpace.MappingTorus.Realization.IntervalTensor
open private gammaCylinderLeg from StableAdams.AlgebraicTopology.GammaSpace.MappingTorus.Realization.SimplicialTorusComparison

variable (p q : ℕ) [Fact p.Prime] [Fact q.Prime]

local notation "E" => wittComplexEmbedding q
local notation "F" => f p q
local notation "Z" => originalBase p q
local notation "m" => originalAdams p q
local notation "I" => originalEntrance p q
local notation "hI" => RankOneFractureZero.incl_adams p E (completedPointBaseVertex p) (pairingBaseVertex p) (etaleBaseVertex p) (etaleBaseVertex p) (etaleBaseVertex p)
local notation "O" => segalOriginalOrdinaryCompare p E (completedPointBaseVertex p) (pairingBaseVertex p) (etaleBaseVertex p) (etaleBaseVertex p) (etaleBaseVertex p)

/-- The strict simplicial entrance realizes to the original whole ordinary Γ comparison. -/
theorem placOriginalRankOneSimplicialTorusToGamma_realized (z : Torus (b p q)) :
    SSet.toTop.map (placOriginalRankOneSimplicialTorusToGamma p q) (realizedEndTorusHomeo F z) = O z := by
  induction z using Quot.ind with
  | mk z =>
    rcases z with x | ⟨t, x⟩
    · change SSet.toTop.map (simplicialTorusToGamma F m I hI)
        (realizedEndTorusHomeo F (vertex (b p q) x)) = O (vertex (b p q) x)
      rw [realizedEndTorusHomeo_vertex, ← ConcreteCategory.comp_apply, ← Functor.map_comp,
        simplicialTorusToGamma_vertex, Functor.map_comp, ConcreteCategory.comp_apply,
        segalOriginalOrdinaryCompare_vertex]
      rfl
    · change SSet.toTop.map (simplicialTorusToGamma F m I hI)
        (realizedEndTorusHomeo F (cylinder (b p q) (t, x))) = O (cylinder (b p q) (t, x))
      rw [realizedEndTorusHomeo_cylinder, ← ConcreteCategory.comp_apply, ← Functor.map_comp,
        simplicialTorusToGamma_cylinder, Functor.map_comp, ConcreteCategory.comp_apply,
        segalOriginalOrdinaryCompare_cylinder]
      have hh := productInterval_natural I x t
      change SSet.toTop.map ((I) ⊗ₘ 𝟙 interval) (simplicialTorusPrismHomeo _ (t, x)) = _ at hh
      refine (congrArg (fun w => SSet.toTop.map (gammaCylinderLeg m) w) hh).trans ?_
      unfold gammaCylinderLeg
      rw [Functor.map_comp, ConcreteCategory.comp_apply]
      rfl

variable (hpq : p ≠ q)

local notation "Bpre" => arithmeticFractureBGL p E (completedPointBaseVertex p) (pairingBaseVertex p) (etaleBaseVertex p) (etaleBaseVertex p) (etaleBaseVertex p)
local notation "A" => fracAdamsMap p E (completedPointBaseVertex p) (pairingBaseVertex p) (etaleBaseVertex p) (etaleBaseVertex p) (etaleBaseVertex p)
local notation "X" => singularLocalTwoSphere p
local notation "hR" => isSectioned_reedyFibrant_arithmeticFractureBGL p q hpq
local notation "hA" => fractureAdamsOperation_isEquiv p q hpq
local notation "C" => rfZeroRigidBarGamma Bpre X hR
local notation "c" => rfZeroRigidBarGammaAdams Bpre A X hR hA
local notation "CF" => fibreAdams p q hpq

/-- The strict corrected full-interval map is the existing unary inclusion with its zero identification. -/
theorem placCorrectedRankOneSimplicialTorusToGamma_unary :
    placCorrectedRankOneSimplicialTorusToGamma p q hpq =
      (placCorrectedRankOneUnaryIntervalProductIso p q hpq).hom ≫
        placCorrectedRankOneUnaryIntervalInclusion p q hpq ≫ unaryIso (gammaCylinder (𝟙 C) c) := by
  let i := placCorrectedRankOneUnaryFibreEntrance p q hpq
  let h := placCorrectedRankOneUnaryFibreEntrance_adams p q hpq
  apply pushout.hom_ext
  · change simplicialTorusCylinder CF ≫ simplicialTorusToGamma CF c i h =
      simplicialTorusCylinder CF ≫ ((placCorrectedRankOneUnaryIntervalProductIso p q hpq).hom ≫ _)
    rw [simplicialTorusToGamma_cylinder, ← Category.assoc (simplicialTorusCylinder CF)]
    change _ = (simplicialTorusCylinder CF ≫ (simplicialEndPushoutProductIso CF).hom) ≫ _
    rw [simplicialEndPushoutProductIso_cylinder]
    simp only [placCorrectedRankOneUnaryIntervalInclusion, pushout.inl_desc_assoc, Category.assoc]
    rfl
  · change simplicialTorusVertex CF ≫ simplicialTorusToGamma CF c i h =
      simplicialTorusVertex CF ≫ ((placCorrectedRankOneUnaryIntervalProductIso p q hpq).hom ≫ _)
    rw [simplicialTorusToGamma_vertex, ← Category.assoc (simplicialTorusVertex CF)]
    change _ = (simplicialTorusVertex CF ≫ (simplicialEndPushoutProductIso CF).hom) ≫ _
    rw [simplicialEndPushoutProductIso_vertex]
    simp only [placCorrectedRankOneUnaryIntervalInclusion, pushout.inr_desc_assoc, Category.assoc]
    rfl

end StableAdams.PLocalStableAdamsConjecture
