module

import all StableAdams.AlgebraicTopology.AdamsConjecture.GeneratorDegree.RankOneTorus.ZeroSectionTorusHomeomorph
import all StableAdams.AlgebraicTopology.AdamsConjecture.GeneratorDegree.TorusToOrbits.UpperArrow
import all StableAdams.AlgebraicTopology.AdamsConjecture.GeneratorDegree.RankOneTorus.BarSimplicialTorus
import all StableAdams.AlgebraicTopology.AdamsConjecture.GeneratorDegree.RankOneTorus.BarTorusLoop
import all StableAdams.AlgebraicTopology.AdamsConjecture.GeneratorDegree.RankOneTorus.SingularFiberInclusion
import all StableAdams.AlgebraicTopology.AdamsConjecture.GeneratorDegree.RankOneTorus.SingularHomotopyEquiv
import all StableAdams.AlgebraicTopology.GammaSpace.MappingTorus.Realization.SimplicialTorusMap
public import StableAdams.AlgebraicTopology.AdamsConjecture.GeneratorDegree.TorusToOrbits.FractureTorusToCylinder
public import StableAdams.AlgebraicTopology.AdamsConjecture.GeneratorDegree.TorusToOrbits.SimplicialTorusToCylinder
import StableAdams.AlgebraicTopology.AdamsConjecture.GeneratorDegree.TorusToOrbits.SimplicialTorusRealization

@[expose] public section

open CategoryTheory Simplicial StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.GammaSpaceConnectedCover
open StableAdams.ArithmeticFractureSquare StableAdams.ArithmeticFractureSquare.ClassicalAdams
open StableAdams.ArithmeticFractureSquare.ClassicalAdams.ClosedMappingTorus
open StableAdams.ArithmeticFractureSquare.ClassicalAdams.SegalInterval
open StableAdams.ArithmeticFractureSquare.ClassicalAdams.RankOneFractureMappingTorus
open StableAdams.SectionedFibrationClassification.CBar StableAdams.PLocalStableAdamsConjecture.LeftLegTrace

noncomputable section

namespace StableAdams.PLocalStableAdamsConjecture

set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 8192
set_option maxHeartbeats 2800000
set_option quotPrecheck false

open private f b a fibre from StableAdams.AlgebraicTopology.AdamsConjecture.GeneratorDegree.RankOneTorus.ZeroSectionTorusHomeomorph
open private originalBase originalAdams from StableAdams.AlgebraicTopology.AdamsConjecture.GeneratorDegree.TorusToOrbits.UpperArrow
open private fibreAdams from StableAdams.AlgebraicTopology.AdamsConjecture.GeneratorDegree.RankOneTorus.BarSimplicialTorus
open private unaryAdams from StableAdams.AlgebraicTopology.AdamsConjecture.GeneratorDegree.RankOneTorus.BarTorusLoop
open private singularReal gammaZero from StableAdams.AlgebraicTopology.AdamsConjecture.GeneratorDegree.RankOneTorus.SingularFiberInclusion
open private singAdamsReal from StableAdams.AlgebraicTopology.AdamsConjecture.GeneratorDegree.RankOneTorus.SingularHomotopyEquiv
open private realized_equivariance from StableAdams.AlgebraicTopology.GammaSpace.MappingTorus.Realization.SimplicialTorusMap

variable (p q : ℕ) [Fact p.Prime] [Fact q.Prime]

local notation "emb" => wittComplexEmbedding q
local notation "Bpre" => arithmeticFractureBGL p emb (completedPointBaseVertex p) (pairingBaseVertex p) (etaleBaseVertex p) (etaleBaseVertex p) (etaleBaseVertex p)
local notation "A" => fracAdamsMap p emb (completedPointBaseVertex p) (pairingBaseVertex p) (etaleBaseVertex p) (etaleBaseVertex p) (etaleBaseVertex p)
local notation "X" => singularLocalTwoSphere p
local notation "Z" => originalBase p q
local notation "m" => originalAdams p q
local notation "s" => singAdams p emb (completedPointBaseVertex p) (pairingBaseVertex p) (etaleBaseVertex p) (etaleBaseVertex p) (etaleBaseVertex p)
local notation "S" => SgB Z
local notation "u" => uB Z
local notation "hu" => uB_adams p emb (completedPointBaseVertex p) (pairingBaseVertex p) (etaleBaseVertex p) (etaleBaseVertex p) (etaleBaseVertex p)
local notation "Fu" => GammaSpace.nablaMap (cylMap m s u hu)
local notation "F" => f p q
local notation "SF" => singularReal.map F
local notation "H₀" => realizedEndTorusHomeo F
local notation "Hₛ" => realizedEndTorusHomeo SF
local notation "O" => segalOriginalOrdinaryCompare p emb (completedPointBaseVertex p) (pairingBaseVertex p) (etaleBaseVertex p) (etaleBaseVertex p) (etaleBaseVertex p)

private def singularEntranceReal :
    C(Torus (singAdamsReal p q), SSet.toTop.obj (gammaZero.obj (gammaCylinder (𝟙 S) s))) :=
  (SSet.toTop.map (placRankOneSingularSimplicialTorusToGamma p q)).hom.comp
    (Hₛ : C(_, _))

private theorem originalSquare (z : Torus (b p q)) :
    realizedSpectrumMap Fu (O z) =
      singularEntranceReal p q (placOriginalRankOneTorusSingularize p q z) := by
  have huMap :
      SSet.toTop.map (placOriginalRankOneSimplicialTorusSingularUnit p q) (H₀ z) =
        Hₛ (placOriginalRankOneTorusSingularize p q z) :=
    realizedEndTorusHomeo_natural F SF (sSetTopAdj.unit.app (fibre p q))
      (sSetTopAdj.unit.naturality F) z
  have h := congrArg (fun k => SSet.toTop.map k (H₀ z))
    (placOriginalRankOneSimplicialTorusToGamma_singular p q)
  simp only [CategoryTheory.Functor.map_comp, ConcreteCategory.comp_apply] at h
  exact (congrArg (realizedSpectrumMap Fu)
      (placOriginalRankOneSimplicialTorusToGamma_realized p q z).symm).trans
    (h.trans (congrArg (SSet.toTop.map (placRankOneSingularSimplicialTorusToGamma p q)).hom huMap))

variable (hpq : p ≠ q)

local notation "hR" => isSectioned_reedyFibrant_arithmeticFractureBGL p q hpq
local notation "hA" => fractureAdamsOperation_isEquiv p q hpq
local notation "C0" => rfZeroRigidBarGamma Bpre X hR
local notation "c" => rfZeroRigidBarGammaAdams Bpre A X hR hA
local notation "v" => rfZeroRigidBarGammaEval Bpre X hR
local notation "hv" => original_rf_zero_gamma_eval_adams Bpre A X hR hA
local notation "Fv" => GammaSpace.nablaMap (cylMap c s v hv)
local notation "CF" => fibreAdams p q hpq
local notation "H꜀" => realizedEndTorusHomeo CF

private def correctedFibreSingularTorus :
    C(Torus (unaryAdams p q hpq), Torus (singAdamsReal p q)) :=
  let e := placCorrectedRankOneUnaryFibreEvaluation p q hpq
  let he := placCorrectedRankOneUnaryFibreEvaluation_adams p q hpq
  map (unaryAdams p q hpq) (singAdamsReal p q) (SSet.toTop.map e).hom
    (realized_equivariance CF SF e he)

/-- The whole corrected torus entrance is the realization of its actual strict Γ comparison. -/
def placCorrectedRankOneTorusToGamma :
    C(Torus (unaryAdams p q hpq), SSet.toTop.obj (gammaZero.obj (gammaCylinder (𝟙 C0) c))) :=
  (SSet.toTop.map (placCorrectedRankOneSimplicialTorusToGamma p q hpq)).hom.comp
    (H꜀ : C(_, _))

private theorem correctedSquare (z : Torus (unaryAdams p q hpq)) :
    realizedSpectrumMap Fv (placCorrectedRankOneTorusToGamma p q hpq z) =
      singularEntranceReal p q (correctedFibreSingularTorus p q hpq z) := by
  have hvMap :
      SSet.toTop.map (placCorrectedRankOneSimplicialTorusSingularEvaluation p q hpq) (H꜀ z) =
        Hₛ (correctedFibreSingularTorus p q hpq z) :=
    realizedEndTorusHomeo_natural CF SF (placCorrectedRankOneUnaryFibreEvaluation p q hpq)
      (placCorrectedRankOneUnaryFibreEvaluation_adams p q hpq) z
  have h := congrArg (fun k => SSet.toTop.map k (H꜀ z))
    (placCorrectedRankOneSimplicialTorusToGamma_singular p q hpq)
  simp only [CategoryTheory.Functor.map_comp, ConcreteCategory.comp_apply] at h
  exact h.trans (congrArg (SSet.toTop.map (placRankOneSingularSimplicialTorusToGamma p q)).hom hvMap)

private theorem originalTorusEvaluation (z : Torus (unaryAdams p q hpq)) :
    placMarkedLocalizedRankOneTorusHomeo p q (placCorrectedRankOneUnaryToOriginalLocalizedTorus p q hpq z) =
      placOriginalRankOneTorusSingularCounit p q (correctedFibreSingularTorus p q hpq z) := by
  let H := placMarkedLocalizedRankOneTorusHomeo p q
  let e := placCorrectedRankOneUnaryToOriginalFibre p q hpq
  let he := placCorrectedRankOneUnaryToOriginalFibre_adams p q hpq
  change H (H.symm (map (unaryAdams p q hpq) (b p q) e he z)) = _
  rw [Homeomorph.apply_symm_apply]
  induction z using Quot.ind with
  | mk z => cases z <;> rfl

/-- The two whole ordinary rank-one maps agree by an actual homotopy
after evaluation in the common singular Γ cylinder. -/
theorem placCorrectedRankOneTorusToGamma_singularHomotopy :
    ((realizedSpectrumMap Fu).comp ((placMarkedLocalizedRankOneToOriginalGammaCylinder p q).comp
      (placCorrectedRankOneUnaryToOriginalLocalizedTorus p q hpq))).Homotopic
      ((realizedSpectrumMap Fv).comp (placCorrectedRankOneTorusToGamma p q hpq)) := by
  let G := singularEntranceReal p q
  let L := placOriginalRankOneTorusSingularize p q
  let R := placOriginalRankOneTorusSingularCounit p q
  let V := correctedFibreSingularTorus p q hpq
  have original :
      (realizedSpectrumMap Fu).comp ((placMarkedLocalizedRankOneToOriginalGammaCylinder p q).comp
        (placCorrectedRankOneUnaryToOriginalLocalizedTorus p q hpq)) = G.comp ((L.comp R).comp V) := by
    apply ContinuousMap.ext
    intro z
    change realizedSpectrumMap Fu (O (placMarkedLocalizedRankOneTorusHomeo p q
      (placCorrectedRankOneUnaryToOriginalLocalizedTorus p q hpq z))) = G (L (R (V z)))
    rw [originalTorusEvaluation, originalSquare]
  have corrected :
      (realizedSpectrumMap Fv).comp (placCorrectedRankOneTorusToGamma p q hpq) = G.comp V := by
    exact ContinuousMap.ext (correctedSquare p q hpq)
  have h : (L.comp R).Homotopic (ContinuousMap.id _) :=
    (placOriginalRankOneTorusSingularEquiv p q).right_inv
  rw [original, corrected]
  simpa only [ContinuousMap.id_comp] using
    (ContinuousMap.Homotopic.refl G).comp (h.comp (ContinuousMap.Homotopic.refl V))

end StableAdams.PLocalStableAdamsConjecture
