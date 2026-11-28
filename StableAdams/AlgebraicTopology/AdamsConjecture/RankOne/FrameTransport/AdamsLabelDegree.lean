module

public import StableAdams.AlgebraicTopology.SphericalFibration.Principalization.EquivalenceSubspace.OrbitMap
public import StableAdams.RingTheory.Localization.AtPrime.IntModelRingEquiv
public import StableAdams.AlgebraicTopology.AdamsConjecture.GeneratorDegree.MappingTorusComparison.ZeroSectionIso
public import StableAdams.AlgebraicTopology.AdamsConjecture.FractureSquare.LocalizationZigzag.BasePoint
public import StableAdams.AlgebraicTopology.AdamsConjecture.GeneratorDegree.FiberFraming.VerticalCorrection
import StableAdams.AlgebraicTopology.AdamsConjecture.RankOne.FrameTransport.AdamsLabelHomotopyGroups
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory Opposite Simplicial Topology
open StableAdams.GammaSpaceHomotopyTheory.RealizationPiZero
open StableAdams.ArithmeticFractureSquare StableAdams.ArithmeticFractureSquare.RigidReedyU StableAdams.ArithmeticFractureSquare.RigidReedyU.AdamsTop
open StableAdams.ArithmeticFractureSquare.Serre StableAdams.ArithmeticFractureSquare.CompactTest
open StableAdams.ArithmeticFractureSquare.ClassicalAdams.RankOneFractureZero
open StableAdams.ArithmeticFractureSquare.ClassicalAdams.RankOneFractureMappingTorus
open StableAdams.ConnectiveComplexKTheory.GammaSpaceRigidSections StableAdams.ConnectiveComplexKTheory.Principalization
open StableAdams.RankOneFiberDegree StableAdams.SectionedSmashFibration.Fibrewise StableAdams.SuspendedPowerMapDegree.PLocalCoefficient

open scoped unitInterval

noncomputable section
set_option quotPrecheck false

namespace StableAdams.SectionedFibrationClassification.CBar

variable (p q : ℕ) [Fact p.Prime] [Fact q.Prime] (hpq : p ≠ q)

local notation "emb" => StableAdams.ArithmeticFractureSquare.wittComplexEmbedding q
local notation "P" => completedPointBaseVertex p
local notation "Sm" => pairingBaseVertex p
local notation "em" => etaleBaseVertex p
local notation "Bpre" => AFS.afsObj (kapAn p emb P Sm em em em)
local notation "R" => Constr.RF.obj Bpre
local notation "U" => zeroRS 1
local notation "J" => op ⦋0⦌
local notation "D" => (R).X.sec 1 rankOne ⋙ SSet.toTop
local notation "L" => ((Bpre).X.sec 1 rankOne).obj U
local notation "ηsec" => (secNat (Constr.ηR.app Bpre) 1 rankOne).app U
local notation "i" => (rankOneZeroSectionIso p emb P Sm em em em).hom
local notation "ψ" => Constr.RF.map (psiAFSTop p emb P Sm em em em)
local notation "α" => f₁ p emb P Sm em em em
local notation "Φ" => realSections ψ 1 rankOne
local notation "Y" X => rankOneFactors X rankOne
local notation "y" x => (ηsec ≫ i).app J x
local notation "b" x => SSet.toTop.map ηsec (vertex x)

include hpq in
set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 900000 in
theorem rf_principal_frame_literal_label_scalar
    (X : SmashPow.PtSSet.{1}) (H : RigidHyp (Y X) D)
    (hψ : ∀ j z, IsCubicalWeakEquivalence (fibφ Φ j z))
    (x : (L).obj J) (f : PFib H (b x))
    (c : Path (vertex ((α).app J (y x))) (vertex (y x)))
    (w : ∀ j : Fin 1, C(Fib D (sing j) (b x), (Y X).Y j))
    (hw : ∀ j, IsPtdHE (w j) (secF D (sing j) (b x)) ((Y X).y₀ j))
    (K : ∀ j, ((initialFrameMap (Yf := Y X) (E := D) (ContinuousMap.const I (b x)) f.val
        (show bP (Y X) D f.val = b x from bF_pNat H f) j).comp (w j)).HomotopyRel
          (ContinuousMap.id _) {secF D (sing j) (b x)}) :
    ∃ (τ : C(I, PE (Y X) D)) (hr : bP _ _ (τ 1) = b x),
      τ 0 = postP Φ H hψ f.val ∧
      (∀ t, SSet.toTop.map i (bP _ _ (τ t)) = c t) ∧
      let g := rankOneF3_vertical_label Bpre X rankOne (b x) (τ 1) hr w hw
      (∀ j : Fin 1, SSet.homologyMap (TopCat.toSSet.map (TopCat.ofHom (toCM (gt g j))))
        (targetCoeff p) 2 = (q : ℤ) • 𝟙 _) ∧
      (∃ v : Path (τ 1) (actP g f.val),
        ∀ t, SSet.toTop.map i (bP _ _ (v t)) = vertex (y x)) ∧
      (frameJ Bpre X rankOne U).app (op ⦋1⦌)
        (correctedFrameSimplex Bpre X rankOne g f.val) = forwardFrameSimplex X rankOne g := by
  obtain ⟨_, _, τ, hr, hstart, hclock, hscalar, _, hcorr, hedge⟩ :=
    rf_principal_frame_literal_label_with_basedPi p q hpq X H hψ x f c w hw K
  exact ⟨τ, hr, hstart, hclock, hscalar, hcorr, hedge⟩

end StableAdams.SectionedFibrationClassification.CBar
