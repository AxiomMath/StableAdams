module

public import StableAdams.AlgebraicTopology.SphericalFibration.Principalization.EquivalenceSubspace.OrbitMap
public import StableAdams.AlgebraicTopology.AdamsConjecture.RankOne.BlockQuotient.StrictToHomotopyFiberPi
public import StableAdams.AlgebraicTopology.AdamsConjecture.RankOne.BlockQuotient.FiberHomeomorph
public import StableAdams.RingTheory.Localization.AtPrime.IntModelRingEquiv
public import StableAdams.AlgebraicTopology.AdamsConjecture.GeneratorDegree.MappingTorusComparison.ZeroSectionIso
public import StableAdams.AlgebraicTopology.AdamsConjecture.FractureSquare.LocalizationZigzag.BasePoint
public import StableAdams.AlgebraicTopology.AdamsConjecture.GeneratorDegree.FiberFraming.VerticalCorrection
import StableAdams.AlgebraicTopology.AdamsConjecture.RankOne.FrameTransport.LabelDegreeOfTransport
import StableAdams.AlgebraicTopology.AdamsConjecture.RankOne.FrameTransport.TransportSection
import StableAdams.AlgebraicTopology.AdamsConjecture.RankOne.BlockQuotient.FrameTransportDegree
import StableAdams.AlgebraicTopology.AdamsConjecture.RankOne.BlockQuotient.Transport
import StableAdams.Tactic.Extensions

@[expose] public section

/-! The degree and based action of one literal marked frame label. -/

open CategoryTheory Opposite Simplicial Topology StableAdams.GammaSpaceHomotopyTheory
open StableAdams.GammaSpaceHomotopyTheory.RealizationPiZero
open StableAdams.ArithmeticFractureSquare StableAdams.ArithmeticFractureSquare.RigidReedyU StableAdams.ArithmeticFractureSquare.RigidReedyU.AdamsTop
open StableAdams.ArithmeticFractureSquare.Serre StableAdams.ArithmeticFractureSquare.SerreSingularTransport StableAdams.ArithmeticFractureSquare.CompactTest
open StableAdams.ArithmeticFractureSquare.ClassicalAdams.RankOneFractureZero
open StableAdams.ArithmeticFractureSquare.ClassicalAdams.RankOneFractureMappingTorus
open StableAdams.ConnectiveComplexKTheory.GammaSpaceRigidSections StableAdams.ConnectiveComplexKTheory.Principalization
open StableAdams.RankOneFiberDegree StableAdams.SectionedSmashFibration StableAdams.SectionedSmashFibration.SectionedGammaSpace StableAdams.SectionedSmashFibration.Fibrewise StableAdams.SuspendedPowerMapDegree.PLocalCoefficient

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


local notation "d" => (𝟙 (FinPt.of 1) : FinPt.Hom (FinPt.of 1) (FinPt.of 1))
local notation "pre" => psiAFSTop p emb P Sm em em em
local notation "Q" j => realizedBlockProjection (R).X d rankOne j
local notation "f₀" => realizedSectionMap ψ 1 rankOne U
local notation "FB" j => realizedProjection R 1 rankOne (sing j)
local notation "B" => Bse D

include hpq in
set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 2400000 in
/-- The same returned marked frame label has degree (q), and its based
homotopy-group map is the actual quotient return in frame coordinates. -/
theorem rf_principal_frame_literal_label_with_basedPi
    (X : SmashPow.PtSSet.{1}) (H : RigidHyp (Y X) D)
    (hψ : ∀ j z, IsCubicalWeakEquivalence (fibφ Φ j z))
    (x : (L).obj J) (f : PFib H (b x))
    (c : Path (vertex ((α).app J (y x))) (vertex (y x)))
    (w : ∀ j : Fin 1, C(Fib D (sing j) (b x), (Y X).Y j))
    (hw : ∀ j, IsPtdHE (w j) (secF D (sing j) (b x)) ((Y X).y₀ j))
    (K : ∀ j, ((initialFrameMap (Yf := Y X) (E := D) (ContinuousMap.const I (b x)) f.val
        (show bP (Y X) D f.val = b x from bF_pNat H f) j).comp (w j)).HomotopyRel
          (ContinuousMap.id _) {secF D (sing j) (b x)}) :
    let β : C(I, B) :=
      (SSet.toTop.map (rankOneZeroSectionIso p emb P Sm em em em).inv).hom.comp c.toContinuousMap
    ∃ (hstart : β 0 = f₀ (b x)) (hreturn : β 1 = b x)
      (τ : C(I, PE (Y X) D)) (hr : bP _ _ (τ 1) = b x),
      τ 0 = postP Φ H hψ f.val ∧
      (∀ t, SSet.toTop.map i (bP _ _ (τ t)) = c t) ∧
      let g := rankOneF3_vertical_label Bpre X rankOne (b x) (τ 1) hr w hw
      (∀ j : Fin 1,
        let space := TopCat.of ((Y X).Y j)
        SSet.homologyMap (TopCat.toSSet.map (TopCat.ofHom (toCM (gt g j))))
          (targetCoeff p) 2 =
            (q : ℤ) • 𝟙 ((TopCat.toSSet.obj space).homology (targetCoeff p) 2)) ∧
      (∀ j : Fin 1,
        let F₀ := fiberTop (FB j) (b x)
        let F₁ := fiberTop (Q j) (b x)
        let z : F₁ := quotientPoint (R).X d rankOne j.succ (b x)
        let fwd : C((Y X).Y j, F₀) :=
          initialFrameMap (Yf := Y X) (E := D) (ContinuousMap.const I (b x)) f.val
            (show bP (Y X) D f.val = b x from bF_pNat H f) j
        let e := replacedUnaryBlockFibreHomeo Bpre rankOne j (b x)
        let forward := (e : C(F₀, F₁)).comp fwd
        let back := (w j).comp (e.symm : C(F₁, F₀))
        let mark := (Y X).y₀ j
        let label := toCM (gt g j)
        ∃ (hfwd : forward mark = z) (hback : back z = mark) (hl : label mark = mark),
          ∀ (k : ℕ) (v : HomotopyGroup (Fin k) ((Y X).Y j) mark),
            StableAdams.CubicalRelativeHomotopy.HomotopyGroup.map label hl v =
              StableAdams.CubicalRelativeHomotopy.HomotopyGroup.map back hback
                (replacedBlockDerivedReturnOnStrictPi pre d rankOne j (b x) ⟨β, hstart, hreturn⟩ k
                  (StableAdams.CubicalRelativeHomotopy.HomotopyGroup.map forward hfwd v))) ∧
      (∃ v : Path (τ 1) (actP g f.val),
        ∀ t, SSet.toTop.map i (bP _ _ (v t)) = vertex (y x)) ∧
      (frameJ Bpre X rankOne U).app (op ⦋1⦌)
        (correctedFrameSimplex Bpre X rankOne g f.val) = forwardFrameSimplex X rankOne g := by
  intro β
  obtain ⟨hstart, hreturn, T, hT, τ, hr, h₀, hsec, hτ₀, _, hclock, hlabel, hc, he⟩ :=
    rf_principal_frame_transport_label_section p emb P Sm em em em X H hψ x f c w hw K
  let g := rankOneF3_vertical_label Bpre X rankOne (b x) (τ 1) hr w hw
  refine ⟨hstart, hreturn, τ, hr, hτ₀, hclock, ?_, ?_, hc, he⟩
  · intro j
    exact rf_principal_frame_label_scalar_of_transport_degree p emb P Sm em em em X H x f j
      (w j) (K j) β (T j) (hT j) hstart hreturn g (hlabel j)
      (rf_principal_frame_marked_unary_transport_degree_via_block p q hpq j (b x) β (T j)
        (hT j) (h₀ j) hstart hreturn)
  · intro j
    let fwd := initialFrameMap (Yf := Y X) (E := D) (ContinuousMap.const I (b x)) f.val
      (show bP (Y X) D f.val = b x from bF_pNat H f) j
    have hfwd : fwd ((Y X).y₀ j) = secF D (sing j) (b x) :=
      (initialFrameMap_pointed _ _ (bF_pNat H f) j).1
    exact replacedUnaryBlockTransport_framePi pre rankOne j (b x) β (T j)
      (hT j) hstart hreturn (h₀ j) (hsec j) ((Y X).y₀ j) fwd (w j)
      hfwd (hw j).1 (toCM (gt g j)) (hlabel j)

end StableAdams.SectionedFibrationClassification.CBar
