module

public import StableAdams.AlgebraicTopology.AdamsConjecture.GeneratorDegree.FiberFraming.TransportFiberMap
public import StableAdams.AlgebraicTopology.SphericalFibration.SectionedFibration.Principalization.Pushforward.TargetCompatibility
public import StableAdams.AlgebraicTopology.AdamsConjecture.GeneratorDegree.RankOneTorus.GradingFiber
public import StableAdams.AlgebraicTopology.SphericalFibration.Principalization.EquivalenceSubspace.OrbitMap
public import StableAdams.AlgebraicTopology.AdamsConjecture.RankOne.FrameTransport.FramePathLifting
public import StableAdams.AlgebraicTopology.AdamsConjecture.RankOne.FrameTransport.SectionDiagram
public import StableAdams.RingTheory.Localization.AtPrime.IntModelRingEquiv
import StableAdams.AlgebraicTopology.SingularHomology.SelfMapDegree.PLocalCoefficient
import StableAdams.AlgebraicTopology.AdamsConjecture.RankOne.FrameTransport.InitialFrameInverse
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory Opposite Simplicial AlgebraicGeometry
open StableAdams.GammaSpaceHomotopyTheory StableAdams.ArithmeticFractureSquare StableAdams.AlgebraicPermutativeCategories StableAdams.AlgebraicPermutativeCategories.FullDomain StableAdams.AlgebraicPermutativeCategories.EtGamma
open StableAdams.ConnectiveComplexKTheory.GammaSpaceRigidSections StableAdams.ConnectiveComplexKTheory.Principalization
open StableAdams.EtaleHomotopyType StableAdams.EtaleHomotopyType.RigidNerveEtaleComparison
open StableAdams.ArithmeticFractureSquare.ModP StableAdams.ArithmeticFractureSquare.ModP.Et StableAdams.ArithmeticFractureSquare.PointNerve
open StableAdams.ArithmeticFractureSquare.RigidReedyU StableAdams.ArithmeticFractureSquare.RigidReedyU.AdamsTop
open StableAdams.ArithmeticFractureSquare.ClassicalAdams.RankOneFractureZero
open StableAdams.GammaSpaceHomotopyTheory.RealizationPiZero StableAdams.RankOneFiberDegree StableAdams.SectionedSmashFibration.Fibrewise

open StableAdams.ArithmeticFractureSquare.Serre StableAdams.ArithmeticFractureSquare.SerreSingularTransport
open StableAdams.ArithmeticFractureSquare.SimplicialModel StableAdams.ArithmeticFractureSquare.CompactTest StableAdams.SuspendedPowerMapDegree.PLocalCoefficient
open scoped unitInterval

noncomputable section
set_option quotPrecheck false

namespace StableAdams.SectionedFibrationClassification.CBar

variable (p : ℕ) [Fact p.Prime] {q : ℕ} [Fact q.Prime]
  (E : ComplexEmbedding q)
  (eP : Vtx (ptsF (StableAdams.ArithmeticFractureSquare.Totalization.completionFunctor₀ p)))
  (eS : Vtx (setF (StableAdams.ArithmeticFractureSquare.Totalization.completionFunctor₀ p) ⋙
    ihom (etC ℂ (StableAdams.ArithmeticFractureSquare.Totalization.completionFunctor₀ p) (constSpec ℂ))))
  (eE e₁ e₃ : Vtx (etF (StableAdams.ArithmeticFractureSquare.Totalization.completionFunctor₀ p) ⋙
    ihom (etC ℂ (StableAdams.ArithmeticFractureSquare.Totalization.completionFunctor₀ p) (constSpec ℂ))))

local notation "Bpre" => AFS.afsObj (kapAn p E eP eS eE e₁ e₃)
local notation "R" => Constr.RF.obj Bpre
local notation "U" => zeroRS 1
local notation "D" => (R).X.sec 1 rankOne ⋙ SSet.toTop
local notation "L" => ((Bpre).X.sec 1 rankOne).obj U
local notation "ηsec" => (StableAdams.ArithmeticFractureSquare.RigidReedyU.secNat (Constr.ηR.app Bpre) 1 rankOne).app U
local notation "i" => (rankOneZeroSectionIso p E eP eS eE e₁ e₃).hom

local notation "J" => op ⦋0⦌
local notation "ψ" => Constr.RF.map (psiAFSTop p E eP eS eE e₁ e₃)
local notation "y" x => (ηsec ≫ i).app J x

local notation "Y" X => rankOneFactors X rankOne

local notation "F" X => PE (Y X) D
local notation "b" x => SSet.toTop.map ηsec (vertex x)

local notation "pre" => psiAFSTop p E eP eS eE e₁ e₃
local notation "proj" j => realizedProjection R 1 rankOne (sing j)

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 900000 in
/-- Transfer the degree of the actual specified return to its frame label. -/
theorem rf_principal_frame_label_scalar_of_transport_degree
    (X : SmashPow.PtSSet.{1}) (H : RigidHyp (Y X) D)
    (x : (L).obj J) (f : PFib H (b x)) (j : Fin 1)
    (w : C(Fib D (sing j) (b x), (Y X).Y j))
    (K : ((initialFrameMap (Yf := Y X) (E := D) (ContinuousMap.const I (b x)) f.val
        (show bP (Y X) D f.val = b x from bF_pNat H f) j).comp w).HomotopyRel
          (ContinuousMap.id _) {secF D (sing j) (b x)})
    (β : C(I, Bse D)) (T : C(fiberTop (proj j) (β 0) × I, (D).obj (sing j)))
    (hT : ∀ z, (proj j) (T z) = β z.2)
    (hstart : β 0 = realizedSectionMap ψ 1 rankOne U (b x)) (hreturn : β 1 = b x)
    (g : GK (Y X))
    (hpoint :
      let fwd := initialFrameMap (Yf := Y X) (E := D) (ContinuousMap.const I (b x)) f.val
        (show bP (Y X) D f.val = b x from bF_pNat H f) j
      let a := replacedFibreMapAlongTransport pre 1 rankOne (sing j) (b x) (b x)
        β T hT hstart hreturn
      ∀ z : (Y X).Y j, gt g j z = w (a (fwd z)))
    (hscalar : nH (StableAdams.ArithmeticFractureSquare.SerreLocal.RP.{1} p) 2 (TopCat.toSSet.map
      (replacedFibreMapAlongTransport pre 1 rankOne (sing j) (b x) (b x)
        β T hT hstart hreturn)) = q • 𝟙 _) :
    SSet.homologyMap (TopCat.toSSet.map (TopCat.ofHom (toCM (gt g j)))) (targetCoeff p) 2 =
      (q : ℤ) • 𝟙 _ := by
  let fwd := initialFrameMap (Yf := Y X) (E := D) (ContinuousMap.const I (b x)) f.val
    (show bP (Y X) D f.val = b x from bF_pNat H f) j
  let a := replacedFibreMapAlongTransport pre 1 rankOne (sing j) (b x) (b x)
    β T hT hstart hreturn
  let l := TopCat.ofHom (toCM (gt g j))
  have hlabel : l = TopCat.ofHom fwd ≫ a ≫ TopCat.ofHom w := by
    apply ConcreteCategory.hom_ext
    exact hpoint
  exact frameLabel_liftedPLocal_scalar p 2 q (TopCat.ofHom fwd) (TopCat.ofHom w) a l hlabel
    (rf_principal_frame_inverse_homotopy p E eP eS eE e₁ e₃ X H x f j w K) hscalar

end StableAdams.SectionedFibrationClassification.CBar
