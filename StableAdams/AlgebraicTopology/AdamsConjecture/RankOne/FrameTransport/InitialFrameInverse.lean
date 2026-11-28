module

public import StableAdams.AlgebraicTopology.SphericalFibration.SectionedFibration.Principalization.Pushforward.TargetCompatibility
public import StableAdams.AlgebraicTopology.AdamsConjecture.GeneratorDegree.RankOneTorus.GradingFiber
public import StableAdams.AlgebraicTopology.SphericalFibration.Principalization.EquivalenceSubspace.OrbitMap
public import StableAdams.AlgebraicTopology.AdamsConjecture.RankOne.FrameTransport.FramePathLifting
public import StableAdams.AlgebraicTopology.AdamsConjecture.RankOne.FrameTransport.SectionDiagram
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

open StableAdams.ArithmeticFractureSquare.Serre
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
local notation "y" x => (ηsec ≫ i).app J x

local notation "Y" X => rankOneFactors X rankOne

local notation "F" X => PE (Y X) D
local notation "b" x => SSet.toTop.map ηsec (vertex x)

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 900000 in
def rf_principal_frame_inverse_homotopy
    (X : SmashPow.PtSSet.{1}) (H : RigidHyp (Y X) D)
    (x : (L).obj J) (f : PFib H (b x)) (j : Fin 1)
    (w : C(Fib D (sing j) (b x), (Y X).Y j))
    (K : ((initialFrameMap (Yf := Y X) (E := D) (ContinuousMap.const I (b x)) f.val
        (show bP (Y X) D f.val = b x from bF_pNat H f) j).comp w).HomotopyRel
          (ContinuousMap.id _) {secF D (sing j) (b x)}) :
    let u := initialFrameMap (Yf := Y X) (E := D) (ContinuousMap.const I (b x)) f.val
      (show bP (Y X) D f.val = b x from bF_pNat H f) j
    (w.comp u).Homotopy (ContinuousMap.id _) := by
  intro u
  let e := (initialFrameMap_pointed (Yf := Y X) (E := D) (ContinuousMap.const I (b x))
    f.val (bF_pNat H f) j).homotopyEquiv
  let vi := e.invFun
  let h : (vi.comp u).Homotopy (ContinuousMap.id _) := e.left_inv.some
  have step₁ : (w.comp u).Homotopy ((vi.comp u).comp (w.comp u)) :=
    h.symm.compContinuousMap (w.comp u)
  have step₂ : ((vi.comp u).comp (w.comp u)).Homotopy (vi.comp u) :=
    (ContinuousMap.Homotopy.refl vi).comp (K.toHomotopy.compContinuousMap u)
  exact step₁.trans (step₂.trans h)

end StableAdams.SectionedFibrationClassification.CBar
