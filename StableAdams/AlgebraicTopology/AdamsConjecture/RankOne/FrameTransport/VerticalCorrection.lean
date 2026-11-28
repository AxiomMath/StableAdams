module

public import StableAdams.AlgebraicTopology.AdamsConjecture.GeneratorDegree.FiberFraming.VerticalCorrection
public import StableAdams.AlgebraicTopology.AdamsConjecture.GeneratorDegree.MappingTorusComparison.ZeroSectionIso
public import StableAdams.AlgebraicTopology.SphericalFibration.Principalization.EquivalenceSubspace.OrbitMap
import StableAdams.AlgebraicTopology.AdamsConjecture.RankOne.FrameTransport.BasePathEndpoints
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
theorem rf_principal_frame_reversed_correction
    (X : SmashPow.PtSSet.{1}) (H : RigidHyp (Y X) D)
    (x : (L).obj J) (f : PFib H (b x)) (r : F X)
    (hr : bP _ _ r = b x)
    (w : ∀ j : Fin 1, C(Fib D (sing j) (b x), (Y X).Y j))
    (hw : ∀ j, IsPtdHE (w j) (secF D (sing j) (b x)) ((Y X).y₀ j))
    (K : ∀ j, ((initialFrameMap (Yf := Y X) (E := D) (ContinuousMap.const I (b x)) f.val
        (show bP (Y X) D f.val = b x from bF_pNat H f) j).comp (w j)).HomotopyRel
          (ContinuousMap.id _) {secF D (sing j) (b x)}) :
    let g := rankOneF3_vertical_label Bpre X rankOne (b x) r hr w hw
    ∃ v : Path r (actP g f.val),
      ∀ t, SSet.toTop.map i (bP _ _ (v t)) = vertex (y x) := by
  intro g
  have hf : bP _ _ f.val = b x := bF_pNat H f
  have hg := rankOneF3_vertical_label_apply Bpre X rankOne (b x) r hr w hw
  obtain ⟨v, h₀, h₁, hbase, _, _⟩ :=
    rankOneF3_vertical_correction Bpre X rankOne H (b x) f.val r hf hr w K g hg
  obtain ⟨hmark, _⟩ := rf_principal_frame_source_unit_endpoints
    p E eP eS eE e₁ e₃ X H x f
  let vPath : Path (actP g f.val) r := ⟨v, h₀, h₁⟩
  refine ⟨vPath.symm, fun t ↦ ?_⟩
  change SSet.toTop.map i (bP _ _ (v (unitInterval.symm t))) = vertex (y x)
  rw [hbase, ← hf]
  exact hmark

end StableAdams.SectionedFibrationClassification.CBar
