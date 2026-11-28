module

public import StableAdams.AlgebraicTopology.AdamsConjecture.GeneratorDegree.MappingTorusComparison.ZeroSectionIso
public import StableAdams.AlgebraicTopology.SphericalFibration.Principalization.EquivalenceSubspace.OrbitMap
public import StableAdams.AlgebraicTopology.SphericalFibration.SectionedFibration.Principalization.Pushforward.TargetCompatibility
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
open StableAdams.GammaSpaceHomotopyTheory.RealizationPiZero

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
local notation "α" => f₁ p E eP eS eE e₁ e₃
local notation "ψ" => Constr.RF.map (psiAFSTop p E eP eS eE e₁ e₃)
local notation "φ" => (ψ).φ 1 rankOne U
local notation "y" x => (ηsec ≫ i).app J x

local notation "iso" => rankOneZeroSectionIso p E eP eS eE e₁ e₃

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 900000 in
theorem rf_principal_frame_source_unit_clock
    (X : SmashPow.PtSSet.{1}) (H : RigidHyp (StableAdams.BlockQuotientDescent.factors X rankOne) D)
    (x : (L).obj J) (f : PFib H (SSet.toTop.map ηsec (vertex x)))
    (c : Path (vertex ((α).app J (y x))) (vertex (y x))) :
    let β : C(I, Bse D) := (SSet.toTop.map (iso).inv).hom.comp c.toContinuousMap
    β 0 = SSet.toTop.map φ (bP _ _ f.val) ∧
      β 1 = bP _ _ f.val ∧ ∀ t, SSet.toTop.map i (β t) = c t := by
  intro β
  let k := SSet.toTop.map (iso).inv
  obtain ⟨hm, ha⟩ := rf_principal_frame_source_unit_endpoints p E eP eS eE e₁ e₃ X H x f
  have hki (v : SSet.toTop.obj (((R).X.sec 1 rankOne).obj U)) :
      k (SSet.toTop.map i v) = v := by
    have h := congrArg SSet.toTop.map (iso).hom_inv_id
    rw [Functor.map_comp, SSet.toTop.map_id _] at h
    exact ConcreteCategory.congr_hom h v
  have hik (v : SSet.toTop.obj (X₁ p E eP eS eE e₁ e₃)) :
      SSet.toTop.map i (k v) = v := by
    have h := congrArg SSet.toTop.map (iso).inv_hom_id
    rw [Functor.map_comp, SSet.toTop.map_id _] at h
    exact ConcreteCategory.congr_hom h v
  refine ⟨?_, ?_, fun t ↦ hik (c t)⟩
  · change k (c 0) = _
    rw [c.source, ← ha, hki]
  · change k (c 1) = _
    rw [c.target, ← hm, hki]

end StableAdams.SectionedFibrationClassification.CBar
