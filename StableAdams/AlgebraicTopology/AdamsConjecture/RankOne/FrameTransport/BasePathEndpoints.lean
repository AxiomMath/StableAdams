module

public import StableAdams.AlgebraicTopology.AdamsConjecture.GeneratorDegree.MappingTorusComparison.ZeroSectionIso
public import StableAdams.AlgebraicTopology.SphericalFibration.Principalization.EquivalenceSubspace.OrbitMap
public import StableAdams.AlgebraicTopology.SphericalFibration.SectionedFibration.Principalization.Pushforward.TargetCompatibility
import StableAdams.AlgebraicTopology.AdamsConjecture.RankOne.FrameTransport.FrameBasePoint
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

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 900000 in
theorem rf_principal_frame_source_unit_endpoints
    (X : SmashPow.PtSSet.{1}) (H : RigidHyp (StableAdams.BlockQuotientDescent.factors X rankOne) D)
    (x : (L).obj J) (f : PFib H (SSet.toTop.map ηsec (vertex x))) :
    SSet.toTop.map i (bP _ _ f.val) = vertex (y x) ∧
      SSet.toTop.map i (SSet.toTop.map φ (bP _ _ f.val)) =
        vertex ((α).app J (y x)) := by
  obtain ⟨_, hm⟩ := rf_principal_frame_source_unit p E eP eS eE e₁ e₃ X H x f
  have hs := congrArg SSet.toTop.map (rankOneZeroSectionIso_adams p E eP eS eE e₁ e₃)
  rw [Functor.map_comp, Functor.map_comp] at hs
  refine ⟨hm, ?_⟩
  have h := ConcreteCategory.congr_hom hs (bP _ _ f.val)
  change SSet.toTop.map i (SSet.toTop.map φ (bP _ _ f.val)) =
    SSet.toTop.map α (SSet.toTop.map i (bP _ _ f.val)) at h
  exact h.trans ((congrArg (SSet.toTop.map α) hm).trans (vertex_naturality α _).symm)

end StableAdams.SectionedFibrationClassification.CBar
