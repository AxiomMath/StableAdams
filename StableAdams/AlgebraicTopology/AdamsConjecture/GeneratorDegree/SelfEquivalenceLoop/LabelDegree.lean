module

public import StableAdams.AlgebraicTopology.AdamsConjecture.GeneratorDegree.FiberFraming.AdamsSelfEquivalence
public import StableAdams.AlgebraicTopology.AdamsConjecture.StableJHomomorphism.PrimeUnit
public import StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.FundamentalGroup.RankOneEdge.RankOneFiberArrows
public import StableAdams.AlgebraicTopology.SphericalFibration.SelfEquivalence.Degree.UnitDegree
import StableAdams.AlgebraicTopology.AdamsConjecture.GeneratorDegree.UnitLoopTransport.RankOneSpectrumObject
import StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.PicardMap.SlotInvertible
import StableAdams.AlgebraicTopology.SphericalFibration.SelfEquivalence.StableDegree.RankOneUnitScalar
import StableAdams.AlgebraicTopology.SingularHomology.SelfMapDegree.ULift
import StableAdams.AlgebraicTopology.AdamsConjecture.GeneratorDegree.UnitCoordinate.UnitLoopCoordinate
import StableAdams.AlgebraicTopology.AdamsConjecture.GeneratorDegree.UnitCoordinate.UnitAction
import StableAdams.Tactic.Extensions

@[expose] public section

/-! The value (q) on the literal unary label and its realized bar loop. -/

open CategoryTheory MonoidalCategory Simplicial Opposite Topology
open StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.RealizationPiZero StableAdams.GammaSpaceHomotopyTheory.RelativeCategoryHammocks.LoopWeak StableAdams.GammaSpaceHomotopyTheory.PuncturedCellRetraction.LoopSpaceHomotopyGroupShift
open StableAdams.ConnectiveComplexKTheory.ContData StableAdams.ConnectiveComplexKTheory.Principalization
open StableAdams.ArithmeticFractureSquare StableAdams.ArithmeticFractureSquare.ClassicalAdams.RankOneFractureZero
open StableAdams.PLocalPicardGroup.InvertibleSpectra StableAdams.LocalSphereUnitEndomorphism
open StableAdams.AlgebraicPermutativeCategories.CoefProduct.CofBdry StableAdams.ConnectiveComplexKTheory.CWTransport
open StableAdams.SectionedFibrationClassification.CBar StableAdams.EvenPicardSpectrum StableAdams.EvenPicardSpectrum.MayRectification StableAdams.RankOneFiberDegree
open StableAdams.PLocalStableAdamsConjecture
open StableAdams.SymmetricMonoidalLocalization.DerivedSymmetric
open StableAdams.AlgebraicPermutativeCategories.KuSpectrumComparison

noncomputable section
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 8192

namespace StableAdams.LocalizedTwoSphere.TwoSphereAdamsDegree

variable (p q : ℕ) [Fact p.Prime] [Fact q.Prime]

local notation "X" => singularLocalTwoSphere p
local notation "Y" => rankOneFactors X rankOne
local notation "M" => SM X 1
local notation "label" g => mayF4RankOneLabel X rankOne g
  (show rankOne.val (Fin.succ (0 : Fin 1)) = 1 from rfl)
local notation "Qunit" h => primeLocalUnit p q h

/-- The actual unary May label has unit degree (q) before passage through
the comparison with the Picard orbit. -/
theorem psiFrameLabel_mayRankOne_degree (hpq : p ≠ q) {g : GK Y}
    (hg : IsPsiFrameLabel p q hpq g) :
    originalMayPositiveLabelDegree p 0 (label g) = Qunit hpq := by
  obtain ⟨-, -, -, -, -, -, -, -, h₂, -, -⟩ := hg
  let f : localizedSphere p ⟶ localizedSphere p :=
    nativeUnaryFrameDescent p 0 (toCM (gt g 0)) (gt_y₀ g 0)
  have hf : rankOneH2Map (PLocal.R p) f = (q : ℤ) • 𝟙 _ :=
    StableAdams.PLocalStableAdamsConjecture.homology_scalar_of_ulift (TopCat.ofHom f.toFun) 2 (q : ℤ)
      (selectedFrame_descended_H2 p g q (h₂ 0))
  let V := asCofSpectrum (nativeRankOneSingular X)
  let comparison : obP p V ≅ obP p (SA (SA (𝟙_ CofSp))) :=
    eqToIso (nativeUnary_obj_bridge p) ≪≫ specifiedComparison p (nativeUnarySpecifiedModel p 0)
  let loc := specifiedComparison p (localizedIdentityModel p)
  let a := (localizedUnitScalar p q).asHom
  let A : obP p V ⟶ obP p V := (obPF p).map (nativeRankOneSuspendedLabel X (label g))
  have hs : (sigmaP p).map f ≫ loc.hom = loc.hom ≫
      (theta2 p).inv ≫ (sigmaP p).map (nativeDegreeMap (q : ℤ)) ≫ (theta2 p).hom :=
    specifiedComparison_degree_square_of_pLocalH2 p (localizedIdentityModel p) f (q : ℤ) hf
  have hs' : loc.inv ≫ (sigmaP p).map f ≫ loc.hom = unitAction a _ := by
    rw [hs, Iso.inv_hom_id_assoc]
    exact shiftedDegreeMap_eq_unitAction p q
  have hconj : A ≫ comparison.hom =
      comparison.hom ≫ loc.inv ≫ (sigmaP p).map f ≫ loc.hom :=
    selectedFrame_suspension_conjugate_bridged p g rfl
  have hA : A = unitAction a (obP p V) := by
    apply (cancel_mono comparison.hom).1
    rw [hconj, hs', unitAction_natural]
  obtain ⟨Z, ⟨evaluation⟩⟩ := isInv_of_isPic p _
    (nativePositivePower_isPic p (smallPointed X) (originalJ_nativeUnary_isPic p) 0)
  let eval : obP p V ⊗ Z ≅ 𝟙_ (HP p) := evaluation
  have hdeg := nativeRankOneLabel_unitCoordinate p (label g) eval
  apply Units.ext
  calc
    _ = unitEndEquiv p (.of (eval.inv ≫ A ▷ Z ≫ eval.hom)) := hdeg.symm
    _ = unitEndEquiv p (.of (eval.inv ≫ unitAction a (obP p V) ▷ Z ≫ eval.hom)) :=
      congrArg (fun m : obP p V ⟶ obP p V => unitEndEquiv p (.of (eval.inv ≫ m ▷ Z ≫ eval.hom))) hA
    _ = unitEndEquiv p (localizedUnitScalar p q) :=
      congrArg (fun m => unitEndEquiv p (.of m)) (unitAction_eval a eval)
    _ = _ := (localizedUnitScalar_coordinate p q).trans (primeLocalUnit_coe q hpq).symm

end StableAdams.LocalizedTwoSphere.TwoSphereAdamsDegree
