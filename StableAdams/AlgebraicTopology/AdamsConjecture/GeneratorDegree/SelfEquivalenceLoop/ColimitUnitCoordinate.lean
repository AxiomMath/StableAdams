module

public import StableAdams.AlgebraicTopology.AdamsConjecture.GeneratorDegree.SelfEquivalenceLoop.StabilizedLabelDegree
public import StableAdams.AlgebraicTopology.AdamsConjecture.GeneratorDegree.SelfEquivalenceLoop.ColimitBasepoint
import StableAdams.AlgebraicTopology.AdamsConjecture.GeneratorDegree.SelfEquivalenceLoop.StabilizationFundamentalGroup
import StableAdams.AlgebraicTopology.AdamsConjecture.GeneratorDegree.SelfEquivalenceLoop.RankUnitCoordinate
import StableAdams.AlgebraicTopology.AdamsConjecture.GeneratorDegree.SelfEquivalenceLoop.StabilizedLoopCoordinate
import StableAdams.Tactic.Extensions

@[expose] public section

/-! The actual stabilized May Adams loop has fundamental-group coordinate (q). -/

open CategoryTheory Limits Simplicial Opposite Topology StableAdams.GammaSpaceHomotopyTheory
open StableAdams.GammaSpaceHomotopyTheory.RealizationPiZero StableAdams.GammaSpaceHomotopyTheory.RestrictedEndRoofComparison StableAdams.GammaSpaceHomotopyTheory.RelativeCategoryHammocks.LoopWeak StableAdams.GammaSpaceHomotopyTheory.PuncturedCellRetraction.LoopSpaceHomotopyGroupShift
open StableAdams.ConnectiveComplexKTheory.ContData StableAdams.ConnectiveComplexKTheory.Principalization
open StableAdams.ArithmeticFractureSquare.ClassicalAdams.RankOneFractureZero
open StableAdams.SectionedFibrationClassification.CBar StableAdams.EvenPicardSpectrum StableAdams.EvenPicardSpectrum.MayRectification
open StableAdams.LocalizedTwoSphere.TwoSphereAdamsDegree StableAdams.RankOneFiberDegree

noncomputable section
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false

namespace StableAdams.EvenPicardSpectrum.MayRectification

variable (p : ℕ) [Fact p.Prime]

local notation "X" => singularLocalTwoSphere p
local notation "D" => mayZeroSectionGammaGradeSeq X
local notation "mark(" m ")" => originalMayLiteralPositiveGradeMark p m
local notation "step(" m ")" => rz (mayZeroSectionGammaGradeTensorMap X (m+1))
local notation "iota(" m ")" => rz (colimit.ι D (m+1))
local notation "atColimit(" m ")" => psiFrameLabel_literalGradeColimit_mark p m

private def iotaPiOne (m : ℕ) :=
  MulEquiv.ofBijective (basedHomotopyGroupHom (N := Fin 1) (iota(m)) (atColimit(m)))
    (originalMayLiteralGradeColimitPiOneInclusion_bijective p m)

private def colimitUnitsFrom (m : ℕ) :=
  (iotaPiOne p m).symm.trans (originalMayLiteralPositiveGradePiOneUnitsMulEquiv p m)

/-- The marked fundamental group of the realized literal May grade colimit
has the unit coordinate induced by its unary grade. -/
def originalMayLiteralGradeColimitPiOneUnits :
    HomotopyGroup (Fin 1) (SSet.toTop.obj (colimit D)) (iota(0) (mark(0))) ≃*
      (StableAdams.ArithmeticFractureSquare.PLocal.R p)ˣ :=
  colimitUnitsFrom p 0

private theorem colimitUnitsFrom_iota (m : ℕ)
    (a : HomotopyGroup (Fin 1) (SSet.toTop.obj ((D).obj (m+1))) (mark(m))) :
    colimitUnitsFrom p m (basedHomotopyGroupMap (iota(m)) (atColimit(m)) a) =
      originalMayLiteralPositiveGradePiOneUnits p m a := by
  change originalMayLiteralPositiveGradePiOneUnitsMulEquiv p m
    ((iotaPiOne p m).symm (iotaPiOne p m a)) = _
  rw [MulEquiv.symm_apply_apply, originalMayLiteralPositiveGradePiOneUnitsMulEquiv_apply]

private theorem iota_step (m : ℕ) (z : |(D).obj (m+1)|) :
    iota(m) z = iota(m+1) (step(m) z) := by
  have h : mayZeroSectionGammaGradeTensorMap X (m+1) ≫ colimit.ι D (m+2) = colimit.ι D (m+1) := by
    simpa only [mayZeroSectionGammaGradeSeq, Functor.ofSequence_map_homOfLE_succ] using
      colimit.w D (homOfLE (Nat.le_succ (m+1)))
  exact (congrArg (fun f => rz f z) h).symm.trans (rz_comp_apply _ _ z).symm

private theorem colimitUnitsFrom_eq (m : ℕ) :
    colimitUnitsFrom p m = originalMayLiteralGradeColimitPiOneUnits p := by
  induction m with
  | zero => rfl
  | succ m ih =>
    refine Eq.trans ?_ ih
    apply MulEquiv.ext
    intro z
    obtain ⟨a, rfl⟩ := (iotaPiOne p m).surjective z
    have h := basedHomotopyGroupMap_eq_comp (N := Fin 1) (iota(m)) (iota(m+1)) (step(m))
      (iota_step p m) (atColimit(m)) (originalMayLiteralPositiveGradeMark_stabilize p m)
      (atColimit(m+1)) a
    change colimitUnitsFrom p (m+1) (basedHomotopyGroupMap (iota(m)) (atColimit(m)) a) =
      colimitUnitsFrom p m (basedHomotopyGroupMap (iota(m)) (atColimit(m)) a)
    exact (congrArg (colimitUnitsFrom p (m+1)) h).trans
      ((colimitUnitsFrom_iota p (m+1) _).trans
        ((originalMayLiteralPositiveGradePiOneUnits_stabilize p m a).trans
          (colimitUnitsFrom_iota p m a).symm))

/-- The single colimit coordinate restricts to the original marked unit
coordinate through every literal positive-grade inclusion. -/
theorem originalMayLiteralGradeColimitPiOneUnits_iota (m : ℕ)
    (a : HomotopyGroup (Fin 1) (SSet.toTop.obj ((D).obj (m+1))) (mark(m))) :
    originalMayLiteralGradeColimitPiOneUnits p (basedHomotopyGroupMap (iota(m)) (atColimit(m)) a) =
      originalMayLiteralPositiveGradePiOneUnits p m a :=
  (congrFun (congrArg DFunLike.coe (colimitUnitsFrom_eq p m)).symm _).trans
    (colimitUnitsFrom_iota p m a)

end StableAdams.EvenPicardSpectrum.MayRectification

namespace StableAdams.LocalizedTwoSphere.TwoSphereAdamsDegree

variable (p q : ℕ) [Fact p.Prime] [Fact q.Prime]

local notation "X" => singularLocalTwoSphere p
local notation "D" => mayZeroSectionGammaGradeSeq X
local notation "Y" => rankOneFactors X rankOne
local notation "mark(" m ")" => originalMayLiteralPositiveGradeMark p m
local notation "iota(" m ")" => rz (colimit.ι D (m+1))
local notation "labelVertex(" m "," a ")" =>
  vertex ((TopCat.toSSetObjEquiv (TopCat.of (SM X (m+1))) (op ⦋0⦌)).symm
    (ContinuousMap.const _ a))

private abbrev loopClass {Z : Type 1} [TopologicalSpace Z] {z : Z} (u : Path z z) :
    HomotopyGroup (Fin 1) Z z := unitFinEquiv z (pathComponentsEquiv z (ZerothHomotopy.mk u))

/-- In the actual stabilized May space, the forward Adams path from
every positive rank has marked fundamental-group coordinate (q). -/
theorem psiFrameLabel_literalGradeColimitPiOne_units (hpq : p ≠ q) {g : GK Y}
    (hg : IsPsiFrameLabel p q hpq g) (m : ℕ) :
    let a := psiFrameLabel_stabilizedMayLabel p g m
    let u := pathPost (rz (mayZeroSectionGammaRankMonoidBarIso X (m+1)).hom) (y := mark(m)) rfl
      (selfEqRankMonoidRealLoop X (m+1) (labelVertex(m, a)))
    originalMayLiteralGradeColimitPiOneUnits p
      (loopClass (pathPost (iota(m)) (psiFrameLabel_literalGradeColimit_mark p m) u)) =
      StableAdams.PLocalStableAdamsConjecture.primeLocalUnit p q hpq := by
  dsimp only
  let a := psiFrameLabel_stabilizedMayLabel p g m
  let u := pathPost (rz (mayZeroSectionGammaRankMonoidBarIso X (m+1)).hom) (y := mark(m)) rfl
    (selfEqRankMonoidRealLoop X (m+1) (labelVertex(m, a)))
  let h := psiFrameLabel_literalGradeColimit_mark p m
  have hu : loopClass (pathPost (iota(m)) h u) =
      basedHomotopyGroupMap (iota(m)) h (loopClass u) :=
    (congrArg (unitFinEquiv _) (pathComponentsEquiv_natural (iota(m)) h (ZerothHomotopy.mk u))).trans
      (unitFinEquiv_natural (iota(m)) h _)
  exact (congrArg (originalMayLiteralGradeColimitPiOneUnits p) hu).trans
    ((originalMayLiteralGradeColimitPiOneUnits_iota p m (loopClass u)).trans
      (psiFrameLabel_stabilizedLiteralGradeLoop_units p q hpq hg m))

end StableAdams.LocalizedTwoSphere.TwoSphereAdamsDegree
