module

public import StableAdams.AlgebraicTopology.Localization.Sphere.SelfMapDegree.Basic
public import StableAdams.AlgebraicTopology.SphericalFibration.SelfEquivalence.SmashTensor
public import StableAdams.AlgebraicTopology.Localization.Sphere.SmashPower.Basic
public import StableAdams.AlgebraicTopology.SphericalFibration.SelfEquivalence.GradedPermutativeCategory
public import StableAdams.AlgebraicTopology.SphericalFibration.SelfEquivalence.Degree.BasedEndomorphism
public import StableAdams.Tactic.Extensions

@[expose] public section

open StableAdams.ConnectiveComplexKTheory.ContData StableAdams.ArithmeticFractureSquare StableAdams.ArithmeticFractureSquare.CompactTest StableAdams.ArithmeticFractureSquare.LocalizedSphereDegree
open StableAdams.ArithmeticFractureSquare.Telescope StableAdams.GammaSpaceHomotopyTheory.VerticalGridNerveResolution.SmashPower

noncomputable section
namespace StableAdams.SectionedFibrationClassification.CBar

variable (p : ℕ) [Fact p.Prime] (m : ℕ)

private abbrev X := singularLocalTwoSphere p
private abbrev M := SM (X p) (m+1)

/-- The based self-map carried by a literal positive-rank May label. -/
def originalMayPositiveLabelMap (f : M p m) : PtMapSet (rpt (X p) (m+1)) (rpt (X p) (m+1)) :=
  ⟨⟨sv f, continuous_sv f⟩, sv_base f⟩

private abbrev degreeClass := originalMayPositivePtEndDegreeEquiv p m

private def labelScalar : M p m →* PLocal.R p where
  toFun f := degreeClass p m (PtEnd.mk (originalMayPositiveLabelMap p m f))
  map_one' := (degreeClass p m).map_one
  map_mul' f g := by
    change degreeClass p m (PtEnd.mk (originalMayPositiveLabelMap p m g) * PtEnd.mk (originalMayPositiveLabelMap p m f)) = _
    exact ((degreeClass p m).map_mul _ _).trans (mul_comm _ _)

/-- Degree on the literal May label monoid. Composition is reversed in the
right action; multiplication of p-local units is commutative. -/
def originalMayPositiveLabelDegree : M p m →* (PLocal.R p)ˣ :=
  IsUnit.liftRight (labelScalar p m) fun f => by
    obtain ⟨g, hg, h₁, h₂⟩ := sv_heq f
    apply (originalMayPositive_isUnit_degree_iff p m (originalMayPositiveLabelMap p m f)).2
    exact ⟨⟨_, g, sv_base f, hg, h₁.some, h₂.some⟩, rfl⟩

theorem originalMayPositiveLabelDegree_coe (f : M p m) :
    ↑(originalMayPositiveLabelDegree p m f) = degreeClass p m (PtEnd.mk (originalMayPositiveLabelMap p m f)) :=
  IsUnit.unit_spec _

theorem originalMayPositiveLabelDegree_surjective :
    Function.Surjective (originalMayPositiveLabelDegree p m) := by
  intro z
  let c := (degreeClass p m).symm z.val
  obtain ⟨f, hf⟩ := Quotient.exists_rep c
  have ec : degreeClass p m (PtEnd.mk f) = z.val :=
    (congrArg (degreeClass p m) hf).trans ((degreeClass p m).apply_symm_apply _)
  have hu : IsUnit (degreeClass p m (PtEnd.mk f)) := ec ▸ z.isUnit
  obtain ⟨e, he⟩ := (originalMayPositive_isUnit_degree_iff p m f).1 hu
  have hEq : PtTransport.IsBasedHEq (rpt (X p) (m+1)) f.1 := by
    rw [← he]
    exact ⟨e.invFun, e.inv_map_base, ⟨e.left⟩, ⟨e.right⟩⟩
  exact ⟨mkS f.1 f.2 hEq, Units.ext ((originalMayPositiveLabelDegree_coe p m _).trans ec)⟩

theorem originalMayPositiveLabelDegree_eq_iff (f g : M p m) :
    originalMayPositiveLabelDegree p m f = originalMayPositiveLabelDegree p m g ↔
      (originalMayPositiveLabelMap p m f).1.HomotopicRel (originalMayPositiveLabelMap p m g).1
        {rpt (X p) (m+1)} := by
  rw [← Units.val_inj, originalMayPositiveLabelDegree_coe, originalMayPositiveLabelDegree_coe,
    (degreeClass p m).injective.eq_iff, PtEnd.mk_eq_mk_iff]

end StableAdams.SectionedFibrationClassification.CBar
