module

public import StableAdams.AlgebraicTopology.SphericalFibration.SelfEquivalence.Degree.UnitDegree
import StableAdams.AlgebraicTopology.SphericalFibration.SelfEquivalence.CompactOpenComparison
import StableAdams.AlgebraicTopology.SphericalFibration.SelfEquivalence.GradedPermutativeCategory
import StableAdams.Tactic.Extensions

@[expose] public section

open Topology StableAdams.ArithmeticFractureSquare.CompactTest StableAdams.ConnectiveComplexKTheory.ContData
open StableAdams.ArithmeticFractureSquare.Telescope StableAdams.GammaSpaceHomotopyTheory.VerticalGridNerveResolution.SmashPower

noncomputable section
namespace StableAdams.SectionedFibrationClassification.CBar
variable (p : ℕ) [Fact p.Prime] (m : ℕ)
private abbrev X := singularLocalTwoSphere p
private abbrev M := SM (X p) (m+1)

theorem originalMayPositiveLabelDegree_joined_iff (f g : M p m) :
    Joined f g ↔ originalMayPositiveLabelDegree p m f = originalMayPositiveLabelDegree p m g := by
  rw [originalMayPositiveLabelDegree_eq_iff]
  let a := rpt (X p) (m+1)
  constructor
  · intro h
    let e := mapStarHomeomorph a a
    let forget (b : CompCat.SelfEq.HAut a) : MapStar.{1} a a := (WithGeneratedByTopology.equiv b).1
    let s (b : M p m) := e (forget b)
    have hs : Continuous s := e.continuous.comp
      (continuous_subtype_val.comp WithGeneratedByTopology.continuous_equiv)
    exact (joined_iff_homotopicRel.{1} (WithGeneratedByTopology.equiv (s f))
      (WithGeneratedByTopology.equiv (s g))).mp (h.map hs)
  · rintro ⟨F⟩
    obtain ⟨γ, _, hγ⟩ := CompCat.SelfEq.hAut_path F (sv_base f) (sv_heq g)
    exact ⟨RigidMap.pathOf γ (fun y => (hγ 0 y).trans (F.apply_zero y))
      (fun y => (hγ 1 y).trans (F.apply_one y))⟩

def originalMayPositiveLabelComponentsEquiv :
    ZerothHomotopy (M p m) ≃ (StableAdams.ArithmeticFractureSquare.PLocal.R p)ˣ :=
  Equiv.ofBijective (Quotient.lift (originalMayPositiveLabelDegree p m)
    (fun f g h => (originalMayPositiveLabelDegree_joined_iff p m f g).mp h)) (by
      constructor
      · rintro ⟨f⟩ ⟨g⟩ h
        exact Quotient.sound ((originalMayPositiveLabelDegree_joined_iff p m f g).mpr h)
      · intro u
        obtain ⟨f, hf⟩ := originalMayPositiveLabelDegree_surjective p m u
        exact ⟨ZerothHomotopy.mk f, hf⟩)

theorem originalMayPositiveLabelComponentsEquiv_mk (f : M p m) :
    originalMayPositiveLabelComponentsEquiv p m (ZerothHomotopy.mk f) =
      originalMayPositiveLabelDegree p m f := rfl

end StableAdams.SectionedFibrationClassification.CBar
