module

public import StableAdams.AlgebraicTopology.SphericalFibration.SelfEquivalence.SmashStabilization.DegreeScalar
public import StableAdams.AlgebraicTopology.Localization.Sphere.Spectrum.RepresentabilityAdditive
import StableAdams.AlgebraicTopology.Localization.Sphere.SmashPower.BottomClassCoordinate
import StableAdams.Tactic.Extensions

@[expose] public section

open StableAdams.ConnectiveComplexKTheory.ContData StableAdams.GammaSpaceHomotopyTheory.VerticalGridNerveResolution.SmashPower StableAdams.ArithmeticFractureSquare
open StableAdams.ArithmeticFractureSquare.LocalizedSphereDegree StableAdams.ArithmeticFractureSquare.CompactTest StableAdams.ArithmeticFractureSquare.Telescope

noncomputable section
namespace StableAdams.SectionedFibrationClassification.CBar
variable (p : ℕ) [Fact p.Prime] (m : ℕ)
private abbrev a := rpt (singularLocalTwoSphere p) (m+1)
private abbrev G := Additive (HomotopyGroup (Fin (2*m+2)) _ (a p m))
private abbrev c := originalMayPositivePiCoord p m
private abbrev d := originalMayPositivePtEndDegreeEquiv p m

/-- A nonzero additive operation on bottom homotopy commuting with right smash
detects the stabilized degree, independently of the orientation of the operation. -/
theorem originalMayPositiveSmashScalar_eq_self_of_natural (S : G p m →+ G p (m+1))
    (hne : S ≠ 0)
    (hnat : ∀ (f : PtMapSet (a p m) (a p m)) x,
      S (piEnd f x) = piEnd (originalMayPositiveSmashEndMap p m f) (S x))
    (r : PLocal.R p) : originalMayPositiveSmashScalar p m r = r := by
  let F := ((c p (m+1)).toAddMonoidHom.comp S).comp (c p m).symm.toAddMonoidHom
  have hF (x : PLocal.R p) := addMonoidHom_apply_eq_mul (ringEquiv p) F x
  have h0 : F 1 ≠ 0 := by
    intro h
    apply hne
    apply AddMonoidHom.ext
    intro x
    apply (c p (m+1)).injective
    have hx := hF (c p m x)
    rw [h, mul_zero] at hx
    change c p (m+1) (S x) = c p (m+1) 0
    rw [map_zero]
    change c p (m+1) (S ((c p m).symm (c p m x))) = 0 at hx
    simpa only [AddEquiv.symm_apply_apply] using hx
  obtain ⟨f, hf⟩ := Quotient.exists_rep ((d p m).symm r)
  have hd : d p m (PtEnd.mk f) = r :=
    (congrArg (d p m) hf).trans ((d p m).apply_symm_apply _)
  have hs : originalMayPositiveSmashScalar p m r =
      d p (m+1) (PtEnd.mk (originalMayPositiveSmashEndMap p m f)) := by
    unfold originalMayPositiveSmashScalar
    rw [← hf]
    rfl
  let x := (c p m).symm 1
  have hfx : c p m (piEnd f x) = r := by
    rw [originalMayPositivePiCoord_map, hd]
    simp [x, c]
  have h := congrArg (c p (m+1)) (hnat f x)
  rw [originalMayPositivePiCoord_map, ← hs] at h
  have hl : c p (m+1) (S (piEnd f x)) = F r := by
    rw [← hfx]
    simp [F]
  rw [hl, hF] at h
  change r * F 1 = F 1 * originalMayPositiveSmashScalar p m r at h
  exact mul_right_cancel₀ h0 ((mul_comm _ _).trans h.symm)

end StableAdams.SectionedFibrationClassification.CBar
