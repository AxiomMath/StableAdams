module

public import StableAdams.Topology.CWComplex.Skeleton.Basic
public import StableAdams.AlgebraicTopology.Localization.SuspensionSpectrum.LocalizationCell.QuotientSmash
public import StableAdams.AlgebraicTopology.Localization.SphereDegreeGenerator.RelativeCW
public import StableAdams.Topology.CWComplex.Skeleton.CellQuotientSphere
import StableAdams.AlgebraicTopology.Localization.SuspensionSpectrum.LocalizationCell.QuotientCWType
import StableAdams.Topology.CWComplex.HomotopyType.SequentialColimit
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory Topology Set Metric
open StableAdams.ArithmeticFractureSquare.NDR StableAdams.ArithmeticFractureSquare.CWHEP StableAdams.ArithmeticFractureSquare.CWCat StableAdams.ArithmeticFractureSquare.Telescope
open StableAdams.ArithmeticFractureSquare.Serre StableAdams.ArithmeticFractureSquare.CompactTest StableAdams.ArithmeticFractureSquare.SphereDegree
open StableAdams.ArithmeticFractureSquare.SphereDegreeGen StableAdams.ConnectiveComplexKTheory.CWTransport

noncomputable section

namespace StableAdams.LocalizedTwoSphere.LocalizationCells

def cubeBallHomeo (k : ℕ) : Cube k ≃ₜ closedBall (0 : Fin k → ℝ) 1 where
  toFun := ballPt k
  invFun b := fun j ↦ ballCoord b j
  left_inv y := by
    funext j
    apply Subtype.ext
    change ((2 * (y j : ℝ) - 1) + 1) / 2 = (y j : ℝ)
    ring
  right_inv b := by
    apply Subtype.ext
    funext j
    change 2 * (((b : Fin k → ℝ) j + 1) / 2) - 1 = (b : Fin k → ℝ) j
    ring
  continuous_toFun := (continuous_toBall k).subtype_mk _
  continuous_invFun := continuous_pi fun j ↦ continuous_ballCoord j

theorem cubeBallHomeo_inv_boundary (k : ℕ) (b : closedBall (0 : Fin k → ℝ) 1)
    (hb : ‖(b : Fin k → ℝ)‖ = 1) :
    (cubeBallHomeo k).symm b ∈ cubeBoundary k := by
  by_contra h
  have hh := norm_toBall_lt_one k h
  change ‖((cubeBallHomeo k ((cubeBallHomeo k).symm b)) : Fin k → ℝ)‖ < 1 at hh
  rw [Homeomorph.apply_symm_apply, hb] at hh
  exact (lt_irrefl _ hh)

def cubeDiskHomeo (k : ℕ) : Cube k ≃ₜ TopCat.disk.{0} k :=
  (cubeBallHomeo k).trans (diskHomeo.{0} k)

theorem cubeDiskHomeo_boundary (k : ℕ) :
    MapsTo (cubeDiskHomeo k) (cubeBoundary k) (Set.range (TopCat.diskBoundaryInclusion.{0} k)) := by
  intro y hy
  let z : sphere (0 : Fin k → ℝ) 1 := ⟨StableAdams.ArithmeticFractureSquare.SphereDegreeGen.toBall k y, mem_sphere_zero_iff_norm.2
    (norm_toBall_eq_one k hy)⟩
  exact ⟨sphereHomeo.{0} k z, (diskHomeo_incl k z).symm⟩

theorem cubeDiskHomeo_inv_boundary (k : ℕ) :
    MapsTo (cubeDiskHomeo k).symm (Set.range (TopCat.diskBoundaryInclusion.{0} k))
      (cubeBoundary k) := by
  rintro _ ⟨z, rfl⟩
  let w := (sphereHomeo.{0} k).symm z
  have he : TopCat.diskBoundaryInclusion.{0} k z =
      diskHomeo.{0} k ⟨w.1, sphere_subset_closedBall w.2⟩ := by
    rw [diskHomeo_incl, Homeomorph.apply_symm_apply]
  rw [he]
  change (cubeBallHomeo k).symm ((diskHomeo.{0} k).symm
    (diskHomeo.{0} k ⟨w.1, sphere_subset_closedBall w.2⟩)) ∈ cubeBoundary k
  rw [Homeomorph.symm_apply_apply]
  exact cubeBallHomeo_inv_boundary k _ (mem_sphere_zero_iff_norm.1 w.2)

def cubeQuotientDiskHomeo (k : ℕ) : cubeQuotient k ≃ₜ diskQ k :=
  quotHomeo (cubeDiskHomeo k) (cubeDiskHomeo_boundary k) (cubeDiskHomeo_inv_boundary k)

theorem cubeQuotientDiskHomeo_point (k : ℕ) :
    cubeQuotientDiskHomeo k (quotPt _ _) = quotPt _ _ := rfl

theorem cubeQuotient_hasPointedCWType (k : ℕ) :
    HasPointedCWType (cubeQuotient k) (quotPt _ _) :=
  hasPointedCWType_of_homeomorph (quotient_hasPointedCWType (diskPairRelCW k))
    (cubeQuotientDiskHomeo k).symm rfl

theorem cubeQuotient_closedHEP (k : ℕ) :
    IsClosedHEP.{0} ({quotPt _ _} : Set (cubeQuotient k)) := by
  have h := (Pushout.pushout_isClosedHEP
    (f := StableAdams.ArithmeticFractureSquare.StrictFibreGluing.collapseAttach (Cube k) (cubeBoundary k))
    (isClosedHEP_cubeBoundary k)).2.2
  rw [range_inX_punit] at h
  exact h

end StableAdams.LocalizedTwoSphere.LocalizationCells
