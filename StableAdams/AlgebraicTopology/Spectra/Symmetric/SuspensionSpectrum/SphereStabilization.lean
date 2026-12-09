module

public import StableAdams.AlgebraicTopology.Spectra.Symmetric.SuspensionSpectrum.LocalizationUnit
public import StableAdams.AlgebraicTopology.Spectra.Symmetric.SphereSpectrum.SegalSphere
import StableAdams.AlgebraicTopology.Spectra.Symmetric.SequentialComparison.DerivedUnit.FreeZero
import StableAdams.AlgebraicTopology.Spectra.Sequential.StableRange.LevelToStableBijective
import StableAdams.AlgebraicTopology.Spectra.Sequential.StableRange.ReducedCubeSuspensionChart
import StableAdams.AlgebraicTopology.Spectra.Sequential.StableRange.StructureMapHomeomorph
import StableAdams.AlgebraicTopology.Spectra.Sequential.StableRange.SphereSpectrumCubeChart
import StableAdams.Tactic.Extensions

@[expose] public section
open Simplicial

open CategoryTheory StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.Spectrum StableAdams.SectionedFibrationClassification.SymSp
open StableAdams.ConnectiveComplexKTheory.SymStab StableAdams.SegalSphereSpectrum.SphereCells StableAdams.LevelToStableHomotopyGroup
open StableAdams.AlgebraicPermutativeCategories.SimplicialSymmetricSpectra StableAdams.ArithmeticFractureSquare.Serre StableAdams.ArithmeticFractureSquare.CompactTest
noncomputable section
namespace StableAdams.EvenPicardSpectrum.MayRectification
private abbrev F (d : ℕ) := forgetSeq.obj ((Lfree 0).obj (symSphere.E (d+1)))

private instance (d n : ℕ) : IsIso ((F d).σ n) := forgetσ_freeZero_isIso _ n

private theorem charts (d n : ℕ) : ∃ u : CubeSphere (d+1+n) ≃ₜ |PtSSet.toSSet.obj ((F d).E n)|,
    u (sphereBase _) = (F d).rb n := by
  induction n with
  | zero =>
    let e := @asIso _ _ _ _ ((adjN 0).unit.app (symSphere.E (d+1))) (FreeZeroUnit.adjN_unit_isIso _)
    let v := TopCat.homeoOfIso (SSet.toTop.mapIso (PtSSet.toSSet.mapIso e))
    refine ⟨(sphereCubeHomeomorph d).trans v, ?_⟩
    change v (sphereCubeHomeomorph d _) = _
    rw [sphereCubeHomeomorph_base]
    exact realBase_naturality e.hom
  | succ n ih =>
    obtain ⟨u,hu⟩ := ih
    let _ : NeZero (d+1+n) := ⟨by omega⟩
    let v := (F d).realSigmaHomeomorph n
    refine ⟨nextCubeChartHomeomorph _ (F d) n u hu v, ?_⟩
    refine (nextCubeChartHomeomorph_apply _ (F d) n u hu v ((F d).realSigmaHomeomorph_sm n) (sphereBase _)).trans ?_
    exact ((F d).nextCubeChart n _ ⟨⟨u,u.continuous⟩,hu⟩).property

private theorem sphereSuspRange (d n s : ℕ) (hr : s+2 ≤ 2*(d+1+n)-2) :
    Function.Bijective ((F d).suspHom n s) := by
  obtain ⟨u,hu⟩ := charts d n
  let _ : NeZero (d+1+n) := ⟨by omega⟩
  exact (F d).suspHom_bijective_of_structureIso n _ s u hu hr

theorem positiveFreeZeroSphereStabilize_bijective (d j : ℕ) (hj : 2 ≤ j)
    (hr : j ≤ 2*(d+1)-2) :
    Function.Bijective (positiveFreeZeroStabilize (symSphere.E (d+1)) j) := by
  apply (positiveFreeZeroStabilize_bijective_iff _ j).2
  obtain ⟨s,hs⟩ := Nat.exists_eq_add_of_le hj
  have he : j = s+2 := by omega
  clear hs
  subst j
  apply levelToOrdered_bijective_of_range
  · exact (sphereSuspRange d 1 (s+1) (by omega)).comp (sphereSuspRange d 0 s (by omega))
  · intro k hk
    have hl := tail_level 0 (s+2)
    have hs := tail_offset 0 (s+2)
    apply sphereSuspRange
    omega

end StableAdams.EvenPicardSpectrum.MayRectification
