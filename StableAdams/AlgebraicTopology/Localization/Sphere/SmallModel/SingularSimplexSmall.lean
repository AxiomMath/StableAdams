module

public import StableAdams.AlgebraicTopology.Spectra.Sequential.OmegaSpectrum.Replacement.Diagram
public import StableAdams.AlgebraicTopology.Localization.SphereDegreeGenerator.Basic
import StableAdams.AlgebraicTopology.Localization.Sphere.SmallModel.Smallness
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory Opposite Simplicial Topology
open StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.PtSSet
open StableAdams.ArithmeticFractureSquare.SphereDegree

noncomputable section

namespace StableAdams.EvenPicardSpectrum.MayRectification

universe u v

abbrev strictSphereSing (S : Submonoid ℤ) (A : PtSp.{u}) : PtSSet.{u} :=
  PtTop.sing ⟨TopCat.of (LS S A), lsBase S A⟩

theorem strictSphereSing_small (S : Submonoid ℤ) (A : PtSp.{u}) [Small.{0} A.carrier]
    (U : SimplexCategoryᵒᵖ) : Small.{0} ((toSSet.obj (strictSphereSing S A)).obj U) := by
  let : Small.{0} (TopCat.of (LS S A)) := small_localization S A
  exact small_singularSimplex (TopCat.of (LS S A)) U

variable (X : PtSSet.{u}) [∀ U : SimplexCategoryᵒᵖ, Small.{0} ((toSSet.obj X).obj U)]

end StableAdams.EvenPicardSpectrum.MayRectification
