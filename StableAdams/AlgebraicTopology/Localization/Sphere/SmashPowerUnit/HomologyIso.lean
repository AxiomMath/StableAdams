module

public import StableAdams.AlgebraicTopology.Localization.Sphere.SmashPowerUnit.FlatPowerMap
import all Mathlib.CategoryTheory.Iso
import all Mathlib.CategoryTheory.Limits.Preserves.Basic
import all TauCeti.AlgebraicTopology.Singular.Homotopy.Invariance
import all TauCeti.AlgebraicTopology.Singular.Relative
import all TauCeti.Topology.CWComplex.Classical.Sphere.Basic
public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Algebra.Category.ModuleCat.Colimits
public import Mathlib.Algebra.Category.ModuleCat.Monoidal.Basic
public import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
public import Mathlib.AlgebraicTopology.SingularHomology.Basic
public import Mathlib.Topology.Category.TopCat.Sphere
public import StableAdams.RingTheory.Localization.Int.LocalAddCommGroup
import Mathlib.Tactic.Linter.HaveILetI
import StableAdams.Topology.CWComplex.HomotopyExtension.Point
import StableAdams.AlgebraicTopology.AdamsConjecture.DiskModel.ArithmeticInputs.SphereSimplyConnected
import StableAdams.AlgebraicTopology.Localization.SimplyConnected.UnitHomology
import StableAdams.AlgebraicTopology.Localization.SimplyConnected.Topology
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory MonoidalCategory Topology AlgebraicTopology
open StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.OperadicCoendMonad.SmashCoh
open TauCeti

noncomputable section

universe u

namespace StableAdams.ArithmeticFractureSquare.TransportedSphereUnitHomology

def pointedSphere (d : ℕ) (a : TopCat.sphere.{u} d) : SphereDegree.PtSp.{u} :=
  ⟨TopCat.sphere.{u} d, a⟩

def modelEquiv (S : Submonoid ℤ) (A : SphereDegree.PtSp.{u}) {B : PSpace.{u}}
    (e : Telescope.BasedHomotopyEquiv B.X (SphereDegree.LS S A) B.pt
      (SphereDegree.lsBase S A)) : ContinuousMap.HomotopyEquiv B.X (SphereDegree.LS S A) where
  toFun := e.toFun
  invFun := e.invFun
  left_inv := ⟨e.left.toHomotopy⟩
  right_inv := ⟨e.right.toHomotopy⟩

theorem transportedUnit_isIso (S : Submonoid ℤ) (A : SphereDegree.PtSp.{u})
    {B : PSpace.{u}} (e : Telescope.BasedHomotopyEquiv B.X (SphereDegree.LS S A) B.pt
      (SphereDegree.lsBase S A)) (n : ℕ) :
    IsIso (((singularHomologyFunctor
      (ModuleCat.{u} (ULift.{u} (LocalizationCalculus.R S))) n).obj
      (𝟙_ (ModuleCat.{u} (ULift.{u} (LocalizationCalculus.R S))))).map
      (TopCat.ofHom (CWFlatSmashMaps.transportedUnit S A e))) := by
  have := StrictLocalization.isIso_homology_eta S A n
  have hi : IsIso (((singularHomologyFunctor
      (ModuleCat.{u} (ULift.{u} (LocalizationCalculus.R S))) n).obj
      (𝟙_ (ModuleCat.{u} (ULift.{u} (LocalizationCalculus.R S))))).map
      (TopCat.ofHom e.invFun)) :=
    inferInstanceAs (IsIso ((modelEquiv S A e).symm.singularHomologyIso
      (𝟙_ (ModuleCat.{u} (ULift.{u} (LocalizationCalculus.R S)))) n).hom)
  change IsIso (((singularHomologyFunctor _ n).obj _).map
    (TopCat.ofHom (SphereDegree.eta S A) ≫ TopCat.ofHom e.invFun))
  rw [Functor.map_comp]
  infer_instance

theorem sphere_simplyConnected (d : ℕ) (hd : 2 ≤ d) :
    SimplyConnectedSpace (TopCat.sphere.{u} d) := by
  have := DiskSphere.sc_sphere d hd
  exact (Homeomorph.ulift.toHomotopyEquiv).simplyConnectedSpace

theorem model_simplyConnected (S : Submonoid ℤ) (A : SphereDegree.PtSp.{u})
    [SimplyConnectedSpace A.carrier] {B : PSpace.{u}}
    (e : Telescope.BasedHomotopyEquiv B.X (SphereDegree.LS S A) B.pt
      (SphereDegree.lsBase S A)) : SimplyConnectedSpace B.X := by
  have := StrictLocalization.simplyConnectedSpace_LS S A
  exact (modelEquiv S A e).simplyConnectedSpace

theorem sphere_pointHEP (d : ℕ) (a : TopCat.sphere.{u} d) :
    NDR.IsClosedHEP.{u} ({a} : Set (TopCat.sphere.{u} d)) := by
  letI := sphereCWComplex (ι := Fin (d + 1)) (n := d) (by simp)
  apply CWHEP.isClosedHEP_of_homeomorph Homeomorph.ulift.symm
    (T := {a.down})
  · ext x
    change ULift.up x = a ↔ x = a.down
    exact ⟨congrArg ULift.down, fun h ↦ ULift.ext h⟩
  · exact CWHEP.isClosedHEP_singleton_cw a.down

end StableAdams.ArithmeticFractureSquare.TransportedSphereUnitHomology
