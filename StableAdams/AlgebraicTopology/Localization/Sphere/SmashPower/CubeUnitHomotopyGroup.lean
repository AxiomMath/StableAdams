module

public import StableAdams.AlgebraicTopology.SphericalFibration.SelfEquivalence.SmashStabilization.CubeSphereUnitMap
public import StableAdams.AlgebraicTopology.Localization.Sphere.SmashPower.HomotopyGroup
import all Mathlib.Algebra.RingQuot
import all Mathlib.AlgebraicTopology.SingularSet
import all Mathlib.RingTheory.OreLocalization.Basic
import all TauCeti.Topology.CWComplex.Classical.Sphere.Basic
import all TauCeti.Topology.Homotopy.GenLoop.Map
public import StableAdams.Topology.Sphere.CubeQuotient.TopCatSphere
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The positive cube unit induces the `p`-localization on homotopy groups

Kitchloo, proof of Theorem 5.12 (stabilization of
`∐ BG(|𝕊_(p)^{∧k}|)`).

`originalMayPositiveCubeUnitMap p m : CubeSphere (2m+2) → RV X (m+1)` is the actual sphere unit of
the rank-`m+1` May smash power of the strict `p`-local sphere `X`.  For every `d`,

* `originalMayPositiveCubeUnitTensorPi p m d` is an additive equivalence
  `Z_(p) ⊗ π_{d+2}(CubeSphere (2m+2)) ≃+ π_{d+2}(RV X (m+1))`;
* `originalMayPositiveCubeUnitTensorPi_one_tmul`: it sends `1 ⊗ a` to the postcomposition of `a`
  with the cube unit.

The proof composes `originalMayPositiveLocalizedPiEquiv` with the pole-preserving
homeomorphism from the cube sphere to the unit sphere, using naturality of the localization unit.
-/

open Topology TensorProduct
open StableAdams.ArithmeticFractureSquare StableAdams.ArithmeticFractureSquare.LocalizedSphereDegree StableAdams.ArithmeticFractureSquare.StrictLocalizationHomotopy
open StableAdams.ArithmeticFractureSquare.Serre StableAdams.ArithmeticFractureSquare.CompactTest StableAdams.ArithmeticFractureSquare.SphereDegree
open StableAdams.ArithmeticFractureSquare.ReducedLocalization StableAdams.ArithmeticFractureSquare.Telescope StableAdams.ArithmeticFractureSquare.ArithmeticFracture
open StableAdams.ArithmeticFractureSquare.TransportedSphereUnitHomology
open StableAdams.ConnectiveComplexKTheory.ContData StableAdams.GammaSpaceHomotopyTheory StableAdams.EvenPicardSpectrum.MayRectification
open scoped TensorProduct unitInterval Topology.Homotopy

noncomputable section
namespace StableAdams.SectionedFibrationClassification.CBar
variable (p : ℕ) [Fact p.Prime] (m : ℕ)
local notation "X" => singularLocalTwoSphere p
local notation "R" => LocalizationCalculus.R (LocalizationCalculus.Spos p)
local notation "D" => 2*m+2

/-- The unit sphere chart used by `originalMayPositiveDegreeSphereEquiv`. -/
def positiveUnitSphereChart : USphere.{1} (2*(m+1)) ≃ₜ TopCat.sphere.{1} (2*(m+1)) :=
  (uHomeo.{1} (2*(m+1))).symm.trans Homeomorph.ulift.symm

theorem positiveUnitSphereChart_base :
    positiveUnitSphereChart m (uBase (2*(m+1))) = ULift.up (StableAdams.AlgebraicPermutativeCategories.spherePole (2*(m+1))) := by
  change ULift.up ((uHomeo.{1} (2*(m+1))).symm ((uHomeo.{1} (2*(m+1))) _)) = _
  rw [Homeomorph.symm_apply_apply]
  apply congrArg ULift.up
  apply Subtype.ext
  exact (StableAdams.AlgebraicPermutativeCategories.northPole_eq_sphereNorthPole (2*(m+1))).symm

/-- The pole-preserving homeomorphism from the cube sphere to the unit sphere. -/
def positiveCubeToUnitSphere : CubeSphere D ≃ₜ USphere.{1} (2*m+2) :=
  (cubeSphereEuclidean (2*m+1)).trans (positiveUnitSphereChart m).symm

theorem positiveCubeToUnitSphere_base :
    positiveCubeToUnitSphere m (sphereBase D) = uBase (2*m+2) := by
  change (positiveUnitSphereChart m).symm (cubeSphereEuclidean (2*m+1) (sphereBase (2*m+1+1))) = _
  rw [cubeSphereEuclidean_base]
  exact (positiveUnitSphereChart m).symm_apply_eq.mpr (positiveUnitSphereChart_base m).symm

theorem originalMayPositiveCubeUnitMap_apply (z : CubeSphere D) :
    (originalMayPositiveCubeUnitMap p m).val z =
      originalMayPositiveSphereUnit p m (cubeSphereEuclidean (2*m+1) z) :=
  congrArg (fun f : PtMapSet (sphereBase D) (rpt X (m+1)) => f.val z)
    ((sphereLoopEquiv D (rpt X (m+1))).symm_apply_apply _)

/-- The cube unit is the localization unit of the unit sphere followed by the degree-sphere
equivalence, read through the pole-preserving chart. -/
theorem originalMayPositiveCubeUnitMap_eq_eta (z : CubeSphere D) :
    (originalMayPositiveCubeUnitMap p m).val z =
      (originalMayPositiveDegreeSphereEquiv p m).toFun
        (eta (LocalizationCalculus.Spos p) (spherePt.{1} (2*m+2)) (positiveCubeToUnitSphere m z)) := by
  rw [originalMayPositiveCubeUnitMap_apply]
  change originalJStrictSpherePositiveMap p m (eta (SP p) _ (cubeSphereEuclidean (2*m+1) z)) =
    originalJStrictSpherePositiveMap p m (eta (SP p) _
      (positiveUnitSphereChart m ((positiveUnitSphereChart m).symm (cubeSphereEuclidean (2*m+1) z))))
  rw [Homeomorph.apply_symm_apply]

/-- The pole-preserving chart induces an isomorphism on homotopy groups. -/
@[no_expose] def positiveCubeToUnitSpherePiEquiv (d : ℕ) :
    HomotopyGroup (Fin (d+2)) (CubeSphere D) (sphereBase D) ≃*
      HomotopyGroup (Fin (d+2)) (USphere.{1} (2*m+2)) (uBase (2*m+2)) := by
  let k := positiveCubeToUnitSphere m
  have hk : k (sphereBase D) = uBase (2*m+2) := positiveCubeToUnitSphere_base m
  have hk' : k.symm (uBase (2*m+2)) = sphereBase D := k.symm_apply_eq.mpr hk.symm
  refine MulEquiv.ofBijective
    (HomotopyGroup.mapHom (N := Fin (d+2)) (⟨k, k.continuous⟩ : C(_, _)) hk)
    (Function.bijective_iff_has_inverse.mpr
      ⟨HomotopyGroup.map (N := Fin (d+2)) (⟨k.symm, k.symm.continuous⟩ : C(_, _)) hk', ?_, ?_⟩)
  · intro x
    obtain ⟨γ, rfl⟩ := Quotient.exists_rep x
    change hcls _ = hcls _
    apply congrArg hcls
    apply GenLoop.ext
    intro z
    exact k.symm_apply_apply _
  · intro x
    obtain ⟨γ, rfl⟩ := Quotient.exists_rep x
    change hcls _ = hcls _
    apply congrArg hcls
    apply GenLoop.ext
    intro z
    exact k.apply_symm_apply _

/-- **`Z_(p) ⊗ π_{d+2}(S^{2m+2}) ≃ π_{d+2}(RV X (m+1))` through the cube unit.** -/
def originalMayPositiveCubeUnitTensorPi (d : ℕ) :
    R ⊗[ℤ] Additive (HomotopyGroup (Fin (d+2)) (CubeSphere D) (sphereBase D)) ≃+
      Additive (HomotopyGroup (Fin (d+2)) (RV X (m+1)) (rpt X (m+1))) :=
  (TensorProduct.congr (LinearEquiv.refl ℤ R)
    (positiveCubeToUnitSpherePiEquiv m d).toAdditive.toIntLinearEquiv).toAddEquiv.trans
    (originalMayPositiveLocalizedPiEquiv p m d).symm

theorem originalMayPositiveCubeUnitTensorPi_one_tmul (d : ℕ)
    (a : Additive (HomotopyGroup (Fin (d+2)) (CubeSphere D) (sphereBase D))) :
    originalMayPositiveCubeUnitTensorPi p m d (1 ⊗ₜ[ℤ] a) =
      Additive.ofMul (StableAdams.CubicalRelativeHomotopy.HomotopyGroup.map (originalMayPositiveCubeUnitMap p m).val
        (originalMayPositiveCubeUnitMap p m).property a.toMul) := by
  change (originalMayPositiveLocalizedPiEquiv p m d).symm
    (1 ⊗ₜ[ℤ] Additive.ofMul (positiveCubeToUnitSpherePiEquiv m d a.toMul)) = _
  rw [AddEquiv.symm_apply_eq]
  refine (originalMayPositiveLocalizedPiEquiv_unit p m d
    (Additive.ofMul (positiveCubeToUnitSpherePiEquiv m d a.toMul))).symm.trans
    (congrArg (originalMayPositiveLocalizedPiEquiv p m d) ?_)
  obtain ⟨γ, hγ⟩ := Quotient.exists_rep a.toMul
  have ha : a = Additive.ofMul (Quotient.mk _ γ) := hγ.symm
  subst ha
  apply congrArg Additive.ofMul
  change hcls _ = hcls _
  apply congrArg hcls
  apply GenLoop.ext
  intro z
  exact (originalMayPositiveCubeUnitMap_eq_eta p m _).symm

end StableAdams.SectionedFibrationClassification.CBar
