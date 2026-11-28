module

public import StableAdams.AlgebraicTopology.SingularHomology.Smash.Product
public import StableAdams.Topology.Category.CGWH.Smash.Sphere
public import Mathlib.Analysis.Complex.Circle
public import StableAdams.AlgebraicTopology.AdamsConjecture.SuspensionSmash.Basic
import Mathlib.RingTheory.TotallySplit
import StableAdams.AlgebraicTopology.AdamsConjecture.SuspensionSmash.CircleSuspension
import TauCeti.AlgebraicTopology.Singular.Sphere
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Dimension and integral homology of the compact analytic smash model

The compactly generated product of circle suspensions is the ordinary
product. Carry its actual fat wedge to the fat wedge of the round spheres,
then use the pointed homeomorphism for the finite smash of 2-spheres.
-/

open CategoryTheory Limits AlgebraicTopology
open TauCeti StableAdams.ArithmeticFractureSquare.SmashHomologyInputs
open Topology

noncomputable section

namespace StableAdams.ArithmeticFractureSquare.SuspensionSmash

private def circleToSphere : Susp Circle ≃ₜ StableAdams.AlgebraicPermutativeCategories.Sph 2 :=
  circleSuspensionSphereHomeomorph.trans Homeomorph.ulift

private theorem circleToSphere_base : circleToSphere (vMinus Circle) = StableAdams.AlgebraicPermutativeCategories.spherePole 2 :=
  Subtype.ext circleSuspensionSphereHomeomorph_vMinus

private theorem circleToSphere_inv_base :
    circleToSphere.symm (StableAdams.AlgebraicPermutativeCategories.spherePole 2) = vMinus Circle :=
  (circleToSphere.symm_apply_eq).2 circleToSphere_base.symm

private abbrev roundSmash (n : ℕ) :=
  StableAdams.AlgebraicPermutativeCategories.FinSmash (fun _ : Fin n => StableAdams.AlgebraicPermutativeCategories.Sph 2)
    (fun _ => StableAdams.AlgebraicPermutativeCategories.spherePole 2)

private def circleSmashRound (n : ℕ) :
    Smash (Susp Circle) (vMinus Circle) n ≃ₜ roundSmash n where
  toFun := Quotient.map (fun x : KPi (Susp Circle) n => fun i => circleToSphere (x i)) (by
    rintro x y (rfl | ⟨⟨i, hi⟩, ⟨j, hj⟩⟩)
    · exact Or.inl rfl
    · exact Or.inr ⟨⟨i, (congrArg circleToSphere hi).trans circleToSphere_base⟩,
        ⟨j, (congrArg circleToSphere hj).trans circleToSphere_base⟩⟩)
  invFun := Quotient.map (fun x : Fin n → StableAdams.AlgebraicPermutativeCategories.Sph 2 =>
    KPi.ofPi _ n (fun i => circleToSphere.symm (x i))) (by
    rintro x y (rfl | ⟨⟨i, hi⟩, ⟨j, hj⟩⟩)
    · exact Or.inl rfl
    · exact Or.inr ⟨⟨i, (congrArg circleToSphere.symm hi).trans circleToSphere_inv_base⟩,
        ⟨j, (congrArg circleToSphere.symm hj).trans circleToSphere_inv_base⟩⟩)
  left_inv x := by
    refine Quotient.inductionOn x fun x => ?_
    exact congrArg (Smash.mk _ _ n) (funext fun i => circleToSphere.symm_apply_apply (x i))
  right_inv x := by
    refine Quotient.inductionOn x fun x => ?_
    exact congrArg (Quotient.mk _) (funext fun i => circleToSphere.apply_symm_apply (x i))
  continuous_toFun := (Smash.isQuotientMap_mk _ _ n).continuous_iff.2
    (continuous_quotient_mk'.comp (continuous_pi fun i => circleToSphere.continuous.comp
      ((continuous_apply i).comp (KPi.continuous_toPi _ n))))
  continuous_invFun := isQuotientMap_quotient_mk'.continuous_iff.2
    ((Smash.continuous_mk _ _ n).comp ((KPi.homeomorphPi _ n).symm.continuous.comp
      (continuous_pi fun i => circleToSphere.symm.continuous.comp (continuous_apply i))))

/-- At every positive rank `n`, the literal circle-label smash is the standard
sphere of dimension `2 * n`. -/
def circleSuspensionSmashSphereHomeomorph {n : ℕ} (hn : 0 < n) :
    Smash (Susp Circle) (vMinus Circle) n ≃ₜ TopCat.sphere.{0} (2 * n) :=
  (circleSmashRound n).trans
    ((StableAdams.AlgebraicPermutativeCategories.sphere_two_smash_pow hn).choose.trans Homeomorph.ulift.symm)

/-- No integral homology lies above the sphere dimension. -/
theorem circleSuspensionSmash_homology_above {n j : ℕ} (hn : 0 < n) (hj : 2 * n < j) :
    IsZero (H (ModuleCat.of ℤ ℤ) (TopCat.of (Smash (Susp Circle) (vMinus Circle) n)) j) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
  let R := ModuleCat.of ℤ ℤ
  let e := ((singularHomologyFunctor.{0} (ModuleCat.{0} ℤ) (k + 1)).obj R).mapIso
    (TopCat.isoOfHomeo (X := TopCat.of (Smash (Susp Circle) (vMinus Circle) n))
      (Y := TopCat.sphere.{0} (2 * n)) (circleSuspensionSmashSphereHomeomorph hn))
  refine (isZero_reducedSingularHomologyFunctor_topCatSphere_of_ne R
    (n := 2 * n) (by omega : k + 1 ≠ 2 * n)).of_iso ?_
  exact e ≪≫ ((reducedSingularHomologySuccIso R k).app _).symm

/-- Integral homology of each positive compact smash is free in every degree. -/
theorem circleSuspensionSmash_homology_free {n : ℕ} (hn : 0 < n) (j : ℕ) :
    Module.Free ℤ (H (ModuleCat.of ℤ ℤ)
      (TopCat.of (Smash (Susp Circle) (vMinus Circle) n)) j) := by
  let e := ((singularHomologyFunctor.{0} (ModuleCat.{0} ℤ) j).obj (ModuleCat.of ℤ ℤ)).mapIso
    (TopCat.isoOfHomeo (X := TopCat.of (Smash (Susp Circle) (vMinus Circle) n))
      (Y := TopCat.sphere.{0} (2 * n)) (circleSuspensionSmashSphereHomeomorph hn))
  exact Module.Free.of_equiv e.toLinearEquiv.symm

end StableAdams.ArithmeticFractureSquare.SuspensionSmash
