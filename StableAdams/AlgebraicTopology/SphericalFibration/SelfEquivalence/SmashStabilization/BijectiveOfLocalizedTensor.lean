module

public import StableAdams.AlgebraicTopology.SphericalFibration.SelfEquivalence.SmashStabilization.CubeSphereUnitMap
import Mathlib.Tactic.TypeStar
import StableAdams.Topology.Homotopy.Freudenthal.LocalizedSuspension
import StableAdams.Tactic.Extensions

@[expose] public section

open Topology StableAdams.PLocalPicardGroup.HomotopyExcision StableAdams.ArithmeticFractureSquare StableAdams.ArithmeticFractureSquare.Serre
open StableAdams.ArithmeticFractureSquare.CompactTest StableAdams.ConnectiveComplexKTheory.ContData
open scoped TensorProduct

noncomputable section
namespace StableAdams.SectionedFibrationClassification.CBar
variable (p : ℕ) [Fact p.Prime]
local notation "X" => singularLocalTwoSphere p
local notation "R" => LocalizationCalculus.R (LocalizationCalculus.Spos p)

theorem localizedTensor_addHom_ext_unit {A B : Type*} [AddCommGroup A] [AddCommGroup B]
    (f g : (R ⊗[ℤ] A) →+ (R ⊗[ℤ] B)) (h : ∀ a : A, f (1 ⊗ₜ[ℤ] a) = g (1 ⊗ₜ[ℤ] a)) : f = g := by
  ext x
  induction x using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add,hx,hy]
  | tmul r a =>
    have hr : r ⊗ₜ[ℤ] a = r • ((1:R) ⊗ₜ[ℤ] a) := by rw [TensorProduct.smul_tmul',smul_eq_mul,mul_one]
    rw [hr,LocalizationCalculus.map_smul_of_addMonoidHom _ f,
      LocalizationCalculus.map_smul_of_addMonoidHom _ g,h]

private abbrev cubePi (m d : ℕ) := Additive (HomotopyGroup (Fin (d+2)) (CubeSphere (2*m+2)) (sphereBase _))
private abbrev stagePi (m d : ℕ) := Additive (HomotopyGroup (Fin (d+2)) (RV X (m+1)) (rpt X (m+1)))

theorem originalMayPositiveSmashPi_bijective_of_cubeUnitEquiv
    (m d : ℕ) (hr : d+2 ≤ 2*(2*m+2)-2)
    (e : R ⊗[ℤ] cubePi m d ≃+ stagePi p m d)
    (e' : R ⊗[ℤ] cubePi (m+1) (d+2) ≃+ stagePi p (m+1) (d+2))
    (he : ∀ a, e (1 ⊗ₜ[ℤ] a) = Additive.ofMul (StableAdams.CubicalRelativeHomotopy.HomotopyGroup.map
      (originalMayPositiveCubeUnitMap p m).val (originalMayPositiveCubeUnitMap p m).property a.toMul))
    (he' : ∀ a, e' (1 ⊗ₜ[ℤ] a) = Additive.ofMul (StableAdams.CubicalRelativeHomotopy.HomotopyGroup.map
      (originalMayPositiveCubeUnitMap p (m+1)).val (originalMayPositiveCubeUnitMap p (m+1)).property a.toMul)) :
    Function.Bijective (originalMayPositiveSmashPi p m (d := d+2) (originalMayPositiveSphereUnitLoop p 0)) := by
  let f := (originalMayPositiveSmashPi p m (d := d+2) (originalMayPositiveSphereUnitLoop p 0)).toAdditive
  let g := localizedDoubleCubeSuspend R d (2*m)
  have H : e'.symm.toAddMonoidHom.comp (f.comp e.toAddMonoidHom) = g.toAddMonoidHom := by
    apply localizedTensor_addHom_ext_unit
    intro a
    apply e'.injective
    change e' (e'.symm (f (e (1 ⊗ₜ[ℤ] a)))) = e' (g (1 ⊗ₜ[ℤ] a))
    rw [e'.apply_symm_apply,he]
    change _ = e' (1 ⊗ₜ[ℤ] Additive.ofMul
      (cubeSuspendOnClasses (d+3) (2*m+3) (cubeSuspendOnClasses (d+2) (2*m+2) a.toMul)))
    rw [he']
    exact congrArg Additive.ofMul (originalMayPositiveSmashPi_cubeUnit_natural p m a.toMul)
  have h := localizedDoubleCubeSuspend_bijective R d (2*m) hr
  change Function.Bijective g.toAddMonoidHom at h
  rw [← H] at h
  exact (Function.Bijective.of_comp_iff _ e.bijective).mp
    ((Function.Bijective.of_comp_iff' e'.symm.bijective _).mp h)

end StableAdams.SectionedFibrationClassification.CBar
