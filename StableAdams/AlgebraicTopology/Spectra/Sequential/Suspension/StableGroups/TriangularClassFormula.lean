module

public import StableAdams.AlgebraicTopology.Spectra.Sequential.Suspension.StableGroups.ConeClassBoundary
public import StableAdams.AlgebraicTopology.Spectra.Sequential.Suspension.StableGroups.SuspensionIso
public import StableAdams.AlgebraicTopology.Spectra.Sequential.Suspension.StableGroups.TriangularStageClass
import Mathlib.CategoryTheory.Shift.Basic
import StableAdams.AlgebraicTopology.Spectra.Sequential.Suspension.DoubleCone.CubeCollapse
import StableAdams.AlgebraicTopology.Spectra.Sequential.Suspension.StableGroups.ConeClassStableBoundary
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory Limits Set Simplicial Topology StableAdams.GammaSpaceHomotopyTheory
open scoped unitInterval Topology.Homotopy

set_option backward.isDefEq.respectTransparency false

universe u

noncomputable section

namespace StableAdams.SequentialMappingCone.OrderedStableSuspension

open SequentialCone StableAdams.GammaSpaceHomotopyTheory.Whitehead StableAdams.GammaSpaceHomotopyTheory.RelativeHomotopyGroupStructure.RelGroup
  StableAdams.GammaSpaceHomotopyTheory.TriangularSuspensionDiagram StableAdams.GammaSpaceHomotopyTheory.TriangularSuspensionColimit StableAdams.GammaSpaceHomotopyTheory.SuspendedRelativeExcision StableAdams.GammaSpaceHomotopyTheory.StablePushoutMayerVietoris

theorem triMap_cast {E F : Spectrum.{u}} (f : E ⟶ F) (q : ℤ) (n m d k : ℕ)
    (hd : triDeg q m = d) (hk : m - n = k)
    (eE : triObj E n d k = triG E q n m) (eF : triObj F n d k = triG F q n m) :
    eqToHom eE ≫ triMap f q n m = triObjMap f n d k ≫ eqToHom eF := by
  subst d k
  simp only [triG, eqToHom_refl, Category.id_comp, Category.comp_id, triMap_eq]

theorem typedTriClass_natural {E F : Spectrum.{u}} (f : E ⟶ F) (q : ℤ) (n m d k : ℕ)
    (hn : triN q ≤ n) (hm : n ≤ m) (hd : triDeg q m = d) (hk : m - n = k) :
    typedTriClass E q n m d k hn hm hd hk ≫ Spectrum.stableHomotopyGroupMap f q =
      triObjMap f n d k ≫ typedTriClass F q n m d k hn hm hd hk := by
  have eE : triObj E n d k = triG E q n m := by unfold triG; rw [hd, hk]
  have eF : triObj F n d k = triG F q n m := by unfold triG; rw [hd, hk]
  unfold typedTriClass
  simp only [Category.assoc]
  rw [triColimIso_natural, ← Category.assoc (colimit.ι _ _), ι_colimMap]
  change eqToHom eE ≫ triMap f q n m ≫ colimit.ι (triFunctor F q) (triIndex q n m hn hm) ≫
    (triColimIso F q).hom = triObjMap f n d k ≫ eqToHom eF ≫
      colimit.ι (triFunctor F q) (triIndex q n m hn hm) ≫ (triColimIso F q).hom
  rw [← Category.assoc (eqToHom eE), triMap_cast f q n m d k hd hk eE eF]
  simp only [Category.assoc]

theorem collapse_coneAbsoluteClass (E : Spectrum.{u}) (n t : ℕ)
    (a : Ω^ (Fin (t + 2)) (|PtSSet.toSSet.obj (E.E n)|) (E.rb n)) :
    triObjMap (doubleConeCollapse E) n (t + 1) 0 (coneAbsoluteClass E n t a) =
      (Additive.ofMul ⟦positiveSuspension E n a⟧ : triObj (suspension E) n (t + 1) 0) := by
  apply congrArg Additive.ofMul
  exact Quotient.sound (collapseCube_homotopic E n a)

theorem positive_inverse_formula (E : Spectrum.{u}) (q : ℤ) (n t : ℕ)
    (hn : triN (q - 1) ≤ n) (hd : triDeg q n = t + 1) (ha : triDeg (q - 1) n = t)
    (a : Ω^ (Fin (t + 2)) (|PtSSet.toSSet.obj (E.E n)|) (E.rb n)) :
    (Positive.sIso E q).inv (typedTriClass (suspension E) q n n (t + 1) 0
      (by unfold triN at *; omega) le_rfl hd (Nat.sub_self _) (Additive.ofMul ⟦positiveSuspension E n a⟧)) =
      (-1 : ℤ) ^ n • typedTriClass E (q - 1) n n t 0 hn le_rfl ha (Nat.sub_self _)
        (Additive.ofMul ⟦a⟧) := by
  have hnat := ConcreteCategory.congr_hom
    (typedTriClass_natural (doubleConeCollapse E) q n n (t + 1) 0
      (by unfold triN at *; omega) le_rfl hd (Nat.sub_self _)) (coneAbsoluteClass E n t a)
  simp only [ConcreteCategory.comp_apply, collapse_coneAbsoluteClass] at hnat
  rw [← hnat]
  change Positive.delta E q (inv (Spectrum.stableHomotopyGroupMap (doubleConeCollapse E) q)
    (Spectrum.stableHomotopyGroupMap (doubleConeCollapse E) q _)) = _
  have hc (x : (doubleCone E).stableHomotopyGroup q) :
      inv (Spectrum.stableHomotopyGroupMap (doubleConeCollapse E) q)
        (Spectrum.stableHomotopyGroupMap (doubleConeCollapse E) q x) = x :=
    ConcreteCategory.congr_hom (IsIso.hom_inv_id (Spectrum.stableHomotopyGroupMap (doubleConeCollapse E) q)) x
  rw [hc]
  exact cone_stable_boundary E q n t hn hd ha a

theorem positive_forward_formula (E : Spectrum.{u}) (q : ℤ) (n t : ℕ)
    (hn : triN (q - 1) ≤ n) (hd : triDeg q n = t + 1) (ha : triDeg (q - 1) n = t)
    (a : Ω^ (Fin (t + 2)) (|PtSSet.toSSet.obj (E.E n)|) (E.rb n)) :
    (Positive.sIso E q).hom (typedTriClass E (q - 1) n n t 0 hn le_rfl ha
      (Nat.sub_self _) (Additive.ofMul ⟦a⟧)) =
      (-1 : ℤ) ^ n • typedTriClass (suspension E) q n n (t + 1) 0
        (by unfold triN at *; omega) le_rfl hd (Nat.sub_self _)
        (Additive.ofMul ⟦positiveSuspension E n a⟧) := by
  apply (ConcreteCategory.bijective_of_isIso (Positive.sIso E q).inv).1
  rw [← ConcreteCategory.comp_apply, Iso.hom_inv_id, ConcreteCategory.id_apply,
    map_zsmul, positive_inverse_formula E q n t hn hd ha a, smul_smul]
  rw [← pow_two, ← pow_mul, mul_comm n 2, pow_mul]
  norm_num

end StableAdams.SequentialMappingCone.OrderedStableSuspension
