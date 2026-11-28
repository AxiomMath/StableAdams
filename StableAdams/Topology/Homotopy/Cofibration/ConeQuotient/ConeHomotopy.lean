module


import all TauCeti.Topology.Homotopy.Extension.Basic
public import StableAdams.Topology.Homotopy.Cofibration.ConeQuotient.ConeToQuotient
import Mathlib.Tactic.Measurability.Init
import Mathlib.Tactic.Polynomial.Basic
import Mathlib.Tactic.ReduceModChar
import StableAdams.Tactic.Extensions

@[expose] public section

set_option backward.privateInPublic true

/-!
The inverse composite on the inclusion cone is homotopic to the identity:
use the HEP extension on its base, and slide every attaching cylinder point
toward the apex by the same homotopy time.
-/

noncomputable section
namespace StableAdams.SphereKTheory.ComplexTopologicalKTheory.KTheory.ConeSmashHEP

open StableAdams.SphereKTheory.TopologicalMappingCone

variable {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]

/-- Interpolate each cylinder height toward the cone apex. -/
def pushToApex (s t : unitInterval) : unitInterval := by
  refine ⟨(1 - (s : ℝ)) * (t : ℝ) + (s : ℝ), ?_⟩
  constructor
  · exact add_nonneg
      (mul_nonneg (sub_nonneg.mpr s.property.2) t.property.1)
      s.property.1
  · have h : 0 ≤ (1 - (s : ℝ)) * (1 - (t : ℝ)) :=
      mul_nonneg (sub_nonneg.mpr s.property.2)
        (sub_nonneg.mpr t.property.2)
    nlinarith

theorem continuous_pushToApex :
    Continuous (fun p : unitInterval × unitInterval => pushToApex p.1 p.2) := by
  apply Continuous.subtype_mk
  change Continuous (fun p : unitInterval × unitInterval =>
    (1 - (p.1 : ℝ)) * (p.2 : ℝ) + (p.1 : ℝ))
  fun_prop

@[simp] theorem pushToApex_zero_time (t : unitInterval) :
    pushToApex 0 t = t := by
  apply Subtype.ext
  simp [pushToApex]

@[simp] theorem pushToApex_one_time (t : unitInterval) :
    pushToApex 1 t = 1 := by
  apply Subtype.ext
  simp [pushToApex]

@[simp] theorem pushToApex_zero_height (s : unitInterval) :
    pushToApex s 0 = s := by
  apply Subtype.ext
  simp [pushToApex]

@[simp] theorem pushToApex_one_height (s : unitInterval) :
    pushToApex s 1 = 1 := by
  apply Subtype.ext
  simp [pushToApex]

private def coneDeformRaw (A : Set X) (hA : IsClosed A)
    (hHEP : TauCeti.HasHomotopyExtensionProperty A)
    (p : Carrier A X × unitInterval) : Space (inclusion A) :=
  match p.1 with
  | Sum.inl x => extendedAttaching A hA hHEP (p.2, x)
  | Sum.inr (Sum.inl (a, t)) => cylinder (inclusion A) (a, pushToApex p.2 t)
  | Sum.inr (Sum.inr _) => apex (inclusion A)

private theorem continuous_coneDeformRaw (A : Set X) (hA : IsClosed A)
    (hHEP : TauCeti.HasHomotopyExtensionProperty A) :
    Continuous (coneDeformRaw A hA hHEP) := by
  have hb : Continuous (fun p : X × unitInterval =>
      extendedAttaching A hA hHEP (p.2, p.1)) :=
    (extendedAttaching A hA hHEP).continuous.comp
      (continuous_snd.prodMk continuous_fst)
  have hc : Continuous (fun p : (A × unitInterval) × unitInterval =>
      cylinder (inclusion A) (p.1.1, pushToApex p.2 p.1.2)) := by
    apply (cylinder (inclusion A)).continuous.comp
    apply Continuous.prodMk continuous_fst.fst
    exact continuous_pushToApex.comp
      (continuous_snd.prodMk continuous_fst.snd)
  have ha : Continuous (fun _ : PUnit.{1} × unitInterval =>
      apex (inclusion A)) := continuous_const
  have hi : Continuous (fun p : ((A × unitInterval) ⊕ PUnit.{1}) × unitInterval =>
      match p.1 with
      | Sum.inl (a, t) => cylinder (inclusion A) (a, pushToApex p.2 t)
      | Sum.inr _ => apex (inclusion A)) := by
    have hh := (hc.sumElim ha).comp
      (Homeomorph.sumProdDistrib (X := A × unitInterval) (Y := PUnit.{1})
        (Z := unitInterval)).continuous
    convert hh using 1
    funext p
    rcases p with ⟨a, s⟩
    rcases a with q | u <;> rfl
  have hh := (hb.sumElim hi).comp
    (Homeomorph.sumProdDistrib (X := X) (Y := (A × unitInterval) ⊕ PUnit.{1})
      (Z := unitInterval)).continuous
  have heq : coneDeformRaw A hA hHEP =
      (Sum.elim (fun p : X × unitInterval =>
          extendedAttaching A hA hHEP (p.2, p.1))
        (fun p : ((A × unitInterval) ⊕ PUnit.{1}) × unitInterval =>
          match p.1 with
          | Sum.inl (a, t) => cylinder (inclusion A) (a, pushToApex p.2 t)
          | Sum.inr _ => apex (inclusion A))) ∘
      (Homeomorph.sumProdDistrib :
        (Carrier A X) × unitInterval ≃ₜ
          (X × unitInterval) ⊕
            (((A × unitInterval) ⊕ PUnit.{1}) × unitInterval)) := by
    funext p
    rcases p with ⟨a, s⟩
    rcases a with x | q
    · rfl
    · rcases q with z | u <;> rfl
  rw [heq]
  exact hh

private theorem coneDeformRaw_respects (A : Set X) (hA : IsClosed A)
    (hHEP : TauCeti.HasHomotopyExtensionProperty A)
    (s : unitInterval) (a b : Carrier A X) (hab : Rel (inclusion A) a b) :
    coneDeformRaw A hA hHEP (a, s) = coneDeformRaw A hA hHEP (b, s) := by
  rcases hab with ⟨w, ha, hb⟩ | ⟨w, ha, hb⟩
  · rw [ha, hb]
    change extendedAttaching A hA hHEP (s, (inclusion A) w) =
      cylinder (inclusion A) (w, pushToApex s 0)
    change extendedAttaching A hA hHEP (s, (w : X)) =
      cylinder (inclusion A) (w, pushToApex s 0)
    simpa only [pushToApex_zero_height] using
      (extendedAttaching_mem A hA hHEP s w)
  · rw [ha, hb]
    change cylinder (inclusion A) (w, pushToApex s 1) = apex (inclusion A)
    rw [pushToApex_one_height, cylinder_one_eq_apex]

/-- The HEP extension and cylinder slide form a continuous homotopy on the
whole inclusion cone. -/
def coneDeform (A : Set X) (hA : IsClosed A)
    (hHEP : TauCeti.HasHomotopyExtensionProperty A) :
    C(unitInterval × Space (inclusion A), Space (inclusion A)) := by
  let q : Space (inclusion A) × unitInterval → Space (inclusion A) :=
    fun p => Quot.lift
      (fun a => coneDeformRaw A hA hHEP (a, p.2))
      (coneDeformRaw_respects A hA hHEP p.2) p.1
  have hq : Continuous q :=
    isQuotientMap_quot_mk.continuous_lift_prod_left
      (continuous_coneDeformRaw A hA hHEP)
  exact ⟨fun p => q (p.2, p.1),
    hq.comp (continuous_snd.prodMk continuous_fst)⟩

@[simp] theorem coneDeform_base (A : Set X) (hA : IsClosed A)
    (hHEP : TauCeti.HasHomotopyExtensionProperty A)
    (s : unitInterval) (x : X) :
    coneDeform A hA hHEP (s, base (inclusion A) x) =
      extendedAttaching A hA hHEP (s, x) := rfl

@[simp] theorem coneDeform_cylinder (A : Set X) (hA : IsClosed A)
    (hHEP : TauCeti.HasHomotopyExtensionProperty A)
    (s : unitInterval) (a : A) (t : unitInterval) :
    coneDeform A hA hHEP (s, cylinder (inclusion A) (a, t)) =
      cylinder (inclusion A) (a, pushToApex s t) := rfl

@[simp] theorem coneDeform_apex (A : Set X) (hA : IsClosed A)
    (hHEP : TauCeti.HasHomotopyExtensionProperty A)
    (s : unitInterval) :
    coneDeform A hA hHEP (s, apex (inclusion A)) = apex (inclusion A) := rfl

/-- The whole-cone deformation begins at the identity. -/
theorem coneDeform_zero (A : Set X) (hA : IsClosed A)
    (hHEP : TauCeti.HasHomotopyExtensionProperty A)
    (z : Space (inclusion A)) : coneDeform A hA hHEP (0, z) = z := by
  induction z using Quot.inductionOn with
  | _ q =>
    rcases q with x | q
    · exact extendedAttaching_zero A hA hHEP x
    · rcases q with p | u
      · rcases p with ⟨a, t⟩
        change cylinder (inclusion A) (a, pushToApex 0 t) =
          cylinder (inclusion A) (a, t)
        rw [pushToApex_zero_time]
      · cases u
        rfl

/-- The whole-cone deformation ends at the composite through the quotient. -/
theorem coneDeform_one (A : Set X) (hA : IsClosed A)
    (hne : A.Nonempty) (hHEP : TauCeti.HasHomotopyExtensionProperty A)
    (z : Space (inclusion A)) :
    coneDeform A hA hHEP (1, z) =
      quotientToCone A hA hne hHEP (coneToQuotient A hA z) := by
  induction z using Quot.inductionOn with
  | _ q =>
    rcases q with x | q
    · change extendedAttaching A hA hHEP (1, x) =
        quotientToCone A hA hne hHEP (quotientCollapse A hA x)
      exact (quotientToCone_collapse A hA hne hHEP x).symm
    · rcases q with p | u
      · rcases p with ⟨a, t⟩
        change cylinder (inclusion A) (a, pushToApex 1 t) =
          quotientToCone A hA hne hHEP OnePoint.infty
        erw [pushToApex_one_time, cylinder_one_eq_apex,
          quotientToCone_infty]
      · cases u
        change apex (inclusion A) = quotientToCone A hA hne hHEP OnePoint.infty
        erw [quotientToCone_infty]

/-- The canonical quotient-to-cone and cone-to-quotient maps compose to the
identity on the inclusion cone up to a genuine continuous homotopy. -/
def coneHomotopy (A : Set X) (hA : IsClosed A)
    (hne : A.Nonempty) (hHEP : TauCeti.HasHomotopyExtensionProperty A) :
    ContinuousMap.Homotopy (ContinuousMap.id (Space (inclusion A)))
      ((quotientToCone A hA hne hHEP).comp (coneToQuotient A hA)) where
  toContinuousMap := coneDeform A hA hHEP
  map_zero_left := coneDeform_zero A hA hHEP
  map_one_left := coneDeform_one A hA hne hHEP

end StableAdams.SphereKTheory.ComplexTopologicalKTheory.KTheory.ConeSmashHEP
