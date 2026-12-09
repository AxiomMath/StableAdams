module

public import StableAdams.AlgebraicTopology.SphericalFibration.SelfEquivalence.RealizedSmashPower
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory Simplicial Opposite Topology
open StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.PtSSet StableAdams.SectionedFibrationClassification.SmashPow StableAdams.ConnectiveComplexKTheory.ContData

noncomputable section

namespace StableAdams.EvenPicardSpectrum.MayRectification

universe u

private def unarySlot : FinU.{u} 1 := ⟨0⟩

private def unaryEval (Y : StableAdams.GammaSpaceHomotopyTheory.PtSSet.{u}) (U : SimplexCategoryᵒᵖ) :
    Option (Tup Y (FinU.{u} 1) U) ≃ (Y.obj U).X where
  toFun o := o.elim (pt Y U) (fun t ↦ t.1 unarySlot)
  invFun a := quot Y (fun _ : FinU.{u} 1 ↦ a)
  left_inv o := by
    classical
    cases o with
    | none =>
      change quot Y (fun _ : FinU.{u} 1 ↦ pt Y U) = none
      exact dite_eq_right (fun h ↦ h unarySlot rfl)
    | some t =>
      change quot Y (fun _ : FinU.{u} 1 ↦ t.1 unarySlot) = some t
      have h : (fun _ : FinU.{u} 1 ↦ t.1 unarySlot) = t.1 :=
        funext fun i ↦ congrArg t.1 (Subsingleton.elim unarySlot i)
      rw [h]
      exact dite_eq_left t.2
  right_inv a := by
    classical
    change (quot Y (fun _ : FinU.{u} 1 ↦ a)).elim (pt Y U) (fun t ↦ t.1 unarySlot) = a
    by_cases h : a = pt Y U
    · subst a
      unfold quot
      rw [dite_eq_right (fun h ↦ h unarySlot rfl)]
      rfl
    · unfold quot
      rw [dite_eq_left (fun _ ↦ h)]
      rfl

def unaryPowerIso (Y : StableAdams.GammaSpaceHomotopyTheory.PtSSet.{u}) : FX Y 1 ≅ Y :=
  NatIso.ofComponents (fun U ↦ Pointed.Iso.mk (unaryEval Y U) rfl) (fun {U V} θ ↦ by
    apply Pointed.Hom.ext
    funext o
    change unaryEval Y V (tupMap Y (FinU.{u} 1) θ o) = act Y θ (unaryEval Y U o)
    cases o with
    | none => exact (act_pt Y θ).symm
    | some t =>
      classical
      by_cases h : ∀ i, act Y θ (t.1 i) ≠ pt Y V
      · rw [tupMap_some_of Y θ t h]
        rfl
      · rw [tupMap_some_of_not Y θ t h]
        have hz : act Y θ (t.1 unarySlot) = pt Y V := by
          by_contra hn
          apply h
          intro i
          rwa [Subsingleton.elim i unarySlot]
        exact hz.symm)

def unaryRealHomeo (Y : StableAdams.GammaSpaceHomotopyTheory.PtSSet.{u}) :
    RV Y 1 ≃ₜ SSet.toTop.obj (toSSet.obj Y) :=
  TopCat.homeoOfIso (SSet.toTop.mapIso (toSSet.mapIso (unaryPowerIso Y)))

theorem unaryRealHomeo_base (Y : StableAdams.GammaSpaceHomotopyTheory.PtSSet.{u}) :
    unaryRealHomeo Y (rpt Y 1) = realBase Y :=
  realBase_map' (unaryPowerIso Y).hom

end StableAdams.EvenPicardSpectrum.MayRectification
