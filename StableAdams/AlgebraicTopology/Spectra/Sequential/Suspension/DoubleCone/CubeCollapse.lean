module

public import StableAdams.AlgebraicTopology.Spectra.Sequential.Suspension.DoubleCone.Cube
public import StableAdams.AlgebraicTopology.Spectra.Sequential.Suspension.DoubleCone.Chart
import StableAdams.AlgebraicTopology.Spectra.Sequential.OmegaSpectrum.Replacement.PreservesFiniteLimits
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory Limits Simplicial Topology StableAdams.GammaSpaceHomotopyTheory
open scoped unitInterval Topology.Homotopy

set_option backward.isDefEq.respectTransparency false

universe u

noncomputable section

namespace StableAdams.SequentialMappingCone.OrderedStableSuspension

open SequentialCone PtSSet StableAdams.GammaSpaceHomotopyTheory.Whitehead StableAdams.GammaSpaceHomotopyTheory.RelativeHomotopyGroupStructure.RelGroup

theorem realized_zero_map {E F : Spectrum.{u}} (n : ℕ) (a : |toSSet.obj (E.E n)|) :
    (Spectrum.realMap (Spectrum.toZero E ≫ Spectrum.fromZero F) n).f a = F.rb n := by
  let : Subsingleton (Spectrum.zero.{u}.realPt n).X :=
    subsingleton_real _ fun k ↦ inferInstanceAs (Subsingleton (pt.{u}.obj k))
  rw [Spectrum.realMap_comp, PtTop.comp_f, ContinuousMap.comp_apply,
    Subsingleton.elim ((Spectrum.realMap (Spectrum.toZero E) n).f a) (Spectrum.zero.rb n)]
  exact (Spectrum.realMap (Spectrum.fromZero F) n).map_pt

variable (E : Spectrum.{u}) (n : ℕ)

theorem collapse_left (a : |toSSet.obj ((cone E).E n)|) :
    (Spectrum.realMap (doubleConeCollapse E) n).f ((Spectrum.realMap (left E) n).f a) =
      (suspension E).rb n := by
  have h := congrArg (fun f ↦ (Spectrum.realMap f n).f a) (left_collapse E)
  simpa only [Spectrum.realMap_comp, PtTop.comp_f, ContinuousMap.comp_apply] using
    h.trans (realized_zero_map n a)

theorem collapse_right (a : |toSSet.obj (E.E n)|) (t : I) :
    (Spectrum.realMap (doubleConeCollapse E) n).f
      ((Spectrum.realMap (right E) n).f (coneChart E n a t)) = suspensionChart E n a t := by
  have h := congrArg (fun f ↦ (Spectrum.realMap f n).f (coneChart E n a t)) (right_collapse E)
  simpa only [Spectrum.realMap_comp, PtTop.comp_f, ContinuousMap.comp_apply] using
    h.trans (realized_quotient_chart E n a t)

theorem collapse_doubleConeCoordinate (a : |toSSet.obj (E.E n)|) (t : I) :
    (Spectrum.realMap (doubleConeCollapse E) n).f (doubleConeCoordinate E n a t) =
      suspensionChart E n a (rightClock t) := by
  unfold doubleConeCoordinate
  split_ifs with ht
  · rw [collapse_left]
    have hc : rightClock t = 0 := by
      apply Subtype.ext
      rw [rightClock_coe, max_eq_left (by linarith)]
      rfl
    rw [hc]
    exact (suspensionChart_endpoint E n a (Or.inl rfl)).symm
  · exact collapse_right E n a (rightClock t)

def positiveClockHomotopy (v t : I) : I := Set.Icc.convexComb (rightClock t) t v

theorem continuous_positiveClockHomotopy :
    Continuous fun vt : I × I ↦ positiveClockHomotopy vt.1 vt.2 :=
  Set.Icc.continuous_convexComb_prod.comp
    ((continuous_rightClock.comp continuous_snd).prodMk (continuous_snd.prodMk continuous_fst))

@[simp] theorem positiveClockHomotopy_zero (t : I) :
    positiveClockHomotopy 0 t = rightClock t := Set.Icc.convexComb_zero _ _

@[simp] theorem positiveClockHomotopy_one (t : I) :
    positiveClockHomotopy 1 t = t := Set.Icc.convexComb_one _ _

@[simp] theorem positiveClockHomotopy_start (v : I) : positiveClockHomotopy v 0 = 0 := by
  simp [positiveClockHomotopy]

@[simp] theorem positiveClockHomotopy_finish (v : I) : positiveClockHomotopy v 1 = 1 := by
  simp [positiveClockHomotopy]

def collapseCubeHomotopy {d : ℕ} (a : Ω^ (Fin d) (|toSSet.obj (E.E n)|) (E.rb n)) :
    ContinuousMap.HomotopyRel
      (GenLoop.map (Spectrum.realMap (doubleConeCollapse E) n).f
        (Spectrum.realMap (doubleConeCollapse E) n).map_pt (doubleConeCube E n a)).1
      (positiveSuspension E n a).1 (∂I^(d + 1)) where
  toFun vy := suspensionChart E n (a (Fin.init vy.2))
    (positiveClockHomotopy vy.1 (vy.2 (Fin.last d)))
  continuous_toFun := continuous_suspensionChart_comp E n
    (a.1.continuous.comp ((continuous_pi fun i : Fin d ↦ continuous_apply i.castSucc).comp continuous_snd))
    (continuous_positiveClockHomotopy.comp
      (continuous_fst.prodMk
        ((continuous_apply (A := fun _ : Fin (d + 1) ↦ I) (Fin.last d)).comp continuous_snd)) :)
  map_zero_left y := by
    change suspensionChart E n (a (Fin.init y)) (positiveClockHomotopy 0 (y (Fin.last d))) = _
    rw [positiveClockHomotopy_zero]
    exact (collapse_doubleConeCoordinate E n _ _).symm
  map_one_left y := by
    change suspensionChart E n (a (Fin.init y)) (positiveClockHomotopy 1 (y (Fin.last d))) = _
    rw [positiveClockHomotopy_one]
    rfl
  prop' v y hy := by
    change suspensionChart E n (a (Fin.init y)) (positiveClockHomotopy v (y (Fin.last d))) = _
    rw [(GenLoop.map (Spectrum.realMap (doubleConeCollapse E) n).f
      (Spectrum.realMap (doubleConeCollapse E) n).map_pt (doubleConeCube E n a)).2 y hy]
    obtain ⟨i, hi⟩ := hy
    refine Fin.lastCases (fun h ↦ ?_) (fun j h ↦ ?_) i hi
    · rcases h with h | h
      · rw [h, positiveClockHomotopy_start]
        exact suspensionChart_endpoint E n _ (Or.inl rfl)
      · rw [h, positiveClockHomotopy_finish]
        exact suspensionChart_endpoint E n _ (Or.inr rfl)
    · rw [show a (Fin.init y) = E.rb n from a.2 _ ⟨j, h⟩]
      exact suspensionChart_base E n _

theorem collapseCube_homotopic {d : ℕ}
    (a : Ω^ (Fin d) (|toSSet.obj (E.E n)|) (E.rb n)) :
    GenLoop.Homotopic
      (GenLoop.map (Spectrum.realMap (doubleConeCollapse E) n).f
        (Spectrum.realMap (doubleConeCollapse E) n).map_pt (doubleConeCube E n a))
      (positiveSuspension E n a) := ⟨collapseCubeHomotopy E n a⟩

end StableAdams.SequentialMappingCone.OrderedStableSuspension
