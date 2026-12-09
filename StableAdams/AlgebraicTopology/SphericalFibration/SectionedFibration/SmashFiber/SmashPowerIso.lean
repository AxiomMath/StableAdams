module

public import StableAdams.AlgebraicTopology.SphericalFibration.SelfEquivalence.RealizedSmashPower
public import StableAdams.Topology.CWComplex.Classical.FlatSmashPower
public import StableAdams.AlgebraicTopology.SimplicialSet.Realization.CWComplex.Basic
import StableAdams.AlgebraicTopology.SimplicialSet.Realization.Hausdorff
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory Opposite Topology
open StableAdams.SectionedFibrationClassification.SmashPow StableAdams.GammaSpaceHomotopyTheory.PtSSet
open StableAdams.GammaSpaceHomotopyTheory.VerticalGridNerveResolution.SmashPower

noncomputable section
universe u

namespace StableAdams.SectionedSmashFibration

variable (X : StableAdams.SectionedFibrationClassification.SmashPow.PtSSet.{u}) (n : ℕ)

def fxToPow : FX X (n + 1) ⟶ spow X n where
  app K :=
    ⟨fun o => o.elim ((spow X n).obj K).point
      (fun t => sflat X n K (fun i => t.val (ULift.up i))), rfl⟩
  naturality K L θ := by
    apply Pointed.Hom.ext
    funext o
    cases o with
    | none => exact ((spow X n).map θ).map_point.symm
    | some t =>
      change Option.elim (tupMap X (FinU (n + 1)) θ (some t))
        ((spow X n).obj L).point
        (fun t => sflat X n L (fun i => t.val (ULift.up i))) =
        ((spow X n).map θ).toFun (sflat X n K (fun i => t.val (ULift.up i)))
      rw [sflat_map]
      by_cases h : ∀ a, act X θ (t.val a) ≠ pt X L
      · rw [tupMap_some_of X θ t h]
        rfl
      · rw [tupMap_some_of_not X θ t h]
        exact ((sflat_eq_point_iff n L _).2 (by
          push Not at h
          obtain ⟨⟨i⟩, hi⟩ := h
          exact ⟨i, hi⟩)).symm

theorem fxToPow_quot (K : SimplexCategoryᵒᵖ)
    (p : FinU.{u} (n + 1) → X.obj K) :
    ((fxToPow X n).app K).toFun (quot X p) =
      sflat X n K (fun i => p (ULift.up i)) := by
  classical
  unfold quot
  split_ifs with h
  · rfl
  · change ((spow X n).obj K).point = _
    exact ((sflat_eq_point_iff n K _).2 (by
      push Not at h
      obtain ⟨⟨i⟩, hi⟩ := h
      exact ⟨i, hi⟩)).symm

theorem fxToPow_bijective (K : SimplexCategoryᵒᵖ) :
    Function.Bijective ((fxToPow X n).app K).toFun := by
  constructor
  · intro a b hab
    cases a with
    | none =>
      cases b with
      | none => rfl
      | some b =>
        have hb := (sflat_eq_point_iff n K _).1 hab.symm
        obtain ⟨i, hi⟩ := hb
        exact False.elim (b.property (ULift.up i) hi)
    | some a =>
      cases b with
      | none =>
        have ha := (sflat_eq_point_iff n K _).1 hab
        obtain ⟨i, hi⟩ := ha
        exact False.elim (a.property (ULift.up i) hi)
      | some b =>
        rcases (sflat_eq_iff n K _ _).1 hab with h | ⟨ha, _⟩
        · apply congrArg some
          apply Subtype.ext
          funext ⟨i⟩
          exact congrFun h i
        · obtain ⟨i, hi⟩ := ha
          exact False.elim (a.property (ULift.up i) hi)
  · intro x
    obtain ⟨p, rfl⟩ := sflat_surjective n K x
    exact ⟨quot X (fun i => p i.down), fxToPow_quot X n K _⟩

def fxPowIso : FX X (n + 1) ≅ spow X n :=
  StableAdams.ConnectiveComplexKTheory.ContData.isoOfBijective (fxToPow X n) (fxToPow_bijective X n)

theorem fxPowIso_quot (K : SimplexCategoryᵒᵖ)
    (p : FinU.{u} (n + 1) → X.obj K) :
    ((fxPowIso X n).hom.app K).toFun (quot X p) =
      sflat X n K (fun i => p (ULift.up i)) := fxToPow_quot X n K p

def fxPowHomeo :
    SSet.toTop.obj (toSSet.obj (FX X (n + 1))) ≃ₜ
      SSet.toTop.obj (toSSet.obj (spow X n)) :=
  TopCat.homeoOfIso (SSet.toTop.mapIso (toSSet.mapIso (fxPowIso X n)))

def fxFlatHomeo :
    SSet.toTop.obj (toSSet.obj (FX X (n + 1))) ≃ₜ
      StableAdams.ArithmeticFractureSquare.CWFlatSmash.positive (RP X) n :=
  (fxPowHomeo X n).trans
    ((powHomeo X n).trans (StableAdams.ArithmeticFractureSquare.CWFlatSmash.positiveHomeo (RP X) n).symm)

end StableAdams.SectionedSmashFibration
