module

public import StableAdams.AlgebraicTopology.Localization.Spectra.SuspensionSpectrum
import Mathlib.RingTheory.WittVector.IsPoly
import Mathlib.Tactic.Polynomial.Basic
import Mathlib.Tactic.ReduceModChar
import StableAdams.Topology.Homotopy.HomotopyGroup.BasepointChange
import StableAdams.Topology.Homotopy.Cube.UnitInterval
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory Set Topology unitInterval
open StableAdams.SectionedFibrationClassification StableAdams.ArithmeticFractureSquare.CompactTest StableAdams.ArithmeticFractureSquare.Serre
open StableAdams.AlgebraicPermutativeCategories.KuSpectrumComparison

noncomputable section

namespace StableAdams.LocalizedTwoSphere.TwoSphereAdamsDegree

private def axis (X : PtCGWH.{0}) : Set (I × X) := {point | point.2 = X.pt}

private abbrev Cylinder (X : PtCGWH.{0}) := PtCGWH.Collapse (axis X)

private def cylinderMk (X : PtCGWH.{0}) : C(I × X, Cylinder X) :=
  ⟨Quot.mk _, continuous_quot_mk⟩

private def reducedCylinder (X : PtCGWH.{0}) : PtCGWH.{0} := by
  haveI := isGeneratedBy_unitInterval_prod.{0} (X : Type)
  haveI := PtCGWH.ucg_collapse (W := axis X)
  haveI := X.wh.t1Space
  exact PtCGWH.of (Cylinder X)
    (PtCGWH.isWeakHausdorff_collapse ((PtCGWH.isWeakHausdorff_of_t2 (X := I)).prod X.wh)
      ((isClosed_singleton : IsClosed ({X.pt} : Set X)).preimage continuous_snd))
    (cylinderMk X (0, X.pt))

private def cylinderIn (X : PtCGWH.{0}) (time : I) : X ⟶ reducedCylinder X :=
  ⟨⟨fun point => cylinderMk X (time, point),
      (cylinderMk X).continuous.comp (continuous_const.prodMk continuous_id)⟩,
    Quot.sound ⟨rfl, rfl⟩⟩

private def cylinderOut (X : PtCGWH.{0}) : reducedCylinder X ⟶ X :=
  ⟨⟨Quot.lift (fun point : I × X => point.2) (fun _ _ same => same.1.trans same.2.symm),
      continuous_quot_lift _ continuous_snd⟩, rfl⟩

private def cylinderContract (X : PtCGWH.{0}) : ContinuousMap.Homotopy
    (ContinuousMap.id (reducedCylinder X : Type))
    ((cylinderIn X 0).toFun.comp (cylinderOut X).toFun) where
  toFun entry := Quot.lift (fun point : I × X => cylinderMk X (point.1 * σ entry.1, point.2))
    (fun _ _ same => Quot.sound same) entry.2
  continuous_toFun := by
    change Continuous (fun entry : I × Cylinder X => _)
    refine (show IsQuotientMap (cylinderMk X) from isQuotientMap_quot_mk).continuous_lift_prod_right ?_
    change Continuous (fun entry : I × (I × X) =>
      cylinderMk X (entry.2.1 * σ entry.1, entry.2.2))
    have rescale : Continuous (fun entry : I × (I × X) => entry.2.1 * σ entry.1) :=
      (continuous_fst.comp continuous_snd).mul (unitInterval.continuous_symm.comp continuous_fst)
    exact (cylinderMk X).continuous.comp (rescale.prodMk (continuous_snd.comp continuous_snd))
  map_zero_left point := by
    change _ = point
    induction point using Quot.ind with
    | mk point =>
      change cylinderMk X (point.1 * σ (0 : I), point.2) = cylinderMk X point
      simp
  map_one_left point := by
    induction point using Quot.ind with
    | mk point =>
      change cylinderMk X (point.1 * σ (1 : I), point.2) = cylinderMk X (0, point.2)
      simp

private theorem cylinderOut_weak (X : PtCGWH.{0}) :
    IsCubicalWeakEquivalence (cylinderOut X).toFun := by
  apply isCubicalWeakEquivalence_of_homotopyEquiv
    (e := { toFun := (cylinderOut X).toFun, invFun := (cylinderIn X 0).toFun
            left_inv := ⟨(cylinderContract X).symm⟩
            right_inv := ⟨(ContinuousMap.Homotopy.refl _).cast rfl rfl⟩ })

private def cylinderDesc {X Y : PtCGWH.{0}} {forward backward : X ⟶ Y}
    (track : forward.toFun.HomotopyRel backward.toFun {X.pt}) : reducedCylinder X ⟶ Y := by
  have fixed (time : I) : track (time, X.pt) = Y.pt :=
    (track.eq_fst time (mem_singleton X.pt)).trans forward.map_pt
  have respects (left right : I × X) (same : left ∈ axis X ∧ right ∈ axis X) :
      track left = track right := by
    have hl : left.2 = X.pt := same.1
    have hr : right.2 = X.pt := same.2
    change track (left.1, left.2) = track (right.1, right.2)
    rw [hl, hr]
    exact (fixed left.1).trans (fixed right.1).symm
  exact ⟨⟨Quot.lift track respects, continuous_quot_lift respects track.continuous⟩, fixed 0⟩

theorem sigmaP_map_eq_of_rel (prime : ℕ) {X Y : PtCGWH.{0}} {forward backward : X ⟶ Y}
    (track : forward.toFun.HomotopyRel backward.toFun {X.pt}) :
    (sigmaP prime).map forward = (sigmaP prime).map backward := by
  let derived := sigmaP prime
  let descend := cylinderDesc (forward := forward) (backward := backward) track
  haveI : IsIso (derived.map (cylinderOut X)) :=
    sigmaP_map_isIso_of_cubical prime (cylinderOut X) (cylinderOut_weak X)
  have ends : derived.map (cylinderIn X 0) = derived.map (cylinderIn X 1) := by
    apply (cancel_mono (derived.map (cylinderOut X))).mp
    rw [← derived.map_comp, ← derived.map_comp] <;> rfl
  have zero : cylinderIn X 0 ≫ descend = forward :=
    PtCGWH.hom_ext fun point => track.apply_zero point
  have one : cylinderIn X 1 ≫ descend = backward :=
    PtCGWH.hom_ext fun point => track.apply_one point
  calc
    derived.map forward = derived.map (cylinderIn X 0) ≫ derived.map descend := by
      rw [← derived.map_comp, zero]
    _ = derived.map (cylinderIn X 1) ≫ derived.map descend := by rw [ends]
    _ = derived.map backward := by rw [← derived.map_comp, one]

end StableAdams.LocalizedTwoSphere.TwoSphereAdamsDegree
