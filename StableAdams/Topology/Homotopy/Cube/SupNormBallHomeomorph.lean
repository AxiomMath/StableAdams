module

public import Mathlib.Analysis.Convex.GaugeRescale
public import Mathlib.Analysis.InnerProductSpace.PiL2

@[expose] public section

/-!
# Sup-norm and Euclidean unit balls

Mathlib's classical CW complexes use characteristic maps on the closed unit ball of
`Fin m → ℝ` with the **sup norm**; the `CellAttach` pushouts use closed unit balls of real
inner product spaces. There is a norm-preserving homeomorphism

  `ballHomeo m : closedBall (0 : Fin m → ℝ) 1 ≃ₜ closedBall (0 : Eucl m) 1`,

`Eucl m = EuclideanSpace ℝ (ULift.{u} (Fin m))` (a real inner product space of dimension `m` in
any universe `u`), built from Mathlib's gauge rescaling `gaugeRescaleHomeomorph` of the image of
the sup-norm ball onto the Euclidean ball. Norm preservation (`norm_supHomeo`, `norm_ballHomeo_symm`) gives: spheres go
to spheres and open balls to open balls.
-/

open Metric Set Topology
open scoped Pointwise

universe u

noncomputable section

namespace StableAdams.GammaSpaceHomotopyTheory.HighCellRelativeExcision

/-- The Euclidean space of dimension `m` in universe `u`. -/
abbrev Eucl (m : ℕ) : Type u := EuclideanSpace ℝ (ULift.{u} (Fin m))

theorem finrank_eucl (m : ℕ) : Module.finrank ℝ (Eucl.{u} m) = m := by
  rw [finrank_euclideanSpace, Fintype.card_ulift, Fintype.card_fin]

/-- The linear identification `(Fin m → ℝ) ≃L Eucl m`. -/
def supToEucl (m : ℕ) : (Fin m → ℝ) ≃L[ℝ] Eucl.{u} m :=
  (ContinuousLinearEquiv.piCongrLeft ℝ (fun _ => ℝ) Equiv.ulift.symm).trans
    (EuclideanSpace.equiv (ULift.{u} (Fin m)) ℝ).symm

/-- The image of the sup-norm closed unit ball in `Eucl m`. -/
def supBall (m : ℕ) : Set (Eucl.{u} m) := supToEucl m '' closedBall 0 1

theorem mem_smul_supBall {m : ℕ} {r : ℝ} (hr : r ≠ 0) (y : Eucl.{u} m) :
    y ∈ r • supBall m ↔ (supToEucl m).symm y ∈ r • closedBall (0 : Fin m → ℝ) 1 := by
  constructor
  · rintro ⟨_, ⟨v, hv, rfl⟩, rfl⟩
    refine ⟨v, hv, ?_⟩
    simp
  · rintro ⟨v, hv, hvy⟩
    refine ⟨supToEucl m v, ⟨v, hv, rfl⟩, ?_⟩
    change r • supToEucl m v = y
    rw [← map_smul]
    change supToEucl m (r • v) = y
    have hvy' : r • v = (supToEucl m).symm y := hvy
    rw [hvy', ContinuousLinearEquiv.apply_symm_apply]

theorem gauge_supBall {m : ℕ} (y : Eucl.{u} m) :
    gauge (supBall m) y = ‖(supToEucl m).symm y‖ := by
  have h1 := gauge_closedBall (E := Fin m → ℝ) (zero_le_one' ℝ) ((supToEucl.{u} m).symm y)
  rw [div_one] at h1
  rw [← h1]
  unfold gauge
  congr 1
  ext r
  simp only [mem_ofPred_eq]
  constructor
  · rintro ⟨hr, h⟩; exact ⟨hr, (mem_smul_supBall hr.ne' y).1 h⟩
  · rintro ⟨hr, h⟩; exact ⟨hr, (mem_smul_supBall hr.ne' y).2 h⟩

theorem convex_supBall (m : ℕ) : Convex ℝ (supBall.{u} m) :=
  (convex_closedBall 0 1).linear_image (supToEucl m).toLinearEquiv.toLinearMap

theorem supBall_mem_nhds (m : ℕ) : supBall.{u} m ∈ 𝓝 0 := by
  have h := (supToEucl.{u} m).toHomeomorph.isOpenMap.image_mem_nhds
    (closedBall_mem_nhds (0 : Fin m → ℝ) zero_lt_one)
  simpa [supBall] using h

theorem isVonNBounded_supBall (m : ℕ) : Bornology.IsVonNBounded ℝ (supBall.{u} m) :=
  NormedSpace.isVonNBounded_of_isBounded _
    ((supToEucl m : (Fin m → ℝ) →L[ℝ] Eucl m).lipschitzWith.isBounded_image isBounded_closedBall)

/-- The gauge rescaling of `Eucl m` taking `supBall m` to the Euclidean unit ball. -/
def rescale (m : ℕ) : Eucl.{u} m ≃ₜ Eucl.{u} m :=
  gaugeRescaleHomeomorph (supBall m) (closedBall 0 1) (convex_supBall m) (supBall_mem_nhds m)
    (isVonNBounded_supBall m) (convex_closedBall 0 1) (closedBall_mem_nhds 0 zero_lt_one)
    (NormedSpace.isVonNBounded_closedBall _ _ _)

theorem norm_rescale (m : ℕ) (y : Eucl.{u} m) :
    ‖rescale m y‖ = ‖(supToEucl m).symm y‖ := by
  have h := gauge_gaugeRescale (supBall m) (absorbent_nhds_zero (closedBall_mem_nhds
      (0 : Eucl.{u} m) zero_lt_one)) (NormedSpace.isVonNBounded_closedBall _ _ _) y
  rw [gauge_closedBall (zero_le_one' ℝ), div_one, gauge_supBall] at h
  exact h

/-- The norm-preserving homeomorphism of ambient spaces `(Fin m → ℝ) ≃ₜ Eucl m`. -/
def supHomeo (m : ℕ) : (Fin m → ℝ) ≃ₜ Eucl.{u} m :=
  (supToEucl m).toHomeomorph.trans (rescale m)

theorem norm_supHomeo (m : ℕ) (v : Fin m → ℝ) : ‖supHomeo.{u} m v‖ = ‖v‖ := by
  change ‖rescale m (supToEucl m v)‖ = ‖v‖
  rw [norm_rescale, ContinuousLinearEquiv.symm_apply_apply]

theorem norm_supHomeo_symm (m : ℕ) (z : Eucl.{u} m) : ‖(supHomeo.{u} m).symm z‖ = ‖z‖ := by
  rw [← norm_supHomeo.{u} m, Homeomorph.apply_symm_apply]

/-- **The ball homeomorphism** `closedBall (0 : Fin m → ℝ) 1 ≃ₜ closedBall (0 : Eucl m) 1`
(norm preserving). -/
def ballHomeo (m : ℕ) : closedBall (0 : Fin m → ℝ) 1 ≃ₜ closedBall (0 : Eucl.{u} m) 1 :=
  (supHomeo.{u} m).subtype (fun v => by
    simp only [mem_closedBall_zero_iff, norm_supHomeo])

theorem ballHomeo_apply_coe (m : ℕ) (v : closedBall (0 : Fin m → ℝ) 1) :
    ((ballHomeo.{u} m v : Eucl.{u} m)) = supHomeo m v := rfl

theorem ballHomeo_symm_apply_coe (m : ℕ) (z : closedBall (0 : Eucl.{u} m) 1) :
    (((ballHomeo.{u} m).symm z : Fin m → ℝ)) = (supHomeo m).symm z := rfl

theorem norm_ballHomeo_symm (m : ℕ) (z : closedBall (0 : Eucl.{u} m) 1) :
    ‖(((ballHomeo.{u} m).symm z : Fin m → ℝ))‖ = ‖(z : Eucl.{u} m)‖ := norm_supHomeo_symm m z

end StableAdams.GammaSpaceHomotopyTheory.HighCellRelativeExcision
