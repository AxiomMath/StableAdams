module

public import StableAdams.AlgebraicTopology.Cohomology.Cup.KroneckerPairing
public import StableAdams.AlgebraicTopology.Cohomology.Cup.Powers
public import StableAdams.Topology.Sphere.Defs
import Mathlib.Tactic.Positivity.Finset
import StableAdams.AlgebraicTopology.Cohomology.Cup.Sphere

@[expose] public section

set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory
open TauCeti
noncomputable section

namespace StableAdams.OddSphereHomotopyType.Rational.Cohomology

theorem pullback_comp {X Y Z : TopCat.{0}} (f : X ⟶ Y) (g : Y ⟶ Z)
    (n : ℕ) (a : H Z n) :
    pullback (f ≫ g) n a = pullback f n (pullback g n a) := by
  unfold pullback
  rw [TopCat.singularCohomologyMap_comp]
  rfl

theorem pullback_tensorHom_fst {P Q W : TopCat.{0}} (ν : P ⟶ W) (s : Q ⟶ W)
    {n : ℕ} (a : H W n) :
    pullback (ν ⊗ₘ s) n (pullback (fst W W) n a) =
      pullback (fst P Q) n (pullback ν n a) := by
  rw [← pullback_comp, ← pullback_comp, tensorHom_fst]

theorem pullback_tensorHom_snd {P Q W : TopCat.{0}} (ν : P ⟶ W) (s : Q ⟶ W)
    {n : ℕ} (a : H W n) :
    pullback (ν ⊗ₘ s) n (pullback (snd W W) n a) =
      pullback (snd P Q) n (pullback s n a) := by
  rw [← pullback_comp, ← pullback_comp, tensorHom_snd]

theorem snd_cup_self {P : TopCat.{0}} {k : ℕ} (hk : 0 < k)
    (σ : H (TopCat.of (StableAdams.SphereKTheory.EuclideanUnitSphere.Sphere k)) k) :
    cup (pullback (snd P (TopCat.of (StableAdams.SphereKTheory.EuclideanUnitSphere.Sphere k))) k σ)
      (pullback (snd P (TopCat.of (StableAdams.SphereKTheory.EuclideanUnitSphere.Sphere k))) k σ) = 0 := by
  rw [← pullback_cup, cup_sphere_self hk σ, map_zero]

theorem iter_step {W : TopCat.{0}} (μ : W ⊗ W ⟶ W) {k : ℕ}
    (hk : 0 < k) (hke : Even k) (s : TopCat.of (StableAdams.SphereKTheory.EuclideanUnitSphere.Sphere k) ⟶ W)
    (u : H W k)
    (hprim : pullback μ k u = pullback (fst W W) k u + pullback (snd W W) k u)
    (c : HQ (TopCat.of (StableAdams.SphereKTheory.EuclideanUnitSphere.Sphere k)) k) (hc : pairing (pullback s k u) c = 1)
    {j : ℕ} {P : TopCat.{0}} (ν : P ⟶ W) (Z : HQ P (k * j))
    (hZ : pairing (cupPow (pullback ν k u) j) Z = (j.factorial : ℚ)) :
    ∃ Z' : HQ (P ⊗ TopCat.of (StableAdams.SphereKTheory.EuclideanUnitSphere.Sphere k)) (k * (j + 1)),
      pairing (cupPow (pullback ((ν ⊗ₘ s) ≫ μ) k u) (j + 1)) Z' =
        ((j + 1).factorial : ℚ) := by
  obtain ⟨Z', hE1, hE2⟩ := exists_cross hk Z c
  refine ⟨Z', ?_⟩
  let y := pullback ν k u
  let σ := pullback s k u
  have hy' : pullback ((ν ⊗ₘ s) ≫ μ) k u =
      pullback (fst P (TopCat.of (StableAdams.SphereKTheory.EuclideanUnitSphere.Sphere k))) k y +
        pullback (snd P (TopCat.of (StableAdams.SphereKTheory.EuclideanUnitSphere.Sphere k))) k σ := by
    rw [pullback_comp, hprim, map_add, pullback_tensorHom_fst, pullback_tensorHom_snd]
  rw [hy', cupPow_add_succ hke _ _ (snd_cup_self hk σ) j,
    pairing_add_left, pairing_zsmul_left]
  have h1 : cupPow (pullback (fst P (TopCat.of (StableAdams.SphereKTheory.EuclideanUnitSphere.Sphere k))) k y) (j + 1) =
      pullback (fst P (TopCat.of (StableAdams.SphereKTheory.EuclideanUnitSphere.Sphere k))) (k * (j + 1)) (cupPow y (j + 1)) :=
    (pullback_cupPow _ y (j + 1)).symm
  have h2 : cupPow (pullback (fst P (TopCat.of (StableAdams.SphereKTheory.EuclideanUnitSphere.Sphere k))) k y) j =
      pullback (fst P (TopCat.of (StableAdams.SphereKTheory.EuclideanUnitSphere.Sphere k))) (k * j) (cupPow y j) :=
    (pullback_cupPow _ y j).symm
  have h3 : pairing
      (cupPow (pullback (fst P (TopCat.of (StableAdams.SphereKTheory.EuclideanUnitSphere.Sphere k))) k y) (j + 1)) Z' = 0 := by
    rw [h1]
    exact hE2 _
  have h4 : pairing (cup
      (cupPow (pullback (fst P (TopCat.of (StableAdams.SphereKTheory.EuclideanUnitSphere.Sphere k))) k y) j)
      (pullback (snd P (TopCat.of (StableAdams.SphereKTheory.EuclideanUnitSphere.Sphere k))) k σ)) Z' =
      (j.factorial : ℚ) * 1 := by
    rw [h2]
    exact (hE1 (cupPow y j) σ).trans (congrArg₂ (· * ·) hZ hc)
  rw [h3]
  erw [h4]
  rw [Nat.factorial_succ]
  push_cast
  ring

theorem pairing_inverse_cast {X : TopCat.{0}} {n m : ℕ} (h : n = m)
    (a : H X m) (z : HQ X n) :
    pairing a ((eqToHom (congrArg (HQ X) h)) z) =
      pairing ((eqToHom (congrArg (H X) h.symm)) a) z := by
  subst h
  simp

theorem exists_iter {W : TopCat.{0}} (μ : W ⊗ W ⟶ W) {k : ℕ}
    (hk : 0 < k) (hke : Even k) (s : TopCat.of (StableAdams.SphereKTheory.EuclideanUnitSphere.Sphere k) ⟶ W)
    (u : H W k)
    (hprim : pullback μ k u = pullback (fst W W) k u + pullback (snd W W) k u)
    (c : HQ (TopCat.of (StableAdams.SphereKTheory.EuclideanUnitSphere.Sphere k)) k) (hc : pairing (pullback s k u) c = 1)
    (j : ℕ) (hj : 1 ≤ j) :
    ∃ (P : TopCat.{0}) (ν : P ⟶ W) (Z : HQ P (k * j)),
      pairing (cupPow (pullback ν k u) j) Z = (j.factorial : ℚ) := by
  induction j, hj using Nat.le_induction with
  | base =>
    refine ⟨TopCat.of (StableAdams.SphereKTheory.EuclideanUnitSphere.Sphere k), s,
      (eqToHom (congrArg (HQ (TopCat.of (StableAdams.SphereKTheory.EuclideanUnitSphere.Sphere k))) (Nat.mul_one k).symm)) c, ?_⟩
    exact (pairing_inverse_cast (Nat.mul_one k).symm _ c).trans (by
      rw [cupPow_one]
      exact hc)
  | succ j hj ih =>
    obtain ⟨P, ν, Z, hZ⟩ := ih
    obtain ⟨Z', hZ'⟩ := iter_step μ hk hke s u hprim c hc ν Z hZ
    exact ⟨P ⊗ TopCat.of (StableAdams.SphereKTheory.EuclideanUnitSphere.Sphere k), (ν ⊗ₘ s) ≫ μ, Z', hZ'⟩

end StableAdams.OddSphereHomotopyType.Rational.Cohomology
