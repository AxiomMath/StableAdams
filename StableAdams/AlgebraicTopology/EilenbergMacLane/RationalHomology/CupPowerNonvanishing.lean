module

public import StableAdams.AlgebraicTopology.Cohomology.Cup.KroneckerPairing
public import StableAdams.Topology.Sphere.Defs
import Mathlib.Tactic.Positivity.Finset
import StableAdams.AlgebraicTopology.Cohomology.Cup.PrimitivePowers

@[expose] public section

set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory
noncomputable section

namespace StableAdams.OddSphereHomotopyType.Rational.Cohomology

theorem homologyMap_ne_zero_of_cupPow_pullback {W Y : TopCat.{0}} (g : W ⟶ Y)
    (μ : W ⊗ W ⟶ W) {k : ℕ} (hk : 0 < k) (hke : Even k)
    (s : TopCat.of (StableAdams.SphereKTheory.EuclideanUnitSphere.Sphere k) ⟶ W) (u : H Y k)
    (hprim : pullback μ k (pullback g k u) =
      pullback (fst W W) k (pullback g k u) + pullback (snd W W) k (pullback g k u))
    (c : HQ (TopCat.of (StableAdams.SphereKTheory.EuclideanUnitSphere.Sphere k)) k)
    (hc : pairing (pullback s k (pullback g k u)) c = 1)
    (j : ℕ) (hj : 1 ≤ j) :
    ((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℚ) (k * j)).obj QObj).map g ≠ 0 := by
  intro hzero
  obtain ⟨P, ν, Z, hZ⟩ := exists_iter μ hk hke s (pullback g k u) hprim c hc j hj
  have hK := TopCat.singularKronecker_naturality (R := QObj) (M := QObj)
    g ℚ (k * j) (cupPow u j)
  rw [hzero, zero_comp] at hK
  have hKν := TopCat.singularKronecker_naturality (R := QObj) (M := QObj)
    ν ℚ (k * j) (pullback g (k * j) (cupPow u j))
  change P.singularKronecker ℚ (k * j)
      (pullback ν (k * j) (pullback g (k * j) (cupPow u j))) = _ at hKν
  change W.singularKronecker ℚ (k * j)
    (pullback g (k * j) (cupPow u j)) = 0 at hK
  rw [hK, comp_zero] at hKν
  rw [pullback_cupPow, pullback_cupPow] at hKν
  have hz := ConcreteCategory.congr_hom hKν Z
  have he : pairing (cupPow (pullback ν k (pullback g k u)) j) Z = 0 := hz
  rw [he] at hZ
  exact (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j) : (j.factorial : ℚ) ≠ 0) hZ.symm

end StableAdams.OddSphereHomotopyType.Rational.Cohomology
