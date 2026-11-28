module

public import StableAdams.AlgebraicTopology.EilenbergMacLane.RationalHomology.Primitive
public import StableAdams.Topology.Sphere.Defs
import Mathlib.Tactic.Positivity.Finset
import StableAdams.AlgebraicTopology.EilenbergMacLane.RationalHomology.AxisMap
import StableAdams.AlgebraicTopology.Cohomology.Cup.PrimitivePowers
import StableAdams.AlgebraicTopology.EilenbergMacLane.RationalHomology.CupPowerNonvanishing

@[expose] public section

set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory
noncomputable section

namespace StableAdams.OddSphereHomotopyType.Rational.Cohomology

theorem hspace_primitive_of_ranks {X : Type} [TopologicalSpace X] [h : HSpace X]
    (k : ℕ) (hk : 0 < k)
    (hX : ∀ q, Module.Finite ℚ (HQ (TopCat.of X) q) ∧
      Module.finrank ℚ (HQ (TopCat.of X) q) = if k ∣ q then 1 else 0)
    (a : H (TopCat.of X) k) :
    pullback (TopCat.ofHom h.hmul) k a =
      pullback (fst (TopCat.of X) (TopCat.of X)) k a +
        pullback (snd (TopCat.of X) (TopCat.of X)) k a := by
  apply hspace_primitive k hk.ne'
  exact axisMap_surjective h.e k hk (fun q => (hX q).1)
    (by simpa using (hX 0).2) (fun p hp hpk => by
      simpa [Nat.not_dvd_of_pos_of_lt hp hpk] using (hX p).2)

theorem homologyMap_ne_zero_of_ranks {X Y : Type} [TopologicalSpace X]
    [TopologicalSpace Y] [h : HSpace X] (g : C(X,Y)) (k : ℕ)
    (hk : 0 < k) (hke : Even k)
    (hX : ∀ q, Module.Finite ℚ (HQ (TopCat.of X) q) ∧
      Module.finrank ℚ (HQ (TopCat.of X) q) = if k ∣ q then 1 else 0)
    (s : C(StableAdams.SphereKTheory.EuclideanUnitSphere.Sphere k, X)) (u : H (TopCat.of Y) k)
    (c : HQ (TopCat.of (StableAdams.SphereKTheory.EuclideanUnitSphere.Sphere k)) k)
    (hc : pairing (pullback (TopCat.ofHom (g.comp s)) k u) c = 1)
    (j : ℕ) (hj : 1 ≤ j) :
    push (TopCat.ofHom g) (k * j) ≠ 0 := by
  apply homologyMap_ne_zero_of_cupPow_pullback (TopCat.ofHom g)
    (TopCat.ofHom h.hmul) hk hke (TopCat.ofHom s) u
    (hspace_primitive_of_ranks k hk hX _) c
  · change pairing (pullback (TopCat.ofHom s ≫ TopCat.ofHom g) k u) c = 1 at hc
    rw [pullback_comp] at hc
    exact hc
  · exact hj

end StableAdams.OddSphereHomotopyType.Rational.Cohomology
