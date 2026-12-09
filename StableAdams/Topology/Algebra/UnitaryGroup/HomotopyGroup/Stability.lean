module

public import StableAdams.Topology.Algebra.UnitaryGroup.HomotopyGroup.SphereOrbitFibration
public import StableAdams.Topology.Homotopy.SerreFibration.HomotopySequence
import StableAdams.AlgebraicTopology.ClassifyingSpace.Unitary.UnitSphereHomology
import StableAdams.AlgebraicTopology.KTheory.BU.UnitaryStabilization
import TauCeti.AlgebraicTopology.Sphere.HomotopyGroup
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Unitary stability: the stabilizer of a unit vector carries the homotopy of `U(n+1)` in degrees `< 2n`

* **`subsingleton_pi_uSphere`**: for `|ι| = n + 1` and `k < 2n + 1`, `π_k(S(ℂ^ι), y) = 0` at every point. This is
  the sphere connectivity `TauCeti.subsingleton_homotopyGroup_sphere_of_lt` (real dimension
  `2n + 2`) transported along the homeomorphism `uSphereHomeo`;
* **`bijective_pi_sphereStab_incl`**: in the Serre fibration `orbP i₀ : U(ι) → S(ℂ^ι)`, the inclusion of
  the fibre over `e_{i₀}` (the stabilizer of `e_{i₀}`) into `U(ι)` is bijective on `π_k` at every point of the
  fibre, for every `k < 2n`, and surjective for `k = 2n` (`surjective_pi_sphereStab_incl`). Surjectivity is
  exactness at the total space (`range_fiberIncl_eq`) with `π_k(S) = 0`. Injectivity is the orbit criterion
  `map_fiberIncl_eq_iff_exists_liftAct` with `π_{k+1}(S) = 0` (`liftAct_one`).

For `ι = Fin (n+1)` and `i₀ = 0` the stabilizer is the block copy of `U(n)`. This is the connectivity input for
the stable range of the unitary stabilizations `sU` that govern classifier and telescope stabilization.
-/

noncomputable section

open Set Function Topology StableAdams.ArithmeticFractureSquare.Serre Metric

namespace StableAdams.ConnectiveComplexKTheory.KGeom

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- **Low homotopy groups of the unit sphere of `ℂ^ι` vanish.** -/
theorem subsingleton_pi_uSphere (n : ℕ) (hn : Fintype.card ι = n + 1) {k : ℕ} (hk : k < 2 * n + 1)
    (y : USphere ι) : Subsingleton (HomotopyGroup (Fin k) (USphere ι) y) := by
  have hE := finrank_ESph (ι := ι) n hn
  have : Subsingleton (HomotopyGroup (Fin k) (ESph ι) (uSphereHomeo y)) :=
    TauCeti.subsingleton_homotopyGroup_sphere_of_lt hE (by simpa using hk) _
  exact (bijective_pi_homeo (N := Fin k) uSphereHomeo y).injective.subsingleton

variable (i₀ : ι)

/-- **The stabilizer inclusion is surjective on `π_k` for `k ≤ 2n`.** -/
theorem surjective_pi_sphereStab_incl (n : ℕ) (hn : Fintype.card ι = n + 1) {k : ℕ} (hk : k < 2 * n + 1)
    (e : fiber (orbP i₀) (basePt i₀)) :
    Surjective (StableAdams.CubicalRelativeHomotopy.HomotopyGroup.map (N := Fin k) (fiberIncl (orbP i₀) (basePt i₀))
      (rfl : fiberIncl (orbP i₀) (basePt i₀) e = e.1)) := by
  intro c
  have h := range_fiberIncl_eq (isSerreFibration_orbP i₀) e k
  have hS := subsingleton_pi_uSphere n hn hk (basePt i₀)
  have : c ∈ Set.range (StableAdams.CubicalRelativeHomotopy.HomotopyGroup.map (N := Fin k) (fiberIncl (orbP i₀) (basePt i₀))
      (rfl : fiberIncl (orbP i₀) (basePt i₀) e = e.1)) := by
    rw [h]
    exact hS.elim _ _
  exact this

/-- **The stabilizer inclusion is bijective on `π_k` for `k < 2n`.** -/
theorem bijective_pi_sphereStab_incl (n : ℕ) (hn : Fintype.card ι = n + 1) {k : ℕ} (hk : k < 2 * n)
    (e : fiber (orbP i₀) (basePt i₀)) :
    Bijective (StableAdams.CubicalRelativeHomotopy.HomotopyGroup.map (N := Fin k) (fiberIncl (orbP i₀) (basePt i₀))
      (rfl : fiberIncl (orbP i₀) (basePt i₀) e = e.1)) := by
  refine ⟨fun c c' h => ?_, surjective_pi_sphereStab_incl i₀ n hn (by omega) e⟩
  obtain ⟨g, hg⟩ := (map_fiberIncl_eq_iff_exists_liftAct (isSerreFibration_orbP i₀) e k c c').1 h
  have hS := subsingleton_pi_uSphere n hn (k := k + 1) (by omega) (basePt i₀)
  rw [show g = 1 from hS.elim _ _, liftAct_one] at hg
  exact hg

end StableAdams.ConnectiveComplexKTheory.KGeom
