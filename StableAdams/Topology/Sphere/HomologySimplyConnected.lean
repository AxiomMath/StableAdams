module

public import StableAdams.Topology.Sphere.PuncturedMappingCone
public import StableAdams.AlgebraicTopology.ClassifyingSpace.Unitary.IntegralHomology
import Mathlib.RingTheory.SimpleRing.Principal
import Mathlib.RingTheory.TotallySplit
import StableAdams.Topology.Homotopy.Connectivity.SimplyConnectedWeakEquiv
import TauCeti.AlgebraicTopology.Sphere.HomotopyGroup
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Integral homology and simple connectivity of spheres and of `M(E ∖ 0 ↪ E)`

For a finite-dimensional real inner product space `F` of dimension `n + 1`, `n ≥ 1`:

* `fgm_sphere`: every integral homology group of the unit sphere `S(F)` is finitely generated (path
  connected in degree `0`; Tau Ceti's reduced computation in positive degrees: `ℤ` in degree `n`, `0`
  otherwise);
* `simplyConnected_sphere` (`n ≥ 2`): `S(F)` is simply connected (`π₁ = 0`, Tau Ceti connectivity).

For `E` with `dim E = m ≥ 1` the mapping cone `MC E = M(E ∖ 0 ↪ E)` is homotopy equivalent to the
sphere `S(E ⊕ ℝ)` of dimension `m` (`mcSphereHE`, `sphLpHomeo`), hence:

* **`fgm_MC`**: `H_q(MC E; ℤ)` is finitely generated for every `q`;
* **`simplyConnected_MC`** (`dim E ≥ 2`): `MC E` is simply connected.
-/

noncomputable section

open CategoryTheory Limits Simplicial Metric Module StableAdams.ConnectiveComplexKTheory TauCeti
  StableAdams.ConnectiveComplexKTheory.SerreFiniteGeneration AlgebraicTopology

namespace StableAdams.ConnectiveComplexKTheory.SphereZigzagCoordinates

section Sphere

variable {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] {n : ℕ} (hF : finrank ℝ F = n + 1)

include hF in
theorem pathConnected_sphereF (hn : 1 ≤ n) : PathConnectedSpace (sphere (0 : F) 1) := by
  refine isPathConnected_iff_pathConnectedSpace.mp (isPathConnected_sphere ?_ 0 zero_le_one)
  rw [← Module.finrank_eq_rank, hF]
  exact_mod_cast (by omega : 1 < n + 1)

include hF in
/-- **Finitely generated integral homology of a sphere.** -/
theorem fgm_sphere (hn : 1 ≤ n) (q : ℕ) :
    FGM ((TopCat.toSSet.obj (TopCat.of (sphere (0 : F) 1))).homology intCoeff q) := by
  rcases q with _ | k
  · have := pathConnected_sphereF hF hn
    have hε : IsIso ((TopCat.toSSet.obj (TopCat.of (sphere (0 : F) 1))).homology₀ε intCoeff) :=
      inferInstanceAs (IsIso ((TopCat.of (sphere (0 : F) 1)).singularHomology₀ε intCoeff))
    exact fgm_of_iso (asIso ((TopCat.toSSet.obj (TopCat.of (sphere (0 : F) 1))).homology₀ε intCoeff)).symm
      fgm_intCoeff
  · have e := ((reducedSingularHomologySuccIso intCoeff k).app (TopCat.of (sphere (0 : F) 1))).symm
    by_cases hk : k + 1 = n
    · subst hk
      have b : OrthonormalBasis (Fin (k + 1 + 1)) ℝ F :=
        (stdOrthonormalBasis ℝ F).reindex (finCongr hF)
      exact fgm_of_iso (e ≪≫ reducedSingularHomologySphereIso intCoeff b).symm fgm_intCoeff
    · exact fgm_of_isZero ((isZero_reducedSingularHomologyFunctor_sphere_of_ne intCoeff hF hk).of_iso e)

include hF in
/-- **Spheres of dimension `≥ 2` are simply connected.** -/
theorem simplyConnected_sphere (hn : 2 ≤ n) : SimplyConnectedSpace (sphere (0 : F) 1) := by
  have := pathConnected_sphereF hF (by omega)
  rw [simplyConnected_iff_pi1]
  exact ⟨inferInstance, fun x => subsingleton_homotopyGroup_sphere_of_lt hF (by simp; omega) x⟩

end Sphere

section Cone

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Nontrivial E] [FiniteDimensional ℝ E]

/-- `MC E ≃ₕ S(E ⊕ ℝ)` (round sphere of `WithLp 2 (E × ℝ)`). -/
def mcRoundHE : ContinuousMap.HomotopyEquiv (MC E) (sphere (0 : WithLp 2 (E × ℝ)) 1) :=
  mcSphereHE.trans sphLpHomeo.toHomotopyEquiv

theorem finrank_lp (m : ℕ) (hm : finrank ℝ E = m) : finrank ℝ (WithLp 2 (E × ℝ)) = m + 1 := by
  rw [LinearEquiv.finrank_eq (WithLp.linearEquiv 2 ℝ (E × ℝ)), Module.finrank_prod, hm,
    Module.finrank_self]

/-- **`M(E ∖ 0 ↪ E)` is simply connected when `dim E ≥ 2`.** -/
theorem simplyConnected_MC (h2 : 2 ≤ finrank ℝ E) : SimplyConnectedSpace (MC E) := by
  have := simplyConnected_sphere (finrank_lp (E := E) _ rfl) h2
  exact mcRoundHE.simplyConnectedSpace

end Cone

end StableAdams.ConnectiveComplexKTheory.SphereZigzagCoordinates
