

module

public import StableAdams.AlgebraicTopology.EilenbergMacLane.RationalHomology.PathFibration
public import StableAdams.AlgebraicTopology.SerreSpectralSequence.Simplicial.Wang.ExactSequence
public import StableAdams.Topology.Sphere.Defs
import StableAdams.AlgebraicTopology.SimplicialSet.Homology.Coefficients.Functor
import StableAdams.AlgebraicTopology.SimplicialSet.Homology.Coefficients.TensorIso
import StableAdams.AlgebraicTopology.AdamsConjecture.DiskModel.ArithmeticInputs.SphereSimplyConnected
import StableAdams.AlgebraicTopology.EilenbergMacLane.RationalHomology.SphereHomology
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The rational homology of the loop space of a sphere

For `k ≥ 1` and `x ∈ S^{k+1}` the loop space `Ω S^{k+1} = Path x x` has rational homology
`H_q(Ω S^{k+1}; ℚ)` of dimension `1` if `k ∣ q` and `0` otherwise
(`StableAdams.OddSphereHomotopyType.Rational.loopSphere_homology_finite_finrank`).

Write `n = k + 1` and `V_q = H_q(p⁻¹(x); ℚ)` for the rational homology of the fibre of the path
fibration `p = evalOne : P Sⁿ → Sⁿ`, which is homeomorphic to `Ω Sⁿ`.  Since `Sⁿ` is simply connected,
`E²_{d,q} ≅ H_d(Sⁿ; V_q)`, which vanishes for `d ∉ {0, n}` by the coefficient lemma.  The total space
being contractible, the Wang differential is an isomorphism `E²_{n,q} ≅ E²_{0,q+k}`, so
`V_{q+k} ≅ H_n(Sⁿ; V_q)`, of the dimension of `V_q` when `V_q` is finite dimensional.  Moreover
`V_0 ≅ ℚ` and `V_N = 0` for `1 ≤ N < k`, and strong induction on `q` concludes.
-/

set_option autoImplicit false

open CategoryTheory Limits StableAdams.SphereKTheory.EuclideanUnitSphere StableAdams.EtaleHomotopyType.OddSphere.Fibration
  StableAdams.EtaleHomotopyType.OddSphere.Serre StableAdams.ConnectiveComplexKTheory.SimplicialSerreSpectralSequence.Serre

noncomputable section

namespace StableAdams.OddSphereHomotopyType.Rational

namespace LoopSphereWangSequence

open EM

local notation "Sing" W:max => TopCat.toSSet.obj (TopCat.of W)
local notation "singMap" g:max => TopCat.toSSet.map (TopCat.ofHom g)

variable {k : ℕ}

/-- The unit sphere `S^{k+1}` (`k ≥ 1`) is simply connected. -/
theorem simplyConnected_sphere (hk : 1 ≤ k) : SimplyConnectedSpace (Sphere (k + 1)) :=
  StableAdams.ArithmeticFractureSquare.DiskSphere.sc_sphere (k + 1) (by omega)

/-- `H_d(S^{k+1}; ℚ) = 0` for `d ∉ {0, k + 1}`. -/
theorem isZero_hq_sphere (hk : 1 ≤ k) {d : ℕ} (hd0 : d ≠ 0) (hdn : d ≠ k + 1) :
    IsZero (HQ (Sphere (k + 1)) d) := by
  obtain ⟨hfin, hrank⟩ := sphere_homology_finite_finrank (k + 1) (by omega) d
  rw [ite_eq_right_iff.2 (fun h => absurd h (by omega))] at hrank
  rw [ModuleCat.isZero_iff_subsingleton]
  exact Module.finrank_zero_iff.1 hrank

/-- The rational homology `V_q` of the fibre of the path fibration of `S^{k+1}` over `x`. -/
abbrev V (x : Sphere (k + 1)) (q : ℕ) : ModuleCat.{0} ℚ :=
  SSet.homology (Sing (fiber (evalOne (Sphere (k + 1)) x) x)) (ModuleCat.of ℚ ℚ) q

/-- The `E²`-page of the path fibration of `S^{k+1}` is concentrated in the columns `0`, `k + 1`. -/
theorem pathE2_col (hk : 1 ≤ k) (x : Sphere (k + 1)) : ∀ p q, p ≠ 0 → p ≠ k + 1 → IsZero (pathE2 x p q) := fun p q h0 hn => by
  have := simplyConnected_sphere hk
  exact (StableAdams.EtaleHomotopyType.OddSphere.LoopHomology.isZero_homology_of_isZero_homology_unit (V x q) (Sing (Sphere (k + 1))) p
    (isZero_hq_sphere hk h0 hn)).of_iso
    (serreE2IsoOfSimplyConnected (ModuleCat.of ℚ ℚ) (pathSpaceLifting (B := Sphere (k + 1)) x) q x p)

/-- The total space of the path fibration is rationally acyclic. -/
theorem pathSpace_acyclic (x : Sphere (k + 1)) :
    ∀ N, 1 ≤ N → IsZero (SSet.homology (Sing (pathSpace (Sphere (k + 1)) x)) (ModuleCat.of ℚ ℚ) N) :=
  fun _ hN => isZero_hq_pathSpace x (by omega)

/-- The column-zero `E²`-term is the homology of the fibre: `E²_{0,q} ≅ V_q`. -/
def pathE2ZeroIso (hk : 1 ≤ k) (x : Sphere (k + 1)) (q : ℕ) : pathE2 x 0 q ≅ V x q :=
  have := simplyConnected_sphere hk
  serreE2IsoOfSimplyConnected (ModuleCat.of ℚ ℚ) (pathSpaceLifting (B := Sphere (k + 1)) x) q x 0 ≪≫
    asIso (SSet.homology₀ε (Sing (Sphere (k + 1))) (V x q))

/-- **The Wang isomorphism** `E²_{k+1,q} ≅ E²_{0,q+k}` of the path fibration of `S^{k+1}`. -/
def pathWangθ (hk : 1 ≤ k) (x : Sphere (k + 1)) (q : ℕ) : pathE2 x (k + 1) q ≅ pathE2 x 0 (q + (k + 1) - 1) :=
  have := isIso_wangθ_of_acyclic (ModuleCat.of ℚ ℚ) (fil (singMap (evalOne (Sphere (k + 1)) x)))
    (fil_mono _) (fil_zero _) (fun N y => mem_fil_of_lt _ (Nat.lt_succ_self N) y) (pathE2_col hk x)
    (Nat.succ_le_succ hk) (pathSpace_acyclic x) q
  asIso (wangθ (ModuleCat.of ℚ ℚ) (fil (singMap (evalOne (Sphere (k + 1)) x))) (fil_mono _)
    (fil_zero _) (fun N y => mem_fil_of_lt _ (Nat.lt_succ_self N) y) (pathE2_col hk x) (Nat.succ_le_succ hk) q)

/-- `V_{q+k} ≅ H_{k+1}(S^{k+1}; V_q)`. -/
def loopWangIso (hk : 1 ≤ k) (x : Sphere (k + 1)) (q : ℕ) :
    V x (q + (k + 1) - 1) ≅ SSet.homology (Sing (Sphere (k + 1))) (V x q) (k + 1) :=
  have := simplyConnected_sphere hk
  (pathE2ZeroIso hk x _).symm ≪≫ (pathWangθ hk x q).symm ≪≫
    serreE2IsoOfSimplyConnected (ModuleCat.of ℚ ℚ) (pathSpaceLifting (B := Sphere (k + 1)) x) q x
      (k + 1)

/-- If `V_q` is finite dimensional, so is `V_{q+k}`, of the same dimension. -/
theorem loopWang_finite_finrank (hk : 1 ≤ k) (x : Sphere (k + 1)) (q : ℕ) [Module.Finite ℚ (V x q)] :
    Module.Finite ℚ (V x (q + (k + 1) - 1)) ∧
      Module.finrank ℚ (V x (q + (k + 1) - 1)) = Module.finrank ℚ (V x q) := by
  obtain ⟨hfin1, hrank1⟩ := sphere_homology_finite_finrank (k + 1) (by omega) (k + 1)
  obtain ⟨hfin, hrank⟩ := StableAdams.EtaleHomotopyType.OddSphere.CoefficientHomologyFunctor.homology_finite_and_finrank_of_finite
    (K := ℚ) (Sing (Sphere (k + 1))) (k + 1) (V x q)
  let e := (loopWangIso hk x q).toLinearEquiv
  refine ⟨Module.Finite.equiv e.symm, ?_⟩
  rw [e.finrank_eq, hrank]
  rw [ite_eq_left_iff.2 (fun h => absurd (Or.inr rfl) h)] at hrank1
  change Module.finrank ℚ (HQ (Sphere (k + 1)) (k + 1)) * _ = _
  rw [hrank1, one_mul]

/-- `V_N = 0` for `1 ≤ N < k`. -/
theorem isZero_V_of_lt (hk : 1 ≤ k) (x : Sphere (k + 1)) {N : ℕ} (h1 : 1 ≤ N) (h2 : N < k) : IsZero (V x N) :=
  (isZero_E2_zero_of_acyclic (ModuleCat.of ℚ ℚ) (fil (singMap (evalOne (Sphere (k + 1)) x)))
    (fil_mono _) (fil_zero _) (fun N y => mem_fil_of_lt _ (Nat.lt_succ_self N) y) (pathE2_col hk x)
    (pathSpace_acyclic x) N h1 (by omega)).of_iso (pathE2ZeroIso hk x N).symm

/-- **The rational homology of the fibre**, by strong induction on `q`. -/
theorem V_finite_finrank (hk : 1 ≤ k) (x : Sphere (k + 1)) (q : ℕ) :
    Module.Finite ℚ (V x q) ∧ Module.finrank ℚ (V x q) = if k ∣ q then 1 else 0 := by
  induction q using Nat.strong_induction_on with
  | _ q ih =>
    rcases Nat.eq_zero_or_pos q with rfl | hq
    · have := simplyConnected_sphere hk
      have := pathConnectedSpace_fiber_pathSpace x
      obtain ⟨h1, h2⟩ := finrank_hq_zero (Z := fiber (evalOne (Sphere (k + 1)) x) x)
      exact ⟨h1, by simp [h2]⟩
    · by_cases hlt : q < k
      · have : Subsingleton (V x q) :=
          ModuleCat.isZero_iff_subsingleton.1 (isZero_V_of_lt hk x hq hlt)
        refine ⟨inferInstance, ?_⟩
        rw [Module.finrank_zero_of_subsingleton,
          ite_eq_right_iff.2 (fun h => absurd h (Nat.not_dvd_of_pos_of_lt hq hlt))]
      · obtain ⟨q', rfl⟩ : ∃ q', q = q' + (k + 1) - 1 := ⟨q - k, by omega⟩
        have ih' := ih q' (by omega)
        have := ih'.1
        obtain ⟨hfin, hrank⟩ := loopWang_finite_finrank hk x q'
        refine ⟨hfin, ?_⟩
        rw [hrank, ih'.2]
        have hdvd : k ∣ q' + (k + 1) - 1 ↔ k ∣ q' := by
          rw [show q' + (k + 1) - 1 = q' + k by omega]
          exact Nat.dvd_add_self_right
        simp only [hdvd]

end LoopSphereWangSequence

open LoopSphereWangSequence in
/-- **The rational homology of the loop space of a sphere.**  For `k ≥ 1`, every `x ∈ S^{k+1}` and
every `q`, the rational singular homology `H_q(Ω S^{k+1}; ℚ)` of the loop space
`Ω S^{k+1} = Path x x` (compact-open topology) is finite dimensional, of dimension `1` if `k ∣ q` and
`0` otherwise. -/
theorem loopSphere_homology_finite_finrank
    (k : ℕ) (hk : 1 ≤ k) (x : Sphere (k + 1)) (q : ℕ) :
    Module.Finite ℚ (StableAdams.OddSphereHomotopyType.Rational.EM.HQ (Path x x) q) ∧
      Module.finrank ℚ (StableAdams.OddSphereHomotopyType.Rational.EM.HQ (Path x x) q) =
        if k ∣ q then 1 else 0 := by
  obtain ⟨hfin, hrank⟩ := V_finite_finrank hk x q
  let e := (EM.fibreHomologyIso x q).toLinearEquiv
  exact ⟨Module.Finite.equiv e, by rw [← e.finrank_eq, hrank]⟩

end StableAdams.OddSphereHomotopyType.Rational
