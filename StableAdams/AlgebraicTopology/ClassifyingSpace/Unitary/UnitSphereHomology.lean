module

public import StableAdams.Topology.Algebra.UnitaryGroup.SphereAction
public import StableAdams.AlgebraicTopology.BarConstruction.BorelConstruction.HomologySphereFiber
public import TauCeti.AlgebraicTopology.Singular.Sphere
public import StableAdams.AlgebraicTopology.ClassifyingSpace.Circle.NerveLevels
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Normed.Algebra.GelfandRadius
import Mathlib.Tactic.Measurability.Init
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The rational homology of the unit sphere of `ℂ^ι`

For a nonempty finite `ι`, the unit sphere `S(ℂ^ι)` (`USphere ι`) is homeomorphic to the unit
sphere of the real inner product space `EuclideanSpace ℂ ι` of dimension `2 |ι|`.  By the sphere
computation (from Tau Ceti) its rational homology is `ℚ` in degrees `0` and `2|ι| - 1` and
vanishes otherwise, and the map to a point is an isomorphism on `H_0`.
-/

noncomputable section

open CategoryTheory Limits Simplicial Metric TauCeti AlgebraicTopology

namespace StableAdams.ConnectiveComplexKTheory

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- The sphere of `EuclideanSpace ℂ ι`. -/
abbrev ESph (ι : Type) [Fintype ι] : Type := sphere (0 : EuclideanSpace ℂ ι) 1

theorem norm_toLp_sq (x : ι → ℂ) : ‖(WithLp.toLp 2 x : EuclideanSpace ℂ ι)‖ ^ 2 = ∑ i, ‖x i‖ ^ 2 := by
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]

theorem hip_eq_one_iff (x : ι → ℂ) : hip x x = 1 ↔ ‖(WithLp.toLp 2 x : EuclideanSpace ℂ ι)‖ = 1 := by
  rw [hip_self_eq_sum, ← norm_toLp_sq]
  constructor
  · intro h
    have h2 : ‖(WithLp.toLp 2 x : EuclideanSpace ℂ ι)‖ ^ 2 = 1 := by exact_mod_cast h
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 h2
  · intro h
    rw [h]
    simp

/-- `S(ℂ^ι) ≃ₜ S(EuclideanSpace ℂ ι)`. -/
def uSphereHomeo : USphere ι ≃ₜ ESph ι where
  toFun x := ⟨WithLp.toLp 2 x.1, mem_sphere_zero_iff_norm.2 ((hip_eq_one_iff x.1).1 x.2)⟩
  invFun y := ⟨WithLp.ofLp y.1, (hip_eq_one_iff _).2 (mem_sphere_zero_iff_norm.1 y.2)⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := ((PiLp.continuous_toLp 2 _).comp continuous_subtype_val).subtype_mk _
  continuous_invFun := ((PiLp.continuous_ofLp 2 _).comp continuous_subtype_val).subtype_mk _

theorem finrank_real_euclidean : Module.finrank ℝ (EuclideanSpace ℂ ι) = 2 * Fintype.card ι := by
  rw [finrank_real_of_complex, finrank_euclideanSpace]

/-- The rational homology of `S(ℂ^ι)` and of `S(EuclideanSpace ℂ ι)`. -/
def uSphereHomologyIso (q : ℕ) :
    (fibreSSet (USphere ι)).homology ratCoeff q ≅
      ((singularHomologyFunctor (ModuleCat.{0} ℚ) q).obj ratCoeff).obj (TopCat.of (ESph ι)) :=
  ratHomologyHomeo uSphereHomeo q

variable (n : ℕ) (hn : Fintype.card ι = n + 1)

include hn in
theorem finrank_ESph : Module.finrank ℝ (EuclideanSpace ℂ ι) = (2 * n + 1) + 1 := by
  rw [finrank_real_euclidean, hn]
  ring

include hn in
/-- **Vanishing** outside degrees `0` and `2n + 1`. -/
theorem isZero_uSphere (q : ℕ) (h0 : q ≠ 0) (hq : q ≠ 2 * n + 1) :
    IsZero ((fibreSSet (USphere ι)).homology ratCoeff q) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero h0
  exact (isZero_reducedSingularHomologyFunctor_sphere_of_ne (E := EuclideanSpace ℂ ι) ratCoeff
    (finrank_ESph n hn)
    hq).of_iso ((uSphereHomologyIso (k + 1)).trans
      ((reducedSingularHomologySuccIso ratCoeff k).app _).symm)

/-- An orthonormal basis of `EuclideanSpace ℂ ι` over `ℝ`, indexed by `Fin (2n + 2)`. -/
def realBasis : OrthonormalBasis (Fin ((2 * n + 1) + 1)) ℝ (EuclideanSpace ℂ ι) :=
  (stdOrthonormalBasis ℝ (EuclideanSpace ℂ ι)).reindex (finCongr (finrank_ESph n hn))

/-- **The top homology** `H_{2n+1}(S(ℂ^ι); ℚ) ≅ ℚ`. -/
def uSphereTopIso : (fibreSSet (USphere ι)).homology ratCoeff (2 * n + 1) ≅ ratCoeff :=
  uSphereHomologyIso (2 * n + 1) ≪≫
    ((reducedSingularHomologySuccIso ratCoeff (2 * n)).app _).symm ≪≫
      reducedSingularHomologySphereIso ratCoeff (realBasis n hn)

include hn in
theorem pathConnected_ESph : PathConnectedSpace (ESph ι) := by
  refine isPathConnected_iff_pathConnectedSpace.mp (isPathConnected_sphere ?_ 0 zero_le_one)
  rw [← Module.finrank_eq_rank, finrank_ESph n hn]
  exact_mod_cast (by omega : 1 < 2 * n + 1 + 1)

include hn in
theorem pathConnected_uSphere : PathConnectedSpace (USphere ι) := by
  have := pathConnected_ESph n hn
  exact uSphereHomeo.symm.surjective.pathConnectedSpace uSphereHomeo.symm.continuous

include hn in
/-- **`H_0` of the sphere**: the map to a point is an isomorphism. -/
theorem isIso_uSphere_zero :
    IsIso (SSet.homologyMap (SSet.stdSimplex.isTerminalObj₀.from (fibreSSet (USphere ι)))
      ratCoeff 0) := by
  have := pathConnected_uSphere n hn
  have hε : IsIso ((fibreSSet (USphere ι)).homology₀ε ratCoeff) :=
    inferInstanceAs (IsIso ((TopCat.of (USphere ι)).singularHomology₀ε ratCoeff))
  have h := SSet.homologyMap_homology₀ε ratCoeff
    (SSet.stdSimplex.isTerminalObj₀.from (fibreSSet (USphere ι)))
  have : IsIso (SSet.homologyMap (SSet.stdSimplex.isTerminalObj₀.from (fibreSSet (USphere ι)))
      ratCoeff 0 ≫ (Δ[0] : SSet.{0}).homology₀ε ratCoeff) := by
    rw [h]; exact hε
  exact IsIso.of_isIso_comp_right _ ((Δ[0] : SSet.{0}).homology₀ε ratCoeff)

end StableAdams.ConnectiveComplexKTheory
