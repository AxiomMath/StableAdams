module

public import StableAdams.AlgebraicTopology.AdamsConjecture.DiskModel.ArithmeticInputs.RealizedMayModel
public import StableAdams.AlgebraicTopology.SphericalFibration.RepresentationSphere.GradedSphere
import Mathlib.Analysis.LocallyConvex.AbsConvexOpen
import Mathlib.Tactic.Basify
import StableAdams.AlgebraicTopology.BarConstruction.ActionNerve.SimplyConnected
import StableAdams.AlgebraicTopology.AdamsConjecture.DiskModel.ArithmeticInputs.FiniteProduct
import Std.Internal.Order.Automation
import Std.Tactic.BVDecide.Normalize.Prop
import TauCeti.AlgebraicTopology.FundamentalGroup.VanKampen.Basic
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Spheres of dimension ≥ 2, the sphere factor, and endpoint 2

* `sphereComplHomeo`: the unit sphere minus a point is Euclidean space (Mathlib's `stereographic'` chart);
* **`sc_sphere`**: the unit sphere in `ℝ^{n+1}`, `n ≥ 2`, is simply connected (two antipodal charts, the
  two-set van Kampen criterion `simplyConnectedSpace_of_interior_union`, path-connectedness of `ℝ^n ∖ {pt}`);
* **`sc_onePoint`**: `(ℂ^m)⁺`, `m ≥ 1`, is simply connected (Mathlib's `onePointEquivSphereOfFinrankEq`);
  `sc_sphSet_succ_true`: the sphere factor `sphSet (k+1) true = SphT (k+1) = (ℂ^{k+1})⁺`;
* **`sc_fGL_all`**: the single-factor target — for every `i : ℕ` and `b : Bool`,
  `SimplyConnectedSpace (SSet.toTop.obj (SSet.uliftFunctor.{1,0}.obj (fGL i b).actionCat.singNerve))`;
* **`sc_glMayU`**: endpoint 2 — `SimplyConnectedSpace (SSet.toTop.obj (glMayU (I := I) S))` for every `n`, `I`, `S`
  (`sc_glMayU_of_factors`).
-/

open Metric Set Module

noncomputable section

namespace StableAdams.ArithmeticFractureSquare.DiskSphere

/-- The complement of a point of the unit sphere, through the stereographic chart, is Euclidean space. -/
def sphereComplHomeo (n : ℕ) [Fact (finrank ℝ (EuclideanSpace ℝ (Fin (n + 1))) = n + 1)]
    (v : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) :
    ↥({v}ᶜ : Set (sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1)) ≃ₜ EuclideanSpace ℝ (Fin n) :=
  (Homeomorph.setCongr (stereographic'_source (n := n) v).symm).trans
    ((stereographic' n v).toHomeomorphSourceTarget.trans
      ((Homeomorph.setCongr (stereographic'_target (n := n) v)).trans (Homeomorph.Set.univ _)))

/-- **Spheres of dimension at least two are simply connected.** -/
theorem sc_sphere (n : ℕ) (hn : 2 ≤ n) :
    SimplyConnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) := by
  have : Fact (finrank ℝ (EuclideanSpace ℝ (Fin (n + 1))) = n + 1) := ⟨by simp⟩
  let v : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 := ⟨EuclideanSpace.single 0 1, by simp⟩
  let w : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 := ⟨-EuclideanSpace.single 0 1, by simp⟩
  have hvw : v ≠ w := by
    intro h
    have h1 := congrArg (fun p : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 => (p : EuclideanSpace ℝ (Fin (n + 1))) 0) h
    simp [v, w] at h1
    norm_num at h1
  have : SimplyConnectedSpace ↥({v}ᶜ : Set (sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1)) :=
    BarSC.sc_of_homeomorph (sphereComplHomeo n v)
  have : SimplyConnectedSpace ↥({w}ᶜ : Set (sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1)) :=
    BarSC.sc_of_homeomorph (sphereComplHomeo n w)
  refine TauCeti.simplyConnectedSpace_of_interior_union (A := {v}ᶜ) (B := {w}ᶜ) ?_ ?_
  · rw [isOpen_compl_singleton.interior_eq, isOpen_compl_singleton.interior_eq]
    ext p
    simp only [mem_union, mem_compl_iff, mem_singleton_iff, mem_univ, iff_true]
    by_contra h
    rw [not_or, not_not, not_not] at h
    exact hvw (h.1.symm.trans h.2)
  · let φ := stereographic' n v
    have hrank : 1 < Module.rank ℝ (EuclideanSpace ℝ (Fin n)) := by
      rw [← Module.finrank_eq_rank, finrank_euclideanSpace, Fintype.card_fin]
      exact_mod_cast (show 1 < n by omega)
    have hpc := isPathConnected_compl_singleton_of_one_lt_rank hrank (φ w)
    have hw : w ∈ φ.source := by rw [stereographic'_source]; exact Ne.symm hvw
    have himg : φ.symm '' ({φ w}ᶜ) = ({v}ᶜ ∩ {w}ᶜ : Set (sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1)) := by
      ext p
      constructor
      · rintro ⟨q, hq, rfl⟩
        have hqt : q ∈ φ.target := by rw [stereographic'_target]; exact mem_univ _
        have hs := φ.map_target hqt
        rw [stereographic'_source] at hs
        refine ⟨hs, fun h => hq ?_⟩
        rw [mem_singleton_iff] at h ⊢
        rw [← h, φ.right_inv hqt]
      · rintro ⟨hp, hpw⟩
        have hps : p ∈ φ.source := by rw [stereographic'_source]; exact hp
        refine ⟨φ p, fun h => hpw ?_, φ.left_inv hps⟩
        rw [mem_singleton_iff] at h ⊢
        exact φ.injOn hps hw h
    rw [← himg]
    exact hpc.image' (φ.continuousOn_symm.mono (by rw [stereographic'_target]; exact subset_univ _))

/-- **The one-point compactification of `ℂ^m`, `m ≥ 1`, is simply connected.** -/
theorem sc_onePoint (m : ℕ) (hm : 1 ≤ m) : SimplyConnectedSpace (OnePoint (Fin m → ℂ)) := by
  have h : finrank ℝ (Fin m → ℂ) + 1 = Fintype.card (Fin (2 * m + 1)) := by
    rw [Module.finrank_pi_fintype, Complex.finrank_real_complex]
    simp [Finset.sum_const]
    ring
  have := sc_sphere (2 * m) (by omega)
  exact BarSC.sc_of_homeomorph (onePointEquivSphereOfFinrankEq h)

open StableAdams.ConnectiveComplexKTheory in
instance sc_sphSet_succ_true (k : ℕ) : SimplyConnectedSpace (sphSet (k + 1) true) := by
  have := sc_onePoint (k + 1) (by omega)
  have : SimplyConnectedSpace (SphT (k + 1)) := this
  exact BarSC.sc_of_homeomorph ((Homeomorph.setCongr (show sphSet (k + 1) true = univ from rfl)).trans
    (Homeomorph.Set.univ _))

open StableAdams.ConnectiveComplexKTheory in
/-- **The single-factor simple-connectivity theorem**: for every `i : ℕ` and `b : Bool`,
`|ulift B_sing(sphSet i b ⋊ GL_i)|` (`fGL i b`) is simply connected. -/
theorem sc_fGL_all (i : ℕ) (b : Bool) :
    SimplyConnectedSpace (SSet.toTop.obj (SSet.uliftFunctor.{1, 0}.obj (fGL i b).actionCat.singNerve)) := by
  cases b with
  | false => exact sc_fGL_false i
  | true =>
    cases i with
    | zero => exact sc_fGL_zero true
    | succ k => exact sc_fGL (k + 1) true

open StableAdams.ConnectiveComplexKTheory.GammaBar in
/-- **Endpoint 2**: for every `n`, `I : Vec n` and `S : RS n`, `|glMayU S|` is simply connected. -/
theorem sc_glMayU {n : ℕ} (I : StableAdams.ConnectiveComplexKTheory.GammaSpaceRigidSections.Vec n) (S : StableAdams.ConnectiveComplexKTheory.GammaSpaceRigidSections.RS n) :
    SimplyConnectedSpace (SSet.toTop.obj (StableAdams.ArithmeticFractureSquare.ModP.Et.glMayU (I := I) S)) :=
  sc_glMayU_of_factors I S fun _ => sc_fGL_all _ _

end StableAdams.ArithmeticFractureSquare.DiskSphere
