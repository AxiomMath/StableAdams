module

public import StableAdams.Topology.CWComplex.Abstract.RadialDiskComparison
public import TauCeti.Topology.CWComplex.Classical.Sphere.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import StableAdams.Topology.CWComplex.CellularApproximation.Relative

@[expose] public section

/-!
# Cellular approximation of sphere maps

`exists_cellular_sphere_map`: every map `S^{d-1} → W` from the sup-norm unit sphere of
`Fin d → ℝ` into a Hausdorff CW complex `W` (structured on `univ`) is homotopic to a map whose
range lies in `skeletonLT W d`, the union of the cells of dimension `< d`. In degree `0` the
sphere is empty and nothing is needed. The proof uses the CW structure on the Euclidean sphere
(`TauCeti.sphereCWComplex`, adapted from Tau Ceti) and `cellular_approximation_cw`.
-/

open Topology Set Metric StableAdams.ArithmeticFractureSquare.CWHEP

noncomputable section

universe u

namespace StableAdams.ArithmeticFractureSquare.CWCat

/-- The sup-norm unit sphere of `Fin d → ℝ` is homeomorphic to the Euclidean unit sphere. -/
def supSphereHomeo (d : ℕ) :
    sphere (0 : Fin d → ℝ) 1 ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin d)) 1 :=
  (supToEuclid d).subtype (p := (· ∈ sphere (0 : Fin d → ℝ) 1))
    (q := (· ∈ sphere (0 : EuclideanSpace ℝ (Fin d)) 1)) (fun x => by simp [norm_supToEuclid])

/-- In the CW structure of `Sᵐ ⊆ ℝ^{m+1}`, the whole sphere lies in `skeletonLT (m + 1)`. -/
theorem sphere_subset_skeletonLT (m : ℕ) :
    letI := TauCeti.sphereCWComplex (ι := Fin (m + 1)) (n := m) (by simp)
    sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1 ⊆
      (RelCWComplex.skeletonLT (sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1)
        ((m + 1 : ℕ) : ℕ∞) : Set (EuclideanSpace ℝ (Fin (m + 1)))) := by
  let _ := TauCeti.sphereCWComplex (ι := Fin (m + 1)) (n := m) (by simp)
  intro y hy
  rw [← CWComplex.union (C := sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1)] at hy
  obtain ⟨k, j, hj⟩ := mem_iUnion₂.1 hy
  have hk : k ≤ m := by
    by_contra hk
    exact (TauCeti.isEmpty_cell_sphereCWComplex (ι := Fin (m + 1)) (n := m) (by simp)
      (m := k) (by omega)).false j
  have h1 := RelCWComplex.closedCell_subset_skeletonLT k j hj
  exact RelCWComplex.skeletonLT_mono (by exact_mod_cast Nat.succ_le_succ hk) h1

variable {W : Type u} [TopologicalSpace W] [T2Space W] [CWComplex (univ : Set W)]

/-- **Cellular approximation of sphere maps.** Every map `S^{d-1} → W` into a Hausdorff CW complex
is homotopic to a map with range in `skeletonLT W d`. -/
theorem exists_cellular_sphere_map {d : ℕ} (φ : C(sphere (0 : Fin d → ℝ) 1, W)) :
    ∃ ψ : C(sphere (0 : Fin d → ℝ) 1, W),
      range ψ ⊆ (RelCWComplex.skeletonLT (univ : Set W) (d : ℕ∞) : Set W) ∧
        ψ.Homotopic φ := by
  rcases d with _ | m
  · have hE : IsEmpty (sphere (0 : Fin 0 → ℝ) 1) := by
      refine ⟨fun z => ?_⟩
      have := z.2
      rw [mem_sphere, Subsingleton.elim (z : Fin 0 → ℝ) 0, dist_self] at this
      exact zero_ne_one this
    refine ⟨φ, ?_, ContinuousMap.Homotopic.refl _⟩
    rintro _ ⟨z, -⟩
    exact hE.elim z
  · let _ := TauCeti.sphereCWComplex (ι := Fin (m + 1)) (n := m) (by simp)
    let h := supSphereHomeo (m + 1)
    let F : C(sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1, (univ : Set W)) :=
      ⟨fun z => ⟨φ (h.symm z), trivial⟩, by fun_prop⟩
    obtain ⟨g, hg, ⟨H⟩⟩ := cellular_approximation_cw (C := sphere (0 : EuclideanSpace ℝ
      (Fin (m + 1))) 1) (C' := (univ : Set W)) F
    let V : C((univ : Set W), W) := ⟨Subtype.val, continuous_subtype_val⟩
    refine ⟨V.comp (g.comp (h : C(sphere (0 : Fin (m + 1) → ℝ) 1, _))), ?_, ?_⟩
    · rintro _ ⟨z, rfl⟩
      exact hg ((m + 1 : ℕ) : ℕ∞) (h z) (sphere_subset_skeletonLT m (h z).2)
    · have h2 : (V.comp (F.comp (h : C(sphere (0 : Fin (m + 1) → ℝ) 1, _)))) = φ := by
        ext z
        change φ (h.symm (h z)) = φ z
        rw [Homeomorph.symm_apply_apply]
      rw [← h2]
      exact ((ContinuousMap.Homotopic.refl V).comp
        ((ContinuousMap.Homotopic.symm ⟨H⟩).comp (ContinuousMap.Homotopic.refl _)))

end StableAdams.ArithmeticFractureSquare.CWCat
