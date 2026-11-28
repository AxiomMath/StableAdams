module

public import StableAdams.AlgebraicGeometry.EtaleCohomology.ArtinComparison.ElementaryFibration.AffineAlgebra
public import Mathlib.RingTheory.Finiteness.Defs
public import Mathlib.Topology.Connected.PathConnected
import Mathlib.Analysis.LocallyConvex.AbsConvexOpen
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.Linter.Style
import Mathlib.Tactic.TypeStar
import StableAdams.AlgebraicGeometry.EtaleCohomology.ArtinComparison.FiniteProjection.Proper
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The elementary-fibration map of a finite projection

* `lpc_of_isOpen`: open subsets of normed spaces have arbitrarily small path-connected neighbourhoods;
* `continuous_fibπ`, `isClosedMap_fibπ`, `finite_fibre_fibπ'`: the elementary-fibration map of a finite projection
  is continuous and closed with finite fibres;
* `fibπ_mem_hyper_iff`: `fibπ x` lies on the hypersurface multisection iff `x (G H) = 0`.
-/

noncomputable section

open Set Topology MvPolynomial Metric

namespace StableAdams.AlgebraicPermutativeCategories.HigherKilling

open AffPt

/-- **Open subsets of normed spaces are locally path connected** (balls). -/
lemma lpc_of_isOpen {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {O : Set E} (hO : IsOpen O) :
    ∀ v : O, ∀ S ∈ 𝓝 v, ∃ N' ∈ 𝓝 v, N' ⊆ S ∧ IsPathConnected N' := by
  intro v S hS
  obtain ⟨t, ht, htS⟩ := (mem_nhds_subtype _ v S).1 hS
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.1 (Filter.inter_mem ht (hO.mem_nhds v.2))
  refine ⟨Subtype.val ⁻¹' ball v.1 r, continuous_subtype_val.continuousAt.preimage_mem_nhds (ball_mem_nhds _ hr),
    fun w hw => htS (hball hw).1, ?_⟩
  have himg : (Subtype.val : O → E) '' (Subtype.val ⁻¹' ball v.1 r) = ball v.1 r :=
    image_preimage_eq_of_subset fun w hw => ⟨⟨w, (hball hw).2⟩, rfl⟩
  exact (Topology.IsInducing.subtypeVal.isPathConnected_iff).2
    (by rw [himg]; exact (convex_ball _ _).isPathConnected (nonempty_ball.2 hr))

variable {A : Type} [CommRing A] [Algebra ℂ A] {m : ℕ} (G : MvPolynomial (Fin (m + 1)) ℂ →ₐ[ℂ] A)
  (O : Set (Fin m → ℂ))

lemma continuous_splitProj : Continuous (splitProj G) := (splitHomeo m).continuous.comp continuous_coordMap

lemma continuous_fibπ : Continuous (fibπ G O) :=
  (baseHomeo O).continuous.comp ((continuous_splitProj G).restrictPreimage)

lemma isClosedMap_fibπ (hG : (G : MvPolynomial (Fin (m + 1)) ℂ →+* A).Finite) : IsClosedMap (fibπ G O) :=
  (baseHomeo O).isClosedMap.comp
    (((splitHomeo m).isClosedMap.comp (isProperMap_coordMap hG).isClosedMap).restrictPreimage _)

lemma finite_fibre_fibπ' (hG : (G : MvPolynomial (Fin (m + 1)) ℂ →+* A).Finite) (z : O × ℂ) :
    (fibπ G O ⁻¹' {z}).Finite := by
  refine ((finite_fibre_coordMap hG ((splitHomeo m).symm (z.1.1, z.2))).preimage
    Subtype.val_injective.injOn).subset fun x hx => ?_
  have h1 : splitProj G x.1 = (z.1.1, z.2) := by
    rw [← fibπ_apply]; rw [show fibπ G O x = z from hx]
  show coordMap G x.1 = (splitHomeo m).symm (z.1.1, z.2)
  rw [← h1, splitProj, Homeomorph.symm_apply_apply]

lemma fibπ_mem_hyper_iff (H : MvPolynomial (Fin (m + 1)) ℂ) (x : fibX G O) :
    fibπ G O x ∈ restrictBase (hyperD H) O ↔ x.1 (G H) = 0 := by
  show ((fibπ G O x).1.1, (fibπ G O x).2) ∈ hyperD H ↔ _
  rw [fibπ_apply]
  show MvPolynomial.eval (Fin.cons (splitProj G x.1).2 (splitProj G x.1).1 : Fin (m + 1) → ℂ) H = 0 ↔ _
  have : (Fin.cons (splitProj G x.1).2 (splitProj G x.1).1 : Fin (m + 1) → ℂ) = coordMap G x.1 := by
    show Fin.cons (coordMap G x.1 0) (Fin.tail (coordMap G x.1)) = _
    exact Fin.cons_self_tail _
  rw [this, ← apply_q_eq_eval]

end StableAdams.AlgebraicPermutativeCategories.HigherKilling
