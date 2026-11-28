module

public import Mathlib.Order.CompletePartialOrder
public import StableAdams.Geometry.RealAlgebraic.CylindricalDecomposition.CylinderCell
public import StableAdams.Geometry.RealAlgebraic.Triangulation.SimplicialComplex
import Mathlib.Tactic.Lemma
import Mathlib.Topology.Algebra.MvPolynomial
import StableAdams.Geometry.RealAlgebraic.Triangulation.TriangulatedBase
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Compatible marked closed subcomplexes for a real algebraic closed pair

Let `h` map the realization of a finite simplicial complex `L` to `ℝⁿ`, sending every open simplex
into a cell of a family of cells each of which is inside a closed set `A` or disjoint from `A` (for
instance by sign invariance, `cell_dichotomy`). The faces whose open simplices map into `A` form a
downward closed set `B` (closedness of `A`, continuity of `h` on closed simplices = closures of open
simplices), and `h` maps the union of their closed simplices exactly onto `A ∩ K`, where `K` is the
image of `h` (every point lies in its carrier open simplex, whose cell meets `A`). A continuous
injective realization map is a homeomorphism onto `K` (continuous injection from the compact
realization to the Hausdorff `K`).

* `zeroSetF`, `cell_dichotomy`: a cell on which every polynomial of a finite family has constant
  sign lies in the common zero set of the family or misses it;
* `markedFaces`, **`markedFaces_down`**, **`image_markedFaces`**: the statement for an arbitrary compatible triangulation;
* `ballPoly`: the polynomial `R² - |y - a|²` of the Euclidean ball; `realHomeo`: the homeomorphism
  from the realization of `L` onto its image under `h`.
-/

noncomputable section

open Set Topology MvPolynomial StableAdams.ConnectiveComplexKTheory.SingularLocal

namespace StableAdams.AlgebraicPermutativeCategories.HigherKilling

variable {n : ℕ}

/-- The common zero set of a finite family. -/
def zeroSetF (S : Finset (MvPolynomial (Fin n) ℝ)) : Set (Fin n → ℝ) := {y | ∀ P ∈ S, eval y P = 0}

lemma isClosed_zeroSetF (S : Finset (MvPolynomial (Fin n) ℝ)) : IsClosed (zeroSetF S) := by
  have : zeroSetF S = ⋂ P ∈ S, {y | eval y P = 0} := by ext y; simp [zeroSetF]
  rw [this]
  exact isClosed_biInter fun P _ => isClosed_eq (MvPolynomial.continuous_eval P) continuous_const

/-- **A sign-invariant cell lies in the zero set or misses it.** -/
lemma cell_dichotomy {S : Finset (MvPolynomial (Fin n) ℝ)} {C : Set (Fin n → ℝ)} (hC : ∀ P ∈ S, SignInv P C) :
    C ⊆ zeroSetF S ∨ Disjoint C (zeroSetF S) := by
  by_cases h : (C ∩ zeroSetF S).Nonempty
  · left
    obtain ⟨y₀, hy₀C, hy₀Z⟩ := h
    intro y hy P hP
    have := hC P hP y hy y₀ hy₀C
    rw [hy₀Z P hP, sign_zero] at this
    exact sign_eq_zero_iff.1 this
  · right
    exact Set.disjoint_iff_inter_eq_empty.2 (Set.not_nonempty_iff_eq_empty.1 h)

variable (L : OSC) (h : (L.V → ℝ) → (Fin n → ℝ)) (A : Set (Fin n → ℝ))

/-- Faces whose open simplices map into `A`. -/
def markedFaces : Set (Finset L.V) := {σ | σ ∈ L.faces ∧ h '' L.openSimplex σ ⊆ A}

variable {L h A}

lemma image_closedSimp_subset {σ : Finset L.V} (hσ : σ ∈ markedFaces L h A) (hA : IsClosed A)
    (hcont : ContinuousOn h L.real) : h '' L.closedSimp σ ⊆ A := by
  rw [← L.closure_openSimplex hσ.1]
  have hc : ContinuousOn h (closure (L.openSimplex σ)) := by
    rw [L.closure_openSimplex hσ.1]; exact hcont.mono (L.closedSimp_subset_real hσ.1)
  exact hc.image_closure.trans (closure_minimal hσ.2 hA)

/-- **The marked faces are downward closed.** -/
theorem markedFaces_down (hA : IsClosed A) (hcont : ContinuousOn h L.real) {σ : Finset L.V}
    (hσ : σ ∈ markedFaces L h A) {τ : Finset L.V} (hτσ : τ ⊆ σ) (hτ : τ.Nonempty) : τ ∈ markedFaces L h A :=
  ⟨L.down σ hσ.1 τ hτσ hτ, ((Set.image_mono ((L.openSimplex_subset_closedSimp τ).trans
    (L.closedSimp_mono hτσ))).trans (image_closedSimp_subset hσ hA hcont))⟩

/-- **The marked closed simplices map exactly onto `A ∩ K`.** -/
theorem image_markedFaces (𝒞 : Set (Set (Fin n → ℝ))) (hcell : ∀ C ∈ 𝒞, C ⊆ A ∨ Disjoint C A) (hA : IsClosed A)
    (hcont : ContinuousOn h L.real) (hcells : ∀ σ ∈ L.faces, ∃ C ∈ 𝒞, h '' L.openSimplex σ ⊆ C) :
    h '' (⋃ σ ∈ markedFaces L h A, L.closedSimp σ) = A ∩ h '' L.real := by
  apply le_antisymm
  · rintro _ ⟨t, ht, rfl⟩
    simp only [mem_iUnion] at ht
    obtain ⟨σ, hσ, htσ⟩ := ht
    exact ⟨image_closedSimp_subset hσ hA hcont ⟨t, htσ, rfl⟩, t, L.closedSimp_subset_real hσ.1 htσ, rfl⟩
  · rintro x ⟨hxA, t, ht, rfl⟩
    set σ := L.supp t
    have htσ : t ∈ L.openSimplex σ := ⟨ht, rfl⟩
    obtain ⟨C, hC, hCsub⟩ := hcells σ ht.2.2
    have hCA : C ⊆ A := by
      rcases hcell C hC with h1 | h1
      · exact h1
      · exact absurd (Set.disjoint_left.1 h1 (hCsub ⟨t, htσ, rfl⟩)) (not_not.2 hxA)
    refine ⟨t, mem_iUnion₂.2 ⟨σ, ⟨ht.2.2, (hCsub).trans hCA⟩, L.openSimplex_subset_closedSimp σ htσ⟩, rfl⟩

/-- The Euclidean ball polynomial `R² - ∑ (yᵢ - aᵢ)²`. -/
def ballPoly (a : Fin n → ℝ) (R : ℝ) : MvPolynomial (Fin n) ℝ := C (R ^ 2) - ∑ i, (X i - C (a i)) ^ 2

lemma eval_ballPoly (a y : Fin n → ℝ) (R : ℝ) : eval y (ballPoly a R) = R ^ 2 - ∑ i, (y i - a i) ^ 2 := by
  simp [ballPoly]

/-- The realization of a compatible triangulation is homeomorphic to its image. -/
def realHomeo (L : OSC) (h : (L.V → ℝ) → (Fin n → ℝ)) (hc : ContinuousOn h L.real) (hi : InjOn h L.real) :
    L.real ≃ₜ h '' L.real :=
  have : CompactSpace L.real := isCompact_iff_compactSpace.1 L.isCompact_real
  let f : L.real → h '' L.real := fun t => ⟨h t.1, t.1, t.2, rfl⟩
  have hf : Continuous f := (continuousOn_iff_continuous_domRestrict.1 hc).subtype_mk _
  have hb : Function.Bijective f :=
    ⟨fun t t' he => Subtype.ext (hi t.2 t'.2 (congrArg Subtype.val he)), fun ⟨_, t, ht, rfl⟩ => ⟨⟨t, ht⟩, rfl⟩⟩
  Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective f hb) hf

lemma realHomeo_apply (L : OSC) (h : (L.V → ℝ) → (Fin n → ℝ)) (hc : ContinuousOn h L.real) (hi : InjOn h L.real)
    (t : L.real) : (realHomeo L h hc hi t : Fin n → ℝ) = h t.1 := rfl

end StableAdams.AlgebraicPermutativeCategories.HigherKilling
