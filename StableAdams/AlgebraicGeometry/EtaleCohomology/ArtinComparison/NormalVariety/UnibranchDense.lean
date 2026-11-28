module

public import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
public import StableAdams.AlgebraicGeometry.EtaleCohomology.ArtinComparison.ElementaryFibration.AffineAlgebra
public import Mathlib.Tactic.Lemma
public import StableAdams.AlgebraicGeometry.EtaleCohomology.ArtinComparison.NormalVariety.ElementaryFibration
public import StableAdams.AlgebraicGeometry.Analytification.ZariskiDense
public import StableAdams.Geometry.ComplexAnalytic.RiemannExistence.NormalExtension.Affine
public import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Unibranch-dense finite covers

The reducible dévissage: the normalization of a reduced algebra is a finite product of normal domains, not a
domain.

* **`UnibranchDense B`**: for every nonzerodivisor `h` of `B`, the points with `h ≠ 0` are dense and every point
  with `h = 0` is unibranch with respect to them; **`unibranchDense_of_normal`**: normal domains of finite type
  have it (`dense_ne_zero`, `normalUnibranch`);
* `dense_fibπ_ne_of`, `unibranch_fibπ_of`: for `B` with `UnibranchDense B`, a map
  `G : ℂ[x₀, …, x_m] → B` with `G H` a nonzerodivisor and `O` open, the points of `B` over `O` off
  the hypersurface multisection are dense, and every point on it is unibranch with respect to them.
-/

noncomputable section

open Set Topology CategoryTheory AlgebraicGeometry StableAdams.EtaleHomotopyType MvPolynomial

namespace StableAdams.AlgebraicPermutativeCategories.HigherKilling

open AffPt

/-- Density and unibranchness of the points off every nonzerodivisor. -/
def UnibranchDense (B : Type) [CommRing B] [Algebra ℂ B] : Prop :=
  ∀ h : B, h ∈ nonZeroDivisors B → Dense {y : AffPt B | y h ≠ 0} ∧
    ∀ x : AffPt B, x h = 0 → ∀ U ∈ 𝓝 x, ∃ V ∈ 𝓝 x, V ⊆ U ∧ IsPreconnected (V ∩ {y | y h ≠ 0})

/-- **Normal domains are unibranch-dense.** -/
theorem unibranchDense_of_normal (B : Type) [CommRing B] [Algebra ℂ B] [IsDomain B] [IsIntegrallyClosed B]
    [Algebra.FiniteType ℂ B] : UnibranchDense B := fun h hh =>
  ⟨StableAdams.EtaleHomotopyType.Artin.dense_ne_zero (nonZeroDivisors.ne_zero hh),
    StableAdams.EtaleHomotopyType.RDom.normalUnibranch B h (nonZeroDivisors.ne_zero hh)⟩

variable {A B : Type} [CommRing A] [Algebra ℂ A] [CommRing B] [Algebra ℂ B] {m : ℕ}
  (O : Set (Fin m → ℂ))

lemma dense_fibπ_ne_of (hB : UnibranchDense B) (G : MvPolynomial (Fin (m + 1)) ℂ →ₐ[ℂ] B)
    {H : MvPolynomial (Fin (m + 1)) ℂ} (hGH : G H ∈ nonZeroDivisors B) (hO : IsOpen O) :
    Dense (fibπ G O ⁻¹' (restrictBase (hyperD H) O)ᶜ) := by
  have hXo : IsOpen (fibX G O) := (hO.preimage continuous_fst).preimage (continuous_splitProj G)
  have hDc : (fibπ G O ⁻¹' (restrictBase (hyperD H) O)ᶜ) = {x : fibX G O | x.1 (G H) ≠ 0} := by
    ext x; exact not_congr (fibπ_mem_hyper_iff G O H x)
  rw [hDc]
  exact (hB _ hGH).1.preimage hXo.isOpenMap_subtype_val

lemma unibranch_fibπ_of (hB : UnibranchDense B) (G : MvPolynomial (Fin (m + 1)) ℂ →ₐ[ℂ] B)
    {H : MvPolynomial (Fin (m + 1)) ℂ} (hGH : G H ∈ nonZeroDivisors B) (hO : IsOpen O) :
    ∀ x ∉ fibπ G O ⁻¹' (restrictBase (hyperD H) O)ᶜ, ∀ U ∈ 𝓝 x, ∃ W ∈ 𝓝 x, W ⊆ U ∧
      IsPreconnected (W ∩ fibπ G O ⁻¹' (restrictBase (hyperD H) O)ᶜ) := by
  have hXo : IsOpen (fibX G O) := (hO.preimage continuous_fst).preimage (continuous_splitProj G)
  have hDc : (fibπ G O ⁻¹' (restrictBase (hyperD H) O)ᶜ) = {x : fibX G O | x.1 (G H) ≠ 0} := by
    ext x; exact not_congr (fibπ_mem_hyper_iff G O H x)
  intro x hx U hU
  rw [hDc] at hx
  have hx0 : x.1 (G H) = 0 := by_contra fun h => hx h
  obtain ⟨t, ht, htU⟩ := (mem_nhds_subtype _ x U).1 hU
  obtain ⟨W, hW, hWt, hWc⟩ := (hB _ hGH).2 x.1 hx0 (t ∩ fibX G O) (Filter.inter_mem ht (hXo.mem_nhds x.2))
  refine ⟨Subtype.val ⁻¹' W, continuous_subtype_val.continuousAt.preimage_mem_nhds hW,
    fun y hy => htU (hWt hy).1, ?_⟩
  rw [hDc]
  have himg : (Subtype.val : fibX G O → AffPt B) '' (Subtype.val ⁻¹' W ∩ {x : fibX G O | x.1 (G H) ≠ 0}) =
      W ∩ {y | y (G H) ≠ 0} := by
    ext y
    constructor
    · rintro ⟨z, ⟨hzW, hzO⟩, rfl⟩; exact ⟨hzW, hzO⟩
    · rintro ⟨hyW, hyD⟩
      exact ⟨⟨y, (hWt hyW).2⟩, ⟨hyW, hyD⟩, rfl⟩
  exact (Topology.IsInducing.subtypeVal.isPreconnected_image).1 (by rw [himg]; exact hWc)

end StableAdams.AlgebraicPermutativeCategories.HigherKilling
