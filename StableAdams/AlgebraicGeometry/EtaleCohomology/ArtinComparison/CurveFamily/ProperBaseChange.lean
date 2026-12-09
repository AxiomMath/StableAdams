module

public import StableAdams.AlgebraicGeometry.EtaleCohomology.ArtinComparison.CurveFamily.DirectImage
import Mathlib.Algebra.Category.ModuleCat.FilteredColimits
import Mathlib.Tactic.Lemma
import StableAdams.AlgebraicGeometry.EtaleCohomology.ArtinComparison.CurveFamily.FiberClassExtension
import StableAdams.AlgebraicGeometry.EtaleCohomology.ArtinComparison.CurveFamily.StalkInjective
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Proper base change for the curve family: stalks are fibre cohomology

For the curve-family projection `σ` of a finite projection in
Noether position, the restrictions `H^n(σ⁻¹ W) → H^n(σ⁻¹{v})` form a cocone over the neighbourhoods of `v`, and the
induced `k`-linear map from the stalk at `v` of the direct image presheaf to the fibre cohomology is bijective
(injectivity: `curveFam_fibre_zero`; surjectivity: `curveFam_fibre_extend`), at every base point including bad ones:

  `(R^n σ_* k)_v ≅ H^n(σ⁻¹{v}; k)`  (in the actual `ConstCoh` model, Mathlib stalks).

* `fibreCocone`, `fibreStalkMap`, `fibreStalkMap_germ`;
* **`fibreStalkMap_bijective`**.
-/

noncomputable section

open CategoryTheory Opposite TopologicalSpace Set MvPolynomial StableAdams.EtaleHomotopyType Limits

namespace StableAdams.AlgebraicPermutativeCategories.HigherKilling

variable {Ps Bs : TopCat.{0}} (σ : Ps ⟶ Bs) (k : Type) [Field k] (n : ℕ) (v : Bs)

/-- Restriction to the fibre over `v`, as a cocone over the neighbourhoods of `v`. -/
def fibreCocone : Cocone ((OpenNhds.inclusion v).op ⋙ dirImPre σ k n) where
  pt := ModuleCat.of k (ConstCoh.H k (TopCat.toSSet.obj (TopCat.of (σ ⁻¹' ({v} : Set Bs) : Set Ps))) n)
  ι :=
    { app := fun U => ModuleCat.ofHom (ConstCoh.Hmap k (TopCat.toSSet.map
        (dirIncl σ (singleton_subset_iff.2 U.unop.2))) n)
      naturality := fun U U' f => by
        refine ModuleCat.hom_ext (LinearMap.ext fun c => ?_)
        exact (ConstCoh.Hmap_comp_apply k (TopCat.toSSet.map (dirIncl σ (singleton_subset_iff.2 U'.unop.2)))
          (TopCat.toSSet.map (dirIncl σ (leOfHom f.unop))) n c).symm }

/-- The map from the stalk of the direct image to the fibre cohomology. -/
def fibreStalkMap : (dirImPre σ k n).stalk v ⟶ (fibreCocone σ k n v).pt :=
  colimit.desc _ (fibreCocone σ k n v)

lemma fibreStalkMap_germ (U : Opens Bs) (hv : v ∈ U)
    (s : ConstCoh.H k (TopCat.toSSet.obj (TopCat.of (σ ⁻¹' (U : Set Bs) : Set Ps))) n) :
    fibreStalkMap σ k n v ((dirImPre σ k n).germ U v hv s) =
      ConstCoh.Hmap k (TopCat.toSSet.map (dirIncl σ (singleton_subset_iff.2 hv))) n s := by
  have := colimit.ι_desc (fibreCocone σ k n v) (op ⟨U, hv⟩)
  exact congrArg (fun φ => (ConcreteCategory.hom φ) s) this

variable {nq m : ℕ} {A : Type} [CommRing A] [Algebra ℂ A]

/-- **Proper base change for the curve family**: the stalk of the direct image at every base point maps bijectively
onto the cohomology of the fibre. -/
theorem fibreStalkMap_bijective (k : Type) [Field k] (q : MvPolynomial (Fin nq) ℂ →ₐ[ℂ] A)
    (hq : Function.Surjective q)
    (S : Finset (MvPolynomial (Fin nq) ℂ)) (hS : Ideal.span (S : Set (MvPolynomial (Fin nq) ℂ)) = RingHom.ker q)
    (lift : A → MvPolynomial (Fin nq) ℂ) (hlift : ∀ a, q (lift a) = a) (G : MvPolynomial (Fin (m + 1)) ℂ →ₐ[ℂ] A)
    {H : MvPolynomial (Fin (m + 1)) ℂ} (hH : IsUnit (finSuccEquiv ℂ m H).leadingCoeff)
    (hG : (G : MvPolynomial (Fin (m + 1)) ℂ →+* A).Finite)
    (hcov : IsCoveringMapOn (AffPt.coordMap G) {z | MvPolynomial.eval z H ≠ 0}) (n : ℕ) (v : Fin m → ℂ) :
    Function.Bijective (fibreStalkMap (curveSigma G) k n v) := by
  refine ⟨fun t t' htt => ?_, fun e => ?_⟩
  · have hsub : fibreStalkMap (curveSigma G) k n v (t - t') = 0 := by
      rw [map_sub, htt, sub_self]
    suffices h : t - t' = 0 from sub_eq_zero.1 h
    obtain ⟨U, hvU, s, hs⟩ := TopCat.Presheaf.exists_germ_eq _ (t - t')
    rw [← hs] at hsub ⊢
    erw [fibreStalkMap_germ] at hsub
    exact germ_eq_zero_of_fibre k q hq S hS lift hlift G hH hG hcov n v U hvU s hsub
  · obtain ⟨δ, hδ, ê, hê⟩ := curveFam_fibre_extend k q hq S hS lift hlift G hH hG hcov v (nn := n) e
    let U : Opens (TopCat.of (Fin m → ℂ)) := ⟨Metric.ball v δ, Metric.isOpen_ball⟩
    have hvU : v ∈ U := Metric.mem_ball_self hδ
    have hb : (Metric.ball v δ : Set (Fin m → ℂ)) ⊆ Metric.closedBall v δ := Metric.ball_subset_closedBall
    let s := ConstCoh.Hmap k (TopCat.toSSet.map (dirIncl (curveSigma G) hb)) n ê
    refine ⟨(dirImPre (curveSigma G) k n).germ U v hvU s, ?_⟩
    erw [fibreStalkMap_germ]
    have h2 := (ConstCoh.Hmap_comp_apply k (TopCat.toSSet.map (dirIncl (curveSigma G) (singleton_subset_iff.2 hvU)))
      (TopCat.toSSet.map (dirIncl (curveSigma G) hb)) n ê).symm
    erw [← Functor.map_comp] at h2
    exact h2.trans hê

end StableAdams.AlgebraicPermutativeCategories.HigherKilling
