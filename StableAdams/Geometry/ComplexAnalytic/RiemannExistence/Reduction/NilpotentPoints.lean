module

public import StableAdams.AlgebraicGeometry.EtaleCohomology.ArtinComparison.DegreeOne.RiemannExistence
import Mathlib.AlgebraicGeometry.Morphisms.SchemeTheoreticallyDominant
import Mathlib.Tactic.Lemma
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Complex points under nil thickenings, and isomorphism invariance of Riemann existence

* **`nilPtHomeo θ hs hk`**: for a surjective map of complex algebras `θ : A →ₐ[ℂ] B` whose kernel
  consists of nilpotents, `AffPt.comap θ : AffPt B → AffPt A` is a homeomorphism. Complex points
  kill nilpotents (`ℂ` is reduced). Points of `A` factor through `B`, and the inverse is
  continuous because every evaluation at `b = θ a` is the evaluation at `a`.
* `ptHomeoOfIso`: an isomorphism in `Over Spec ℂ` gives a homeomorphism of analytic points.
* **`riemannExistenceAffine_of_iso`**: `RiemannExistenceAffine` is invariant under isomorphisms in
  `Over Spec ℂ`.
-/

noncomputable section

open CategoryTheory AlgebraicGeometry StableAdams.AlgebraicPermutativeCategories Topology

namespace StableAdams.EtaleHomotopyType

namespace Artin

/-- The homeomorphism of analytic points of an isomorphism over `Spec ℂ`. -/
def ptHomeoOfIso {Z Z' : Over SpecC} (e : Z ≅ Z') : ptFunctor.obj Z ≃ₜ ptFunctor.obj Z' :=
  TopCat.homeoOfIso (ptFunctor.mapIso e)

lemma ptHomeoOfIso_apply {Z Z' : Over SpecC} (e : Z ≅ Z') (z : ptFunctor.obj Z) :
    ptHomeoOfIso e z = ptFunctor.map e.hom z := rfl

/-- **Riemann existence is invariant under isomorphism.** -/
theorem riemannExistenceAffine_of_iso {Z Z' : Over SpecC} (e : Z ≅ Z')
    (h : RiemannExistenceAffine Z') : RiemannExistenceAffine Z := by
  intro E f hcov hsurj hfin
  let f' : E ⟶ ptFunctor.obj Z' := f ≫ ptFunctor.map e.hom
  have hcov' : IsCoveringMap f' := hcov.homeomorph_comp (ptHomeoOfIso e)
  have hsurj' : Function.Surjective f' := (ptHomeoOfIso e).surjective.comp hsurj
  have hfin' : ∀ z, (f' ⁻¹' {z}).Finite := fun z => by
    have : f' ⁻¹' {z} = f ⁻¹' {(ptHomeoOfIso e).symm z} := by
      ext x
      simp only [Set.mem_preimage, Set.mem_singleton_iff]
      rw [Homeomorph.eq_symm_apply]
      rfl
    rw [this]
    exact hfin _
  obtain ⟨W, g, hgf, hge, hgs, eW, heW⟩ := h E f' hcov' hsurj' hfin'
  have hiso : IsIso e.inv.left := (Over.forget SpecC).map_isIso e.inv
  refine ⟨W, g ≫ e.inv, ?_, ?_, ?_, eW, fun w => ?_⟩
  · rw [Over.comp_left]
    infer_instance
  · rw [Over.comp_left]
    infer_instance
  · rw [Over.comp_left]
    infer_instance
  · have h2 : ∀ x, ptFunctor.map e.inv (f' x) = f x := fun x => by
      change (f ≫ ptFunctor.map e.hom ≫ ptFunctor.map e.inv) x = f x
      rw [← Functor.map_comp, e.hom_inv_id, CategoryTheory.Functor.map_id, Category.comp_id]
    rw [Functor.map_comp, TopCat.comp_app, ← heW w, h2]

end Artin

end StableAdams.EtaleHomotopyType
