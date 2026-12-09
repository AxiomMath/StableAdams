module

public import StableAdams.Geometry.ComplexAnalytic.RiemannExistence.Reduction.HomeomorphDescent
import Mathlib.AlgebraicGeometry.AlgClosed.Basic
import Mathlib.RingTheory.Coalgebra.IsFrobenius
import Mathlib.RingTheory.HopfAlgebra.Basic
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Riemann existence from finite descent

* `surjective_of_surjective_ptFunctor_map`: over a base locally of finite type over `ℂ`, a finite
  morphism that is surjective on complex points is surjective. Its image is closed and contains every
  closed point (`pointOfClosedPoint`); `Z` is Jacobson, so closed points are dense.
* **`riemannExistence_witness_of_descent`**: let `π : X ⟶ Z` be finite surjective with `Z` affine of
  finite type, and let `f : E → Pt Z` be a surjective covering. A finite étale `g : W ⟶ Z`, together
  with a fibrewise descent map `A` as in `descend_ptHomeo`, gives the literal conclusion of
  `RiemannExistenceAffine Z` for `f`.

What remains for descending `RiemannExistenceAffine` along `π` is the algebraic construction of `W`
from the algebraization on `X`. That is effectivity of descent data along finite surjections;
it is not assumed here.
-/

noncomputable section

open CategoryTheory AlgebraicGeometry StableAdams.AlgebraicPermutativeCategories Topology

namespace StableAdams.EtaleHomotopyType

namespace Artin

/-- **Finite morphisms surjective on complex points are surjective.** -/
theorem surjective_of_surjective_ptFunctor_map {W Z : Over SpecC} [LocallyOfFiniteType Z.hom]
    (g : W ⟶ Z) [IsFinite g.left] (h : Function.Surjective (ptFunctor.map g)) : Surjective g.left := by
  have : JacobsonSpace Z.left := LocallyOfFiniteType.jacobsonSpace Z.hom
  have hcl : IsClosed (Set.range g.left.base) := g.left.isClosedMap.isClosed_range
  have hsub : closedPoints Z.left ⊆ Set.range g.left.base := by
    intro z hz
    let y : ptFunctor.obj Z := ⟨pointOfClosedPoint Z.hom z hz, pointOfClosedPoint_comp _ _ _⟩
    obtain ⟨w, hw⟩ := h y
    refine ⟨w.1 default, ?_⟩
    have hw' : w.1 ≫ g.left = y.1 := congrArg Subtype.val hw
    change (w.1 ≫ g.left).base default = z
    rw [hw']
    exact pointOfClosedPoint_apply _ _ _ _
  refine ⟨fun z => ?_⟩
  have : z ∈ closure (closedPoints Z.left) := by rw [closure_closedPoints]; trivial
  exact (closure_minimal hsub hcl) this

/-- **The Riemann-existence witness from a descended finite étale cover.** -/
theorem riemannExistence_witness_of_descent {Z X W : Over SpecC} [IsAffine Z.left]
    [LocallyOfFiniteType Z.hom] (π : X ⟶ Z) [IsFinite π.left] [Surjective π.left]
    (g : W ⟶ Z) [IsFinite g.left] [Etale g.left] {E : TopCat.{0}} (f : E ⟶ ptFunctor.obj Z)
    (hcov : IsCoveringMap f) (hsurj : Function.Surjective f)
    (A : PtFib π g → E) (hAc : Continuous A) (hAf : ∀ p, f (A p) = ptFunctor.map g p.1.1)
    (hAind : ∀ p p' : PtFib π g, p.1.1 = p'.1.1 → A p = A p')
    (hAbij : ∀ (x : Pt X.hom) (e : E), f e = ptFunctor.map π x →
      ∃! w : Pt W.hom, ∃ h : ptFunctor.map g w = ptFunctor.map π x, A ⟨(w, x), h⟩ = e) :
    ∃ (W' : Over SpecC) (g' : W' ⟶ Z),
      AlgebraicGeometry.IsFinite g'.left ∧ Etale g'.left ∧ Surjective g'.left ∧
        ∃ e : ptFunctor.obj W' ≃ₜ E, ∀ w : ptFunctor.obj W', f (e w) = (ptFunctor.map g') w := by
  obtain ⟨e, he, -⟩ := descend_ptHomeo π g hcov A hAc hAf hAind hAbij
  have hpt : Function.Surjective (ptFunctor.map g) := fun z => by
    obtain ⟨x, hx⟩ := hsurj z
    exact ⟨e.symm x, by rw [← he, Homeomorph.apply_symm_apply, hx]⟩
  exact ⟨W, g, inferInstance, inferInstance, surjective_of_surjective_ptFunctor_map g hpt, e, he⟩

end Artin

end StableAdams.EtaleHomotopyType
