module

public import StableAdams.AlgebraicGeometry.Descent.FiniteEtale.DescentData

@[expose] public section

/-!
# Faithfulness of the comparison functor along a surjective morphism

Stacks 41.20.1 in the finite étale setting.

* `eq_of_comp_eq_of_surjective`: two maps `A ⟶ B` over `S`, with `B ⟶ S` étale, that agree after precomposition
  with a surjective `A' ⟶ A` are equal (the diagonal of an unramified map is an open immersion);
* **`finiteEtaleToDescent_faithful`**: for surjective `p`, the comparison functor is faithful;
* `pullFE_map_injective`: the actual base-change map on morphisms of finite étale objects is injective.
-/

universe u

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false

open CategoryTheory Limits AlgebraicGeometry

namespace StableAdams.AlgebraicPermutativeCategories

namespace FiniteSurjectiveDescent

/-- **Rigidity of maps into an étale scheme.** -/
theorem eq_of_comp_eq_of_surjective {A A' B S : Scheme.{u}} (b : B ⟶ S) [Etale b] (a : A ⟶ S)
    (f f' : A ⟶ B) (hf : f ≫ b = a) (hf' : f' ≫ b = a) (q : A' ⟶ A) [Surjective q]
    (hq : q ≫ f = q ≫ f') : f = f' := by
  let g : A ⟶ pullback b b := pullback.lift f f' (hf.trans hf'.symm)
  have hrange : Set.range g ⊆ Set.range (pullback.diagonal b) := by
    rintro _ ⟨x, rfl⟩
    obtain ⟨y, rfl⟩ := q.surjective x
    refine ⟨(q ≫ f) y, ?_⟩
    have : q ≫ f ≫ pullback.diagonal b = q ≫ g := by
      ext <;> simp [g, hq]
    rw [← Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply, Category.assoc, this]
  let l := IsOpenImmersion.lift (pullback.diagonal b) g hrange
  have hl : l ≫ pullback.diagonal b = g := IsOpenImmersion.lift_fac _ _ _
  have h1 : f = l := by
    have := congrArg (· ≫ pullback.fst b b) hl
    simpa [g] using this.symm
  have h2 : f' = l := by
    have := congrArg (· ≫ pullback.snd b b) hl
    simpa [g] using this.symm
  rw [h1, h2]

variable {X Z : Scheme.{u}} (p : X ⟶ Z) [Surjective p]

/-- **The base-change map on morphisms of finite étale objects is injective** for surjective `p`. -/
theorem pullFE_map_injective {U₁ U₂ : FiniteEtaleOver Z} (φ φ' : U₁ ⟶ U₂)
    (h : (pullFE p).map φ = (pullFE p).map φ') : φ = φ' := by
  have hl : ((pullFE p).map φ).hom.left = ((pullFE p).map φ').hom.left := by rw [h]
  have hq : pullback.fst U₁.obj.hom p ≫ φ.hom.left = pullback.fst U₁.obj.hom p ≫ φ'.hom.left := by
    have := congrArg (· ≫ pullback.fst U₂.obj.hom p) hl
    simpa [pullFE] using this
  refine ObjectProperty.hom_ext _ (Over.OverMorphism.ext ?_)
  exact eq_of_comp_eq_of_surjective U₂.obj.hom U₁.obj.hom φ.hom.left φ'.hom.left (Over.w φ.hom)
    (Over.w φ'.hom) (pullback.fst U₁.obj.hom p) hq

/-- **The comparison functor is faithful** along a surjective morphism. -/
instance finiteEtaleToDescent_faithful : (finiteEtaleToDescent p).Faithful where
  map_injective {_ _} φ φ' h := pullFE_map_injective p φ φ' (congrArg Datum.Hom.f h)

end FiniteSurjectiveDescent

end StableAdams.AlgebraicPermutativeCategories
