module

public import StableAdams.AlgebraicTopology.SimplicialNerve.ComponentCategory
import Mathlib.Tactic.Lemma
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The ordinary-to-coherent source square of an enriched functor

For an `SSet`-enriched functor `H : C ⥤ D` of Mathlib simplicial categories (`C, D : Type u`,
`Category.{u}`), `underlying H : C ⥤ D` is its ordinary functor on vertices
(`f ↦ homEquiv⁻¹ (H ∘ homEquiv f)`), and

`nerveToCoherent_natural : N(underlying H) ≫ (N C → N_hc C)' = (N C → N_hc C) ≫ N_hc(H)`,

the source square of `H` commuting **strictly**, by the literal nerve definitions
(`MappingComplexComponents.nerveToCoherent`, `CoherentNerveDwyerKanRecognition.hcF`).
-/

open CategoryTheory Simplicial Opposite SimplicialCategory MonoidalCategory CartesianMonoidalCategory

universe u

noncomputable section

namespace StableAdams.GammaSpaceHomotopyTheory.NerveToCoherentNaturality

variable {C D : Type u} [Category.{u} C] [SimplicialCategory C] [Category.{u} D] [SimplicialCategory D]

/-- **The underlying ordinary functor of an enriched functor**, on vertices. -/
def underlying (H : EnrichedFunctor SSet.{u} C D) : C ⥤ D where
  obj := H.obj
  map {X Y} f := (eHomEquiv SSet.{u}).symm (eHomEquiv SSet.{u} f ≫ H.map X Y)
  map_id X := by
    rw [eHomEquiv_id, H.map_id, ← eHomEquiv_id, Equiv.symm_apply_apply]
  map_comp {X Y Z} f g := by
    apply (eHomEquiv SSet.{u}).injective
    rw [Equiv.apply_symm_apply, eHomEquiv_comp, eHomEquiv_comp, Equiv.apply_symm_apply,
      Equiv.apply_symm_apply, Category.assoc, Category.assoc, H.map_comp, ← tensorHom_comp_tensorHom,
      Category.assoc]

lemma eHomEquiv_underlying (H : EnrichedFunctor SSet.{u} C D) {X Y : C} (f : X ⟶ Y) :
    eHomEquiv SSet.{u} ((underlying H).map f) = eHomEquiv SSet.{u} f ≫ H.map X Y :=
  Equiv.apply_symm_apply _ _

/-- `N(F)`. -/
def nerveMapW (F : C ⥤ D) : nerve C ⟶ nerve D where
  app _ := TypeCat.ofHom fun x => x ⋙ F
  naturality _ _ _ := rfl

/-- **The ordinary-to-coherent source square of an enriched functor commutes strictly.** -/
theorem nerveToCoherent_natural (H : EnrichedFunctor SSet.{u} C D) :
    nerveMapW (underlying H) ≫ MappingComplexComponents.nerveToCoherent D = MappingComplexComponents.nerveToCoherent C ≫ CoherentNerveDwyerKanRecognition.hcF H := by
  refine NatTrans.ext (funext fun n => ConcreteCategory.hom_ext _ _ fun x => ?_)
  refine EnrichedFunctor.ext _ (fun _ => rfl) fun i j => ?_
  change MappingComplexComponents.chainMap (MappingComplexComponents.uliftChain (x ⋙ underlying H)) i j ≫ 𝟙 _ =
    MappingComplexComponents.chainMap (MappingComplexComponents.uliftChain x) i j ≫ H.map _ _
  rw [Category.comp_id]
  by_cases h : i.as ≤ j.as
  · rw [MappingComplexComponents.chainMap_of_le _ h, MappingComplexComponents.chainMap_of_le _ h, Category.assoc]
    change toUnit _ ≫ eHomEquiv SSet.{u} ((underlying H).map _) = _
    rw [eHomEquiv_underlying]
    rfl
  · exact MappingComplexComponents.hom_ext_of_not_le h _ _

end StableAdams.GammaSpaceHomotopyTheory.NerveToCoherentNaturality
