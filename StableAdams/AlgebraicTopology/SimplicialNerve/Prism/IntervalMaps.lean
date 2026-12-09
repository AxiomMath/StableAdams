module

public import Mathlib.AlgebraicTopology.SimplicialNerve
import StableAdams.AlgebraicTopology.SimplicialNerve.OrdinaryNerveMap

@[expose] public section

open CategoryTheory MonoidalCategory Opposite Simplicial
open StableAdams.GammaSpaceHomotopyTheory

noncomputable section

namespace StableAdams.EvenPicardSpectrum.MayRectification

universe u v

variable {J I : Type v} [LinearOrder J] [LinearOrder I]
variable {C : Type u} [EnrichedCategory SSet.{v} C]

/-- An enriched thickening diagram specified on its comparable intervals. -/
structure MayThickeningIntervalMaps (vertex : J → C) where
  map (a b : J) (h : a ≤ b) :
    nerve (SimplicialThickening.Path a b) ⟶ (vertex a ⟶[SSet.{v}] vertex b)
  map_id (a : J) :
    eId SSet.{v} (SimplicialThickening.mk a) ≫ map a a le_rfl = eId SSet.{v} (vertex a)
  map_comp (a b c : J) (hab : a ≤ b) (hbc : b ≤ c) :
    eComp SSet.{v} (SimplicialThickening.mk a) ⟨b⟩ ⟨c⟩ ≫ map a c (hab.trans hbc) =
      (map a b hab ⊗ₘ map b c hbc) ≫ eComp SSet.{v} (vertex a) (vertex b) (vertex c)

namespace MayThickeningIntervalMaps

variable {vertex : J → C} (D : MayThickeningIntervalMaps vertex)

private def mapAll (a b : SimplicialThickening J) :
    (a ⟶[SSet.{v}] b) ⟶ (vertex a.as ⟶[SSet.{v}] vertex b.as) :=
  if h : a.as ≤ b.as then D.map a.as b.as h else MappingComplexComponents.emptyMap h _

private theorem mapAll_of_le (a b : SimplicialThickening J) (h : a.as ≤ b.as) :
    D.mapAll a b = D.map a.as b.as h := dite_eq_left h

/-- Extend the specified maps to all ordered pairs in the original
simplicial thickening. -/
def toEnrichedFunctor : EnrichedFunctor SSet.{v} (SimplicialThickening J) C where
  obj a := vertex a.as
  map := D.mapAll
  map_id a := by
    rw [D.mapAll_of_le a a le_rfl]
    exact D.map_id a.as
  map_comp a b c := by
    by_cases hab : a.as ≤ b.as
    · by_cases hbc : b.as ≤ c.as
      · rw [D.mapAll_of_le a b hab, D.mapAll_of_le b c hbc, D.mapAll_of_le a c (hab.trans hbc)]
        exact D.map_comp a.as b.as c.as hab hbc
      · exact MappingComplexComponents.hom_ext_of_not_le_tensor_right hbc _ _
    · exact MappingComplexComponents.hom_ext_of_not_le_tensor_left hab _ _

theorem toEnrichedFunctor_map (a b : SimplicialThickening J) (h : a.as ≤ b.as) :
    D.toEnrichedFunctor.map a b = D.map a.as b.as h :=
  D.mapAll_of_le a b h

/-- Compatibility on comparable intervals suffices for exact outer
restriction, even when the order map identifies vertices. -/
theorem toEnrichedFunctor_reindex (α : I →o J) (E : MayThickeningIntervalMaps (vertex ∘ α))
    (compat : ∀ (a b : I) (h : a ≤ b),
      E.map a b h = (SimplicialThickening.functor α).map ⟨a⟩ ⟨b⟩ ≫
        D.map (α a) (α b) (α.monotone h)) :
    E.toEnrichedFunctor = (SimplicialThickening.functor α).comp SSet.{v} D.toEnrichedFunctor := by
  refine EnrichedFunctor.ext SSet.{v} (fun _ => rfl) fun a b => ?_
  change E.toEnrichedFunctor.map a b ≫ 𝟙 _ =
    (SimplicialThickening.functor α).map a b ≫
      D.toEnrichedFunctor.map ((SimplicialThickening.functor α).obj a)
        ((SimplicialThickening.functor α).obj b)
  rw [Category.comp_id]
  by_cases h : a.as ≤ b.as
  · rw [E.toEnrichedFunctor_map a b h]
    have target := D.toEnrichedFunctor_map ((SimplicialThickening.functor α).obj a)
      ((SimplicialThickening.functor α).obj b) (α.monotone h)
    exact (compat a.as b.as h).trans
      (congrArg ((SimplicialThickening.functor α).map a b ≫ ·) target).symm
  · exact MappingComplexComponents.hom_ext_of_not_le h _ _

theorem toEnrichedFunctor_reindex_of_heq (α : I →o J) {vertex' : I → C}
    (E : MayThickeningIntervalMaps vertex') (obj_eq : ∀ a, vertex' a = vertex (α a))
    (compat : ∀ (a b : I) (h : a ≤ b),
      HEq (E.map a b h) ((SimplicialThickening.functor α).map ⟨a⟩ ⟨b⟩ ≫
        D.map (α a) (α b) (α.monotone h))) :
    E.toEnrichedFunctor = (SimplicialThickening.functor α).comp SSet.{v} D.toEnrichedFunctor := by
  have same : vertex' = vertex ∘ α := funext obj_eq
  subst vertex'
  exact D.toEnrichedFunctor_reindex α E (fun a b h => eq_of_heq (compat a b h))

/-- The exact endpoint comparison can also be checked on comparable
intervals, with their prescribed object identifications. -/
theorem toEnrichedFunctor_eq (F : EnrichedFunctor SSet.{v} (SimplicialThickening J) C)
    (obj_eq : ∀ a, vertex a = F.obj ⟨a⟩)
    (map_eq : ∀ (a b : J) (h : a ≤ b), HEq (D.map a b h) (F.map ⟨a⟩ ⟨b⟩)) :
    D.toEnrichedFunctor = F := by
  refine EnrichedFunctor.ext SSet.{v} (fun a => obj_eq a.as) fun a b => ?_
  by_cases h : a.as ≤ b.as
  · rw [D.toEnrichedFunctor_map a b h]
    exact comp_eq_of_heq _ _ _ (map_eq a.as b.as h)
  · exact MappingComplexComponents.hom_ext_of_not_le h _ _
where
  comp_eq_of_heq {X Y Z : SSet.{v}} (f : X ⟶ Y) (g : X ⟶ Z) (e : Y = Z)
      (h : HEq f g) : f ≫ eqToHom e = g := by
    subst Z
    simpa only [eqToHom_refl, Category.comp_id] using eq_of_heq h

end MayThickeningIntervalMaps

private abbrev SimplexOrder (U : SimplexCategoryᵒᵖ) := ULift.{v} (Fin (U.unop.len + 1))

end StableAdams.EvenPicardSpectrum.MayRectification
