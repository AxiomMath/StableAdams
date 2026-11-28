module

public import StableAdams.AlgebraicTopology.SimplicialCategory.ComponentInverse
import Mathlib.Tactic.Lemma
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Component categories of simplicial enriched functors

For `SSet`-enriched categories `O`, `O'` and an enriched functor `Φ : O ⥤ O'` (generic):

* **`pi0Map Φ : π₀ O ⥤ π₀ O'`** on the component categories (`Pi0Cat`), `[f] ↦ [Φ f]`;
* `pi0Map_faithful`, `pi0Map_full`: if every hom component of `Φ` is bijective on components (e.g. a
  Kan–Quillen weak equivalence), `π₀ Φ` is fully faithful.
-/

open CategoryTheory Simplicial Opposite

universe v u₁ u₂

noncomputable section

namespace StableAdams.SymmetricMonoidalLocalization.CentralMonoidal

open SSet StableAdams.SectionedFibrationClassification StableAdams.SectionedFibrationClassification.Binerve StableAdams.SectionedFibrationClassification.SimpComp

variable {O : Type u₁} [EnrichedCategory SSet.{v} O] {O' : Type u₂} [EnrichedCategory SSet.{v} O']
  (Φ : EnrichedFunctor SSet.{v} O O')

/-- **The component functor of an enriched functor.** -/
def pi0Map : Pi0Cat O ⥤ Pi0Cat O' where
  obj a := show O' from Φ.obj (show O from a)
  map {a b} f := SSet.mapπ₀ (Φ.map (show O from a) (show O from b)) f
  map_id a := by
    change SSet.mapπ₀ (Φ.map (show O from a) a) (SSet.π₀.mk (lid 0 (show O from a))) = SSet.π₀.mk (lid 0 (Φ.obj (show O from a)))
    rw [SSet.mapπ₀_mk]
    exact congrArg SSet.π₀.mk (congrArg (fun φ => φ.app (op ⦋0⦌) PUnit.unit) (Φ.map_id (show O from a)))
  map_comp {a b c} f g := by
    induction f using SSet.π₀.rec with
    | mk f =>
      induction g using SSet.π₀.rec with
      | mk g =>
        change SSet.mapπ₀ (Φ.map (show O from a) c) (SSet.π₀.mk (lcomp 0 f g)) =
          π₀comp (SSet.mapπ₀ (Φ.map (show O from a) b) (SSet.π₀.mk f)) (SSet.mapπ₀ (Φ.map (show O from b) c) (SSet.π₀.mk g))
        rw [SSet.mapπ₀_mk, SSet.mapπ₀_mk, SSet.mapπ₀_mk, π₀comp_mk]
        exact congrArg SSet.π₀.mk (congrArg (fun φ => φ.app (op ⦋0⦌) (f, g)) (Φ.map_comp (show O from a) b c))

variable {Φ}

lemma pi0Map_faithful (h : ∀ a b : O, Function.Bijective (SSet.mapπ₀ (Φ.map a b))) : (pi0Map Φ).Faithful :=
  ⟨fun {a b} _ _ e => (h (show O from a) (show O from b)).1 e⟩

lemma pi0Map_full (h : ∀ a b : O, Function.Bijective (SSet.mapπ₀ (Φ.map a b))) : (pi0Map Φ).Full :=
  ⟨fun {a b} g => (h (show O from a) (show O from b)).2 g⟩

end StableAdams.SymmetricMonoidalLocalization.CentralMonoidal

end
