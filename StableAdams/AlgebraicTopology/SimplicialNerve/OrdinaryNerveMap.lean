module

public import Mathlib.AlgebraicTopology.SimplicialNerve
import Mathlib.Tactic.Lemma

@[expose] public section

/-!
# The canonical map from the ordinary nerve to the coherent nerve

There is a
canonical simplicial map `N C → N_hc C` which takes a chain of vertices to its strictly
composed coherent simplex, for an arbitrary simplicial category `C` and Mathlib's
`SimplicialNerve` (inclusion-ordered thickening convention).

* `chainFunctor x`: for a linear order `J` and an ordinary functor `x : J ⥤ C`, the enriched
  functor `SimplicialThickening J ⥤ C` which on the hom of each interval `[i, j]` is constant at
  the vertex of the strict composite `x(i ≤ j)` (`chainFunctor_map`); on empty intervals the
  hom of the thickening is empty.
* `nerveToCoherent C : nerve C ⟶ SimplicialNerve C`, `x ↦ chainFunctor (x ∘ ULift.down)`; it is
  simplicial (faces compose or omit arrows, degeneracies insert identities).
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory SimplicialCategory Simplicial
  EnrichedCategory Opposite

universe v u

namespace StableAdams.GammaSpaceHomotopyTheory.MappingComplexComponents

variable {C : Type u} [Category.{v} C] [SimplicialCategory C]

section Chain

variable {J : Type v} [LinearOrder J]

/-- The thickening hom of a reversed interval has no simplices. -/
lemma thickening_hom_empty {i j : SimplicialThickening J} (h : ¬ i.as ≤ j.as)
    (n : SimplexCategoryᵒᵖ) (s : (sHom i j).obj n) : False :=
  h (SimplicialThickening.Path.le ((s : ComposableArrows (i ⟶ j) _).obj ⟨0, by omega⟩))

/-- The (unique) map out of the hom of a reversed interval. -/
noncomputable def emptyMap {i j : SimplicialThickening J} (h : ¬ i.as ≤ j.as) (Y : SSet.{v}) :
    sHom i j ⟶ Y where
  app n := TypeCat.ofHom fun s => (thickening_hom_empty h n s).elim
  naturality n m f := by
    ext s
    exact (thickening_hom_empty h n s).elim

lemma hom_ext_of_not_le {i j : SimplicialThickening J} (h : ¬ i.as ≤ j.as) {Y : SSet.{v}}
    (φ ψ : sHom i j ⟶ Y) : φ = ψ := by
  ext n s
  exact (thickening_hom_empty h n s).elim

lemma hom_ext_of_not_le_tensor_left {i j : SimplicialThickening J} (h : ¬ i.as ≤ j.as)
    {Z Y : SSet.{v}} (φ ψ : sHom i j ⊗ Z ⟶ Y) : φ = ψ := by
  ext n ⟨s, t⟩
  exact (thickening_hom_empty h n s).elim

lemma hom_ext_of_not_le_tensor_right {i j : SimplicialThickening J} (h : ¬ i.as ≤ j.as)
    {Z Y : SSet.{v}} (φ ψ : Z ⊗ sHom i j ⟶ Y) : φ = ψ := by
  ext n ⟨t, s⟩
  exact (thickening_hom_empty h n s).elim

variable (x : J ⥤ C)

/-- The map of the chain enriched functor on the hom of `[i, j]`. -/
noncomputable def chainMap (i j : SimplicialThickening J) : sHom i j ⟶ sHom (x.obj i.as) (x.obj j.as) :=
  if h : i.as ≤ j.as then toUnit _ ≫ eHomEquiv SSet.{v} (x.map (homOfLE h)) else emptyMap h _

lemma chainMap_of_le {i j : SimplicialThickening J} (h : i.as ≤ j.as) :
    chainMap x i j = toUnit _ ≫ eHomEquiv SSet.{v} (x.map (homOfLE h)) := by
  simp [chainMap, h]

/-- **The strictly composed coherent simplex of a chain**: the enriched functor from the
thickening of `J` which is constant, on the hom of each interval `[i, j]`, at the vertex of the
composite arrow `x(i ≤ j)`. -/
noncomputable def chainFunctor : EnrichedFunctor SSet.{v} (SimplicialThickening J) C where
  obj i := x.obj i.as
  map := chainMap x
  map_id i := by
    rw [chainMap_of_le x (le_refl i.as), ← Category.assoc, toUnit_unique (eId SSet.{v} i ≫ _)
      (𝟙 _), Category.id_comp]
    have : x.map (homOfLE (le_refl i.as)) = 𝟙 _ := by
      rw [show homOfLE (le_refl i.as) = 𝟙 i.as from rfl, x.map_id]
    rw [this, eHomEquiv_id]
  map_comp i j k := by
    by_cases h₁ : i.as ≤ j.as
    · by_cases h₂ : j.as ≤ k.as
      · rw [chainMap_of_le x h₁, chainMap_of_le x h₂, chainMap_of_le x (h₁.trans h₂),
          ← Category.assoc, toUnit_unique (eComp SSet.{v} i j k ≫ _) (toUnit _),
          show homOfLE (h₁.trans h₂) = homOfLE h₁ ≫ homOfLE h₂ from rfl, x.map_comp,
          eHomEquiv_comp, ← tensorHom_comp_tensorHom, Category.assoc, ← Category.assoc]
        congr 1
      · exact hom_ext_of_not_le_tensor_right h₂ _ _
    · exact hom_ext_of_not_le_tensor_left h₁ _ _

lemma chainFunctor_map {i j : SimplicialThickening J} (h : i.as ≤ j.as) :
    (chainFunctor x).map i j = toUnit _ ≫ eHomEquiv SSet.{v} (x.map (homOfLE h)) :=
  chainMap_of_le x h

end Chain

/-- The chain `ULift (Fin (n + 1)) ⥤ C` of an `n`-simplex of the nerve. -/
def uliftChain {n : ℕ} (x : ComposableArrows C n) : ULift.{v} (Fin (n + 1)) ⥤ C :=
  (Monotone.functor (f := ULift.down) fun _ _ h => h) ⋙ x

variable (C) in
/-- **The canonical simplicial map `N(C) ⟶ N_hc(C)`**, sending a chain of vertices to its
strictly composed coherent simplex. -/
noncomputable def nerveToCoherent : nerve C ⟶ SimplicialNerve C where
  app n := TypeCat.ofHom fun x => chainFunctor (uliftChain x)
  naturality n m f := by
    ext x
    revert x
    change ∀ x : ComposableArrows C n.unop.len, chainFunctor (uliftChain ((nerve C).map f x)) =
      (SimplicialNerve C).map f (chainFunctor (uliftChain x))
    intro x
    refine EnrichedFunctor.ext _ (fun _ => rfl) fun i j => ?_
    change chainMap (uliftChain ((nerve C).map f x)) i j ≫ 𝟙 _ =
      (SimplicialThickening.functor f.unop.toOrderHom.uliftMap).map i j ≫
        chainMap (uliftChain x) _ _
    rw [Category.comp_id]
    by_cases h : i.as ≤ j.as
    · rw [chainMap_of_le _ h, chainMap_of_le (uliftChain x)
        (i := (SimplicialThickening.functor f.unop.toOrderHom.uliftMap).obj i)
        (j := (SimplicialThickening.functor f.unop.toOrderHom.uliftMap).obj j)
        (f.unop.toOrderHom.uliftMap.monotone h),
        ← Category.assoc, toUnit_unique (_ ≫ toUnit _) (toUnit _)]
      rfl
    · exact hom_ext_of_not_le h _ _

lemma nerveToCoherent_map {n : ℕ} (x : ComposableArrows C n) {i j : ULift.{v} (Fin (n + 1))}
    (h : i ≤ j) :
    ((nerveToCoherent C).app (op ⦋n⦌) x).map (SimplicialThickening.mk i)
      (SimplicialThickening.mk j) =
      toUnit _ ≫ eHomEquiv SSet.{v} (x.map (homOfLE h)) :=
  chainFunctor_map _ (i := SimplicialThickening.mk i) (j := SimplicialThickening.mk j) h

end StableAdams.GammaSpaceHomotopyTheory.MappingComplexComponents
