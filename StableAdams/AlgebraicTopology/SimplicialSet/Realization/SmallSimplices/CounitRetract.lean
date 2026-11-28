module

public import StableAdams.AlgebraicTopology.SimplicialSet.Realization.SmallSimplices.Basic
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar
import StableAdams.Topology.Homotopy.WeakHomotopyEquivalence.CubeLiftingProperty
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Weak equivalences are closed under retracts; small simplices via the singular realization

* `isWeak_of_retract`: a retract (in the arrow category) of a weak homotopy equivalence is one,
  from the cube lifting characterization (`StableAdams.SimplicialSpaceRealization.clp_of_isWeak`,
  `StableAdams.SimplicialSpaceRealization.isWeak_of_clp`);
* `isWeak_sset_of_retract`: the same for maps of simplicial sets;
* **`isWeak_smallSub_of_counit`**: for a space `Z` and a family `𝒰` of subsets, the inclusion of
  `𝒰`-small singular simplices of `Z` is a retract of the inclusion of `c⁻¹𝒰`-small singular
  simplices of `X = |Sing Z|` (`c` the counit), through the unit and `Sing c`. So the small-simplex
  theorem for `Z` follows from the one for `|Sing Z|`.
-/

noncomputable section

universe u

open CategoryTheory Opposite Simplicial

namespace StableAdams.EtaleHomotopyType

namespace SmallSimplices

open StableAdams.SimplicialSpaceRealization

section retract

variable {A B A' B' : Type*} [TopologicalSpace A] [TopologicalSpace B] [TopologicalSpace A']
  [TopologicalSpace B']

/-- **Retracts of weak equivalences.** -/
theorem isWeak_of_retract (i : C(A, B)) (i' : C(A', B')) (sA : C(A, A')) (rA : C(A', A))
    (sB : C(B, B')) (rB : C(B', B)) (hA : ∀ a, rA (sA a) = a) (hB : ∀ b, rB (sB b) = b)
    (h1 : ∀ a, i' (sA a) = sB (i a)) (h2 : ∀ a', i (rA a') = rB (i' a'))
    (hi' : StableAdams.GammaSpaceHomotopyTheory.IsWeakHomotopyEquivalence i') : StableAdams.GammaSpaceHomotopyTheory.IsWeakHomotopyEquivalence i := by
  refine isWeak_of_clp fun k g a hga => ?_
  obtain ⟨h', H', hh'⟩ := clp_of_isWeak hi' k (sB.comp g) (sA.comp a) fun s => by
    change i' (sA (a s)) = sB (g s)
    rw [h1, hga]
  refine ⟨rA.comp h', (H'.compContinuousMap rB).cast ?_ ?_, fun s => ?_⟩
  · ext x
    exact (h2 (h' x)).symm
  · ext x
    exact hB (g x)
  · change rA (h' s) = a s
    rw [hh' s]
    exact hA (a s)

end retract

/-- **Retracts of weak equivalences of simplicial sets.** -/
theorem isWeak_sset_of_retract {A B A' B' : SSet.{u}} (i : A ⟶ B) (i' : A' ⟶ B') (sA : A ⟶ A')
    (rA : A' ⟶ A) (sB : B ⟶ B') (rB : B' ⟶ B) (hA : sA ≫ rA = 𝟙 _) (hB : sB ≫ rB = 𝟙 _)
    (h1 : sA ≫ i' = i ≫ sB) (h2 : rA ≫ i = i' ≫ rB)
    (hi' : StableAdams.GammaSpaceHomotopyTheory.SSetW.IsWeakEquivalence i') : StableAdams.GammaSpaceHomotopyTheory.SSetW.IsWeakEquivalence i := by
  refine isWeak_of_retract (SSet.toTop.map i).hom (SSet.toTop.map i').hom (SSet.toTop.map sA).hom
    (SSet.toTop.map rA).hom (SSet.toTop.map sB).hom (SSet.toTop.map rB).hom (fun a => ?_)
    (fun b => ?_) (fun a => ?_) (fun a => ?_) hi'
  · have := ConcreteCategory.congr_hom (congrArg SSet.toTop.map hA) a
    rw [Functor.map_comp, CategoryTheory.Functor.map_id, ConcreteCategory.comp_apply] at this
    exact this
  · have := ConcreteCategory.congr_hom (congrArg SSet.toTop.map hB) b
    rw [Functor.map_comp, CategoryTheory.Functor.map_id, ConcreteCategory.comp_apply] at this
    exact this
  · have := ConcreteCategory.congr_hom (congrArg SSet.toTop.map h1) a
    simpa only [Functor.map_comp, ConcreteCategory.comp_apply] using this
  · have := ConcreteCategory.congr_hom (congrArg SSet.toTop.map h2) a
    simpa only [Functor.map_comp, ConcreteCategory.comp_apply] using this

section counit

variable (Z : TopCat.{u}) (𝒰 : Set (Set Z))

/-- The realization of the singular simplicial set. -/
abbrev X : TopCat.{u} := SSet.toTop.obj (TopCat.toSSet.obj Z)

/-- The counit `|Sing Z| → Z`. -/
abbrev c : X Z ⟶ Z := sSetTopAdj.counit.app Z

/-- The pulled-back family on `|Sing Z|`. -/
def pull : Set (Set (X Z)) := (fun U => (c Z) ⁻¹' U) '' 𝒰

/-- The unit `Sing Z → Sing |Sing Z|`. -/
abbrev η : TopCat.toSSet.obj Z ⟶ TopCat.toSSet.obj (X Z) := sSetTopAdj.unit.app (TopCat.toSSet.obj Z)

lemma η_c : η Z ≫ TopCat.toSSet.map (c Z) = 𝟙 _ := sSetTopAdj.right_triangle_components Z

lemma equiv_η {n : SimplexCategoryᵒᵖ} (σ : (TopCat.toSSet.obj Z).obj n)
    (x : stdSimplex ℝ (Fin (n.unop.len + 1))) :
    c Z ((X Z).toSSetObjEquivSet n ((η Z).app n σ) x) = Z.toSSetObjEquivSet n σ x := by
  have h := congrArg (fun φ => Z.toSSetObjEquivSet n (φ.app n σ) x) (η_c Z)
  exact h

lemma sA_mem {n : SimplexCategoryᵒᵖ} (σ : (TopCat.toSSet.obj Z).obj n) (hσ : Small 𝒰 σ) :
    Small (pull Z 𝒰) ((η Z).app n σ) := by
  obtain ⟨U, hU, h⟩ := hσ
  refine ⟨(c Z) ⁻¹' U, ⟨U, hU, rfl⟩, fun x => ?_⟩
  have e := equiv_η Z σ (Convexity.StdSimplex.toStdSimplexSet _ x)
  change c Z ((X Z).toSSetObjEquiv n ((η Z).app n σ) x) ∈ U
  rw [TopCat.toSSetObjEquiv_apply_eq, e, ← TopCat.toSSetObjEquiv_apply_eq]
  exact h x

/-- Small simplices of `Z` go to small simplices of `|Sing Z|` under the unit. -/
def sA : (smallSub 𝒰).toSSet ⟶ (smallSub (pull Z 𝒰)).toSSet :=
  SSet.Subcomplex.lift ((smallSub 𝒰).ι ≫ η Z) (by
    rintro n _ ⟨σ, rfl⟩
    exact sA_mem Z 𝒰 σ.1 σ.2)

lemma rA_mem {n : SimplexCategoryᵒᵖ} (σ : (TopCat.toSSet.obj (X Z)).obj n) (hσ : Small (pull Z 𝒰) σ) :
    Small 𝒰 ((TopCat.toSSet.map (c Z)).app n σ) := by
  obtain ⟨_, ⟨U, hU, rfl⟩, h⟩ := hσ
  exact ⟨U, hU, fun x => h x⟩

/-- Small simplices of `|Sing Z|` go to small simplices of `Z` under `Sing c`. -/
def rA : (smallSub (pull Z 𝒰)).toSSet ⟶ (smallSub 𝒰).toSSet :=
  SSet.Subcomplex.lift ((smallSub (pull Z 𝒰)).ι ≫ TopCat.toSSet.map (c Z)) (by
    rintro n _ ⟨σ, rfl⟩
    exact rA_mem Z 𝒰 σ.1 σ.2)

/-- **Small simplices descend from `|Sing Z|` to `Z`.** -/
theorem isWeak_smallSub_of_counit
    (h : StableAdams.GammaSpaceHomotopyTheory.SSetW.IsWeakEquivalence (smallSub (pull Z 𝒰)).ι) :
    StableAdams.GammaSpaceHomotopyTheory.SSetW.IsWeakEquivalence (smallSub 𝒰).ι := by
  refine isWeak_sset_of_retract (smallSub 𝒰).ι (smallSub (pull Z 𝒰)).ι (sA Z 𝒰) (rA Z 𝒰) (η Z)
    (TopCat.toSSet.map (c Z)) ?_ (η_c Z) ?_ ?_ h
  · ext n σ
    apply Subtype.ext
    exact congrArg (fun φ => φ.app n σ.1) (η_c Z)
  · rfl
  · rfl

end counit

end SmallSimplices

end StableAdams.EtaleHomotopyType
