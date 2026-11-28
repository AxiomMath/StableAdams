module

public import Mathlib.AlgebraicTopology.SimplicialSet.Subcomplex
public import Mathlib.CategoryTheory.Monoidal.Cartesian.FunctorCategory
public import Mathlib.CategoryTheory.Monoidal.Closed.FunctorToTypes
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Basic
import Mathlib.Tactic.Lemma

@[expose] public section

/-!
# Mapping complexes over an arbitrary base

For `q : Z → S` and `c : C → S`, `Map_S(C, Z)` is the strict fiber of `Map(C, Z) → Map(C, S)` over
the vertex `c`; its `r`-simplices are the maps `C × Δ[r] → Z` over `C × Δ[r] → C → S`. Restriction
along a monomorphism `i : A → C` is a base change of the relative mapping map `π`, so it is a right
fibration when `q` is. Consequently mapping complexes into a right fibration are Kan, restriction
along a monomorphism is a Kan fibration, and restriction along a right anodyne monomorphism (for
-/

open CategoryTheory MonoidalCategory MonoidalClosed Limits Simplicial MorphismProperty

namespace StableAdams.SectionedFibrationClassification

namespace MapOver

universe u

open SSet

variable {S Z : SSet.{u}} (q : Z ⟶ S)

/-- The vertex `c` of `Map(C, S)`. -/
noncomputable def name {C : SSet.{u}} (c : C ⟶ S) : 𝟙_ SSet.{u} ⟶ (ihom C).obj S := curry ((ρ_ C).hom ≫ c)

lemma name_pre {A C : SSet.{u}} (i : A ⟶ C) (c : C ⟶ S) : name c ≫ (pre i).app S = name (i ≫ c) := by
  unfold name
  rw [curry_pre_app, ← Category.assoc, MonoidalCategory.rightUnitor_naturality, Category.assoc]

/-- **The mapping complex over `S`**: the fiber of `Map(C, Z) → Map(C, S)` over `c`. -/
noncomputable abbrev MapS (C : SSet.{u}) (c : C ⟶ S) : SSet.{u} := pullback ((ihom C).map q) (name c)

/-- The inclusion `Map_S(C, Z) → Map(C, Z)`. -/
noncomputable abbrev incl (C : SSet.{u}) (c : C ⟶ S) : MapS q C c ⟶ (ihom C).obj Z := pullback.fst _ _

lemma incl_map (C : SSet.{u}) (c : C ⟶ S) :
    incl q C c ≫ (ihom C).map q = pullback.snd _ _ ≫ name c := pullback.condition

/-- **Restriction** along `i : A → C`. -/
noncomputable def res {A C : SSet.{u}} (i : A ⟶ C) (c : C ⟶ S) : MapS q C c ⟶ MapS q A (i ≫ c) :=
  pullback.lift (incl q C c ≫ (pre i).app Z) (pullback.snd _ _) (by
    rw [Category.assoc, pre_comm_ihom_map, ← Category.assoc, incl_map, Category.assoc, name_pre])

lemma res_incl {A C : SSet.{u}} (i : A ⟶ C) (c : C ⟶ S) :
    res q i c ≫ incl q A (i ≫ c) = incl q C c ≫ (pre i).app Z := pullback.lift_fst _ _ _

lemma res_snd {A C : SSet.{u}} (i : A ⟶ C) (c : C ⟶ S) :
    res q i c ≫ pullback.snd _ _ = pullback.snd _ _ := pullback.lift_snd _ _ _

section BaseChange

variable {A C : SSet.{u}} (i : A ⟶ C) (c : C ⟶ S)

/-- `Map(A, Z) ×_{Map(A, S)} Map(C, S)`. -/
noncomputable abbrev P : SSet.{u} := pullback ((ihom A).map q) ((pre i).app S)

/-- **The relative mapping map** `Map(C, Z) → Map(A, Z) ×_{Map(A, S)} Map(C, S)`. -/
noncomputable def π : (ihom C).obj Z ⟶ P q i :=
  pullback.lift ((pre i).app Z) ((ihom C).map q) (pre_comm_ihom_map i q)

lemma π_fst : π q i ≫ pullback.fst _ _ = (pre i).app Z := pullback.lift_fst _ _ _

lemma π_snd : π q i ≫ pullback.snd _ _ = (ihom C).map q := pullback.lift_snd _ _ _

/-- `Map_S(A, Z) → Map(A, Z) ×_{Map(A, S)} Map(C, S)`. -/
noncomputable def kk : MapS q A (i ≫ c) ⟶ P q i :=
  pullback.lift (incl q A (i ≫ c)) (pullback.snd _ _ ≫ name c) (by
    rw [incl_map, Category.assoc, name_pre])

lemma kk_fst : kk q i c ≫ pullback.fst _ _ = incl q A (i ≫ c) := pullback.lift_fst _ _ _

lemma kk_snd : kk q i c ≫ pullback.snd _ _ = pullback.snd _ _ ≫ name c := pullback.lift_snd _ _ _

lemma right_square : IsPullback (pullback.snd _ _) (kk q i c) (name c) (pullback.snd ((ihom A).map q) ((pre i).app S)) := by
  have s : IsPullback (pullback.snd ((ihom A).map q) (name (i ≫ c))) (kk q i c ≫ pullback.fst _ _)
      (name c ≫ (pre i).app S) ((ihom A).map q) := by
    rw [kk_fst, name_pre]
    exact (IsPullback.of_hasPullback _ _).flip
  exact IsPullback.of_bot s (kk_snd q i c).symm (IsPullback.of_hasPullback _ _).flip

lemma left_square : IsPullback (res q i c) (incl q C c) (kk q i c) (π q i) := by
  have s : IsPullback (res q i c ≫ pullback.snd _ _) (incl q C c) (name c)
      (π q i ≫ pullback.snd ((ihom A).map q) ((pre i).app S)) := by
    rw [res_snd, π_snd]
    exact (IsPullback.of_hasPullback _ _).flip
  refine IsPullback.of_right s ?_ (right_square q i c)
  apply pullback.hom_ext
  · rw [Category.assoc, Category.assoc, kk_fst, res_incl, π_fst]
  · rw [Category.assoc, Category.assoc, kk_snd, ← Category.assoc, res_snd, π_snd, incl_map]

end BaseChange

/-! ### Mapping complexes are Kan -/

section Empty

variable {C : SSet.{u}}

lemma bot_empty {U : SimplexCategoryᵒᵖ} (x : ((⊥ : C.Subcomplex) : SSet.{u}).obj U) : False := by
  have := x.2
  simp only [Subfunctor.bot_obj, Set.mem_empty_iff_false] at this

lemma tensor_bot_hom_ext {Y X : SSet.{u}} (f g : ((⊥ : C.Subcomplex) : SSet.{u}) ⊗ Y ⟶ X) : f = g := by
  ext U x
  exact (bot_empty x.1).elim

/-- The map out of `∅ × Y`. -/
def fromBotTensor (Y X : SSet.{u}) : ((⊥ : C.Subcomplex) : SSet.{u}) ⊗ Y ⟶ X where
  app U := ↾fun x => (bot_empty x.1).elim
  naturality _ _ _ := by
    ext x
    exact (bot_empty x.1).elim

/-- **`Map_S(∅, Z)` is a point.** -/
noncomputable def isTerminal_bot (c : C ⟶ S) :
    IsTerminal (MapS q ((⊥ : C.Subcomplex) : SSet.{u}) ((⊥ : C.Subcomplex).ι ≫ c)) :=
  IsTerminal.ofUniqueHom
    (fun Y => pullback.lift (curry (fromBotTensor Y Z)) (CartesianMonoidalCategory.toUnit Y)
      (uncurry_injective (tensor_bot_hom_ext _ _)))
    (fun Y f => by
      apply pullback.hom_ext
      · rw [pullback.lift_fst]
        exact uncurry_injective (tensor_bot_hom_ext _ _)
      · exact CartesianMonoidalCategory.toUnit_unique _ _)

end Empty

end MapOver

end StableAdams.SectionedFibrationClassification
