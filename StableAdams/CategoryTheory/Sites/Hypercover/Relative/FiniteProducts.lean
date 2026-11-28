module

public import Mathlib.Algebra.Group.End
public import Mathlib.CategoryTheory.Limits.Shapes.FiniteProducts
public import Mathlib.CategoryTheory.MorphismProperty.Limits
public import Mathlib.Combinatorics.Quiver.ReflQuiver
import Mathlib.CategoryTheory.Sites.LocalSite
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.NormNum.Abs
import Mathlib.Tactic.NormNum.DivMod
import Mathlib.Tactic.NormNum.OfScientific
import Mathlib.Tactic.NormNum.Pow

@[expose] public section

/-!
# Finite products of morphisms in a class stable under base change and composition

Let `C` have finite limits and let `Q` be a class of morphisms of `C` that contains the identities
and is stable under base change and composition.

* **`FinProd.pi_map_mem`**: `Q` is stable under finite products, `Q (Limits.Pi.map f)` for
  `f : ∀ i, A i ⟶ B i` with every `f i ∈ Q` and `ι` finite. The proof is induction on the finite
  type: over `Option ι`, `Limits.Pi.map f` is a base change of `f none` followed by a base change of
  `Limits.Pi.map (f ∘ some)`.
-/

noncomputable section

universe v u

open CategoryTheory CategoryTheory.Limits Opposite

namespace StableAdams.EtaleHomotopyType

namespace FinProd

variable {C : Type u} [Category.{v} C] [HasFiniteLimits C] (Q : MorphismProperty C)
  [Q.IsStableUnderBaseChange] [Q.IsStableUnderComposition] [Q.ContainsIdentities]

/-- The intermediate family: `B none` at `none`, `A (some j)` at `some j`. -/
def Amid {ι : Type} (A B : Option ι → C) : Option ι → C :=
  fun i => Option.elim i (B none) (fun j => A (some j))

/-- The Option-step factor changing only the coordinate `none`. -/
def mapNone {ι : Type} [Finite ι] {A B : Option ι → C} (f : ∀ i, A i ⟶ B i) :
    ∏ᶜ A ⟶ ∏ᶜ (Amid A B) :=
  Pi.lift fun i => match i with
    | none => Pi.π A none ≫ f none
    | some j => Pi.π A (some j)

/-- The Option-step factor changing only the coordinates `some j`. -/
def mapSome {ι : Type} [Finite ι] {A B : Option ι → C} (f : ∀ i, A i ⟶ B i) :
    ∏ᶜ (Amid A B) ⟶ ∏ᶜ B :=
  Pi.lift fun i => match i with
    | none => Pi.π (Amid A B) none
    | some j => Pi.π (Amid A B) (some j) ≫ f (some j)

/-- Restriction of a product over `Option ι` to the coordinates `some j`. -/
def restrSome {ι : Type} [Finite ι] (A : Option ι → C) : ∏ᶜ A ⟶ ∏ᶜ (fun j => A (some j)) :=
  Pi.lift fun j => Pi.π A (some j)

variable {ι : Type} [Finite ι] {A B : Option ι → C} (f : ∀ i, A i ⟶ B i)

lemma mapNone_π_none : mapNone f ≫ Pi.π (Amid A B) none = Pi.π A none ≫ f none :=
  Pi.lift_comp_π _ _

lemma mapNone_π_some (j : ι) : mapNone f ≫ Pi.π (Amid A B) (some j) = Pi.π A (some j) :=
  Pi.lift_comp_π _ _

lemma mapSome_π_none : mapSome f ≫ Pi.π B none = Pi.π (Amid A B) none :=
  Pi.lift_comp_π _ _

lemma mapSome_π_some (j : ι) :
    mapSome f ≫ Pi.π B (some j) = Pi.π (Amid A B) (some j) ≫ f (some j) :=
  Pi.lift_comp_π _ _

lemma restrSome_π (A : Option ι → C) (j : ι) : restrSome A ≫ Pi.π _ j = Pi.π A (some j) :=
  Pi.lift_comp_π _ _

lemma mapNone_mapSome : mapNone f ≫ mapSome f = Limits.Pi.map f := by
  refine Pi.hom_ext _ _ fun i => ?_
  erw [Limits.Pi.map_π, Category.assoc]
  rcases i with _ | j
  · erw [mapSome_π_none, mapNone_π_none]
  · erw [mapSome_π_some, ← Category.assoc, mapNone_π_some]
    rfl

lemma isPullback_mapNone :
    IsPullback (Pi.π A none) (mapNone f) (f none) (Pi.π (Amid A B) none) := by
  have hsq : Pi.π A none ≫ f none = mapNone f ≫ Pi.π (Amid A B) none := (mapNone_π_none f).symm
  refine IsPullback.of_isLimit (c := PullbackCone.mk _ _ hsq) (PullbackCone.IsLimit.mk hsq
    (fun s => Pi.lift fun i => match i with
      | none => s.fst
      | some j => s.snd ≫ Pi.π (Amid A B) (some j)) ?_ ?_ ?_)
  · intro s
    exact Pi.lift_comp_π _ _
  · intro s
    refine Pi.hom_ext _ _ fun i => ?_
    erw [Category.assoc]
    rcases i with _ | j
    · erw [mapNone_π_none, ← Category.assoc, Pi.lift_comp_π]
      exact s.condition
    · erw [mapNone_π_some, Pi.lift_comp_π]
      rfl
  · intro s m h₁ h₂
    refine Pi.hom_ext _ _ fun i => ?_
    erw [Pi.lift_comp_π]
    rcases i with _ | j
    · exact h₁
    · change m ≫ Pi.π A (some j) = s.snd ≫ Pi.π (Amid A B) (some j)
      erw [← h₂, Category.assoc, mapNone_π_some]
      rfl

lemma isPullback_mapSome :
    IsPullback (restrSome (Amid A B)) (mapSome f) (Limits.Pi.map fun j => f (some j))
      (restrSome B) := by
  have hsq : restrSome (Amid A B) ≫ Limits.Pi.map (fun j => f (some j)) =
      mapSome f ≫ restrSome B := by
    refine Pi.hom_ext _ _ fun j => ?_
    erw [Category.assoc, Limits.Pi.map_π, ← Category.assoc, restrSome_π, Category.assoc,
      restrSome_π, mapSome_π_some]
  refine IsPullback.of_isLimit (c := PullbackCone.mk _ _ hsq) (PullbackCone.IsLimit.mk hsq
    (fun s => Pi.lift fun i => match i with
      | none => s.snd ≫ Pi.π B none
      | some j => s.fst ≫ Pi.π _ j) ?_ ?_ ?_)
  · intro s
    refine Pi.hom_ext _ _ fun j => ?_
    erw [Category.assoc, restrSome_π, Pi.lift_comp_π]
  · intro s
    refine Pi.hom_ext _ _ fun i => ?_
    erw [Category.assoc]
    rcases i with _ | j
    · erw [mapSome_π_none, Pi.lift_comp_π]
      rfl
    · erw [mapSome_π_some, ← Category.assoc, Pi.lift_comp_π]
      have := congrArg (· ≫ Pi.π _ j) s.condition
      simp only [Category.assoc, restrSome_π] at this
      erw [Limits.Pi.map_π] at this
      exact (Category.assoc _ _ _).trans this
  · intro s m h₁ h₂
    refine Pi.hom_ext _ _ fun i => ?_
    erw [Pi.lift_comp_π]
    rcases i with _ | j
    · change m ≫ Pi.π (Amid A B) none = s.snd ≫ Pi.π B none
      erw [← h₂, Category.assoc, mapSome_π_none]
      rfl
    · change m ≫ Pi.π (Amid A B) (some j) = s.fst ≫ Pi.π _ j
      erw [← h₁, Category.assoc, restrSome_π]

omit [Q.IsStableUnderComposition] [Q.ContainsIdentities] in
include Q in
lemma pi_map_mem_of_equiv {α β : Type} [Finite α] [Finite β] (e : α ≃ β)
    (h : ∀ (A B : α → C) (f : ∀ i, A i ⟶ B i), (∀ i, Q (f i)) → Q (Limits.Pi.map f))
    (A B : β → C) (f : ∀ i, A i ⟶ B i) (hf : ∀ i, Q (f i)) : Q (Limits.Pi.map f) := by
  have h' := h (fun a => A (e a)) (fun a => B (e a)) (fun a => f (e a)) (fun a => hf (e a))
  refine (Q.arrow_mk_iso_iff ?_).1 h'
  refine Arrow.isoMk (Pi.reindex e A) (Pi.reindex e B) ?_
  apply Pi.hom_ext
  intro b
  obtain ⟨a, rfl⟩ := e.surjective b
  simp only [Arrow.mk_left, Arrow.mk_right, Arrow.mk_hom, Category.assoc, Pi.reindex_hom_π,
    Limits.Pi.map_π, Pi.reindex_hom_π_assoc]
  exact (Limits.Pi.map_π (fun a => f (e a)) a).symm

lemma pi_map_mem_aux : ∀ (ι : Type) [Finite ι], ∀ (_ : Finite ι) (A B : ι → C)
    (f : ∀ i, A i ⟶ B i), (∀ i, Q (f i)) → Q (Limits.Pi.map f) := by
  intro ι hι
  induction ι using Finite.induction_empty_option with
  | of_equiv e ih =>
    intro hβ A B f hf
    have : Finite _ := Finite.of_equiv _ e.symm
    exact pi_map_mem_of_equiv Q e (fun A B f hf => ih this A B f hf) A B f hf
  | h_empty =>
    intro _ A B f _
    have : IsIso (Limits.Pi.map f) := ⟨⟨Pi.lift (f := A) fun i => i.elim, by ext i; exact i.elim,
      by ext i; exact i.elim⟩⟩
    exact Q.of_isIso _
  | h_option ih =>
    intro _ A B f hf
    rw [← mapNone_mapSome]
    refine Q.comp_mem _ _ ?_ ?_
    · exact MorphismProperty.of_isPullback (isPullback_mapNone f) (hf none)
    · exact MorphismProperty.of_isPullback (isPullback_mapSome f)
        (ih inferInstance _ _ _ fun j => hf (some j))

/-- **`Q` is stable under finite products of morphisms.** -/
theorem pi_map_mem (ι : Type) [Finite ι] (A B : ι → C) (f : ∀ i, A i ⟶ B i)
    (hf : ∀ i, Q (f i)) : Q (Limits.Pi.map f) :=
  pi_map_mem_aux Q ι inferInstance A B f hf

end FinProd

end StableAdams.EtaleHomotopyType
