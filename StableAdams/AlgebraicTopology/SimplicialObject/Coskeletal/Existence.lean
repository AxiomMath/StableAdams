module

public import Mathlib.AlgebraicTopology.SimplicialObject.Basic
public import Mathlib.CategoryTheory.IsConnected
import Mathlib.AlgebraicTopology.SimplexCategory.Truncated
import Mathlib.Basic.Finite.Sigma
import Mathlib.CategoryTheory.Limits.Constructions.FiniteProductsOfBinaryProducts
import Mathlib.Tactic.TypeStar

/- Adapted from the Stacks Project Lean formalization (AxiomMath/stacks-project, revision
   cb8adde2807a287278af6fc53e566f57d64789a2). -/

/-!
# Existence of coskeleta

The existence of coskeleta without assuming all finite limits: products of pairs of objects
suffice at level `0`, and finite connected limits at every level `k ≥ 1`. A preliminary lemma
restricts pointwise right Kan extensions along a fully faithful functor.
-/

/-!
## Restricting pointwise right Kan extensions

If `L₂` is fully faithful, the restriction along `L₂` of a pointwise right Kan extension of `G`
along `L₁ ⋙ L₂` is a pointwise right Kan extension of `G` along `L₁`
(`CategoryTheory.SimplicialObject.Truncated.restrictIsPointwiseRightKanExtensionAt`).
-/

section

open CategoryTheory Opposite Limits

universe v u

namespace CategoryTheory.SimplicialObject.Truncated

section Helpers

section KanExtension

variable {J₁ J₂ J₃ K : Type*} [Category J₁] [Category J₂] [Category J₃] [Category K]

variable {L₁ : J₁ ⥤ J₂} {L₂ : J₂ ⥤ J₃} {G : J₁ ⥤ K} {G₁ : J₂ ⥤ K} {G₂ : J₃ ⥤ K}

/-- If `L₂` is fully faithful, the restriction `L₂ ⋙ E.left` of a pointwise right Kan extension of
`G` along `L₁ ⋙ L₂` is a pointwise right Kan extension of `G` along `L₁`. -/
public noncomputable def restrictIsPointwiseRightKanExtensionAt [L₂.Full] [L₂.Faithful]
    (E : Functor.RightExtension (L₁ ⋙ L₂) G) (Y : J₂)
    (hE : E.IsPointwiseRightKanExtensionAt (L₂.obj Y)) :
    (Functor.RightExtension.mk (L := L₁) (F := G) (L₂ ⋙ E.left)
      E.hom).IsPointwiseRightKanExtensionAt Y := by
  refine IsLimit.ofIsoLimit (hE.whiskerEquivalence
    (StructuredArrow.post Y L₁ L₂).asEquivalence) (Cone.ext (Iso.refl _) ?_)
  intro j
  simp [Functor.asEquivalence, StructuredArrow.post]

end KanExtension

end Helpers

variable {C : Type u} [Category.{v} C]

end CategoryTheory.SimplicialObject.Truncated

end

/-!
## Coskeleta exist without all finite limits

Let `C` be a category and `k : ℕ`. The coskeleton functor `cosk_k`, right adjoint to
`sk_k : Simp(C) ⥤ Simp_k(C)`, exists as soon as `C` has finite limits ([Stacks, Tag 0183]), because
`(cosk_k U)_n` is then the limit of `U` over the finite category `((Δ/⦋n⦌)_{≤k})ᵒᵖ`. Finite limits
are more than is needed, and less suffices, level by level:

* for `k = 0` the categories `(Δ/⦋n⦌)_{≤0}` are discrete on the `n + 1` vertices of `⦋n⦌`, so
  `(cosk_0 U)_n` is the product of `n + 1` copies of `U_0` and products of pairs of objects are
  enough ([Stacks, Example 0182]);
* for `k ≥ 1` the categories `(Δ/⦋n⦌)_{≤k}` are connected — any `α : ⦋j⦌ → ⦋n⦌` receives a vertex
  `⦋0⦌ → ⦋n⦌`, and the two vertices of an edge `⦋1⦌ → ⦋n⦌` both map to it, so any two vertices are
  joined, the edge being an object because `k ≥ 1` — so finite connected limits are enough. For
  `n ≤ k` nothing at all is needed, the identity of `⦋n⦌` being a final object
  ([Stacks, Lemma 0184], and hence [Stacks, Lemma 0185]).

### Main results

* `hasPointwiseRightKanExtension_of_hasBinaryProducts_or_hasFiniteConnectedLimits`, in the
  namespace `CategoryTheory.SimplicialObject.Truncated`: if `C` has products of pairs then every
  `0`-truncated simplicial object of `C` admits a pointwise right Kan extension along
  `(Δ_{≤0} ⊆ Δ)ᵒᵖ`, and if `C` has finite connected limits then, for every `k ≥ 1`, so does every
  `k`-truncated simplicial object.

### References

* [Stacks, Remark 09VS](https://stacks.math.columbia.edu/tag/09VS)
* [Stacks, Lemma 0183](https://stacks.math.columbia.edu/tag/0183)
* [Stacks, Example 0182](https://stacks.math.columbia.edu/tag/0182)
* [Stacks, Lemma 0184](https://stacks.math.columbia.edu/tag/0184)
-/

section

open CategoryTheory Opposite Limits

universe w w' v u

namespace CategoryTheory.SimplicialObject.Truncated

section Helpers

open Simplicial

section Discrete

variable {C : Type u} [Category.{v} C]

/-- If `A` is a discrete category then so is `StructuredArrow Y L`, for every `L : A ⥤ T` and every
`Y : T`. -/
private theorem isDiscrete_structuredArrow {A : Type*} [Category A] {T : Type*} [Category T]
    [IsDiscrete A] (L : A ⥤ T) (Y : T) : IsDiscrete (StructuredArrow Y L) where
  subsingleton X X' := ⟨fun f g => StructuredArrow.ext f g (Subsingleton.elim _ _)⟩
  eq_of_hom {X X'} f := by
    have hr : X.right = X'.right := obj_ext_of_isDiscrete f.right
    refine StructuredArrow.obj_ext _ _ hr ?_
    rw [Subsingleton.elim (eqToHom hr) f.right]
    exact StructuredArrow.w f

/-- A discrete category is equivalent to the discrete category on its objects. -/
private def equivalenceDiscrete (J : Type w) [Category.{w'} J] [IsDiscrete J] : J ≌ Discrete J where
  functor :=
    { obj := Discrete.mk
      map := fun f => Discrete.eqToHom (obj_ext_of_isDiscrete f)
      map_id := fun _ => Subsingleton.elim _ _
      map_comp := fun _ _ => Subsingleton.elim _ _ }
  inverse := Discrete.functor id
  unitIso := NatIso.ofComponents (fun _ => Iso.refl _) (fun _ => Subsingleton.elim _ _)
  counitIso := NatIso.ofComponents (fun _ => Iso.refl _) (fun _ => Subsingleton.elim _ _)
  functor_unitIso_comp := fun _ => Subsingleton.elim _ _

/-- Products of nonempty finite families of objects exist as soon as products of pairs do. -/
private theorem hasProduct_fin_succ [HasBinaryProducts C] (n : ℕ) :
    ∀ f : Fin (n + 1) → C, HasProduct f := by
  induction n with
  | zero =>
    have : Subsingleton (Fin (0 + 1)) := inferInstanceAs (Subsingleton (Fin 1))
    exact fun _ => inferInstance
  | succ n ih =>
    intro f
    have := ih (fun i => f i.succ)
    exact HasLimit.mk ⟨_, extendFanIsLimit f (limit.isLimit _) (limit.isLimit _)⟩

/-- A category with products of pairs of objects has limits of every shape that is finite, nonempty
and discrete. -/
private theorem hasLimitsOfShape_of_isDiscrete (J : Type w) [Category.{w'} J] [Finite J]
    [Nonempty J] [IsDiscrete J] [HasBinaryProducts C] : HasLimitsOfShape J C := by
  obtain ⟨m, ⟨e⟩⟩ := Finite.exists_equiv_fin J
  obtain _ | m := m
  · exact (e (Classical.arbitrary J)).elim0
  have : HasProductsOfShape (Fin (m + 1)) C := ⟨fun K => by
    rw [← hasLimit_iff_of_iso (Discrete.natIso (F := Discrete.functor fun i => K.obj ⟨i⟩)
      (G := K) fun ⟨_⟩ => Iso.refl _)]
    exact hasProduct_fin_succ m _⟩
  have : HasProductsOfShape J C := hasLimitsOfShape_of_equivalence (Discrete.equivalence e.symm)
  exact hasLimitsOfShape_of_equivalence (equivalenceDiscrete J).symm

end Discrete

section Finiteness

/-- A morphism of an opposite category is a morphism of the category, so opposite hom types inherit
finiteness. -/
public theorem finite_hom_op {C : Type*} [Category C] (a b : Cᵒᵖ)
    [Finite (b.unop ⟶ a.unop)] : Finite (a ⟶ b) :=
  .of_equiv _ (opEquiv a b).symm

/-- A morphism of a full subcategory is a morphism of the category, so hom types of a full
subcategory inherit finiteness. -/
public theorem finite_hom_fullSubcategory {C : Type*} [Category C] {P : ObjectProperty C}
    (a b : P.FullSubcategory) [Finite (a.obj ⟶ b.obj)] : Finite (a ⟶ b) :=
  .of_injective (fun f => f.hom) fun _ _ h => InducedCategory.hom_ext h

/-- If `A` is finite and each `Y ⟶ L.obj X` is finite, then the structured arrow category
`StructuredArrow Y L` has finitely many objects: an object is a pair consisting of an object `X` of
`A` and a morphism `Y ⟶ L.obj X`. -/
private theorem finite_structuredArrow {A : Type*} [Category A] {T : Type*} [Category T]
    (L : A ⥤ T) (Y : T) [Finite A] [∀ X : A, Finite (Y ⟶ L.obj X)] :
    Finite (StructuredArrow Y L) := by
  refine Finite.of_injective (fun f => (⟨f.right, f.hom⟩ : (X : A) × (Y ⟶ L.obj X))) ?_
  rintro ⟨l₁, r₁, w₁⟩ ⟨l₂, r₂, w₂⟩ h
  obtain ⟨rfl, h'⟩ := Sigma.mk.inj_iff.mp h
  obtain rfl := eq_of_heq h'
  cases l₁
  cases l₂
  rfl

/-- A morphism of `StructuredArrow Y L` is determined by its component in `A`, so the hom types of
`StructuredArrow Y L` inherit finiteness from those of `A`. -/
private theorem finite_hom_structuredArrow {A : Type*} [Category A] {T : Type*} [Category T]
    (L : A ⥤ T) (Y : T) (X X' : StructuredArrow Y L) [Finite (X.right ⟶ X'.right)] :
    Finite (X ⟶ X') :=
  .of_injective CommaMorphism.right fun _ _ h => StructuredArrow.hom_ext _ _ h

/-- There are only finitely many `k`-truncated simplices, since `⦋j⦌ ↦ j` is injective on them with
values in `{0, …, k}`. -/
public theorem finite_truncated (k : ℕ) : Finite (SimplexCategory.Truncated k) :=
  .of_injective (fun X => (⟨X.obj.len, Nat.lt_succ_of_le X.2⟩ : Fin (k + 1)))
    fun X Y h => by
      obtain ⟨⟨x⟩, hx⟩ := X
      obtain ⟨⟨y⟩, hy⟩ := Y
      simp_all

/-- The shape `(Δ/⦋n⦌)_{≤k}ᵒᵖ = StructuredArrow Y (Δ_{≤k} ⊆ Δ)ᵒᵖ` of the limit formula of
[Stacks, Lemma 0183] is a finite category: its objects are the morphisms `⦋j⦌ ⟶ ⦋n⦌` with `j ≤ k`,
of which there are finitely many, and a morphism between two of them is a morphism of simplices. -/
@[instance_reducible]
private noncomputable def finCategoryStructuredArrow (k : ℕ) (Y : SimplexCategoryᵒᵖ) :
    FinCategory (StructuredArrow Y (SimplexCategory.Truncated.inclusion k).op) :=
  have := finite_truncated k
  have : Finite (SimplexCategory.Truncated k)ᵒᵖ := .of_equiv _ equivToOpposite
  have : ∀ X : (SimplexCategory.Truncated k)ᵒᵖ,
      Finite (Y ⟶ (SimplexCategory.Truncated.inclusion k).op.obj X) := fun _ => finite_hom_op _ _
  have : ∀ a b : (SimplexCategory.Truncated k)ᵒᵖ, Finite (a ⟶ b) := fun a b =>
    have := finite_hom_fullSubcategory b.unop a.unop
    finite_hom_op a b
  { fintypeObj := @Fintype.ofFinite _ (finite_structuredArrow _ Y)
    fintypeHom := fun X X' => @Fintype.ofFinite _ (finite_hom_structuredArrow _ Y X X') }

/-- Every vertex of `⦋n⦌` is an object of `(Δ/⦋n⦌)_{≤k}`, so that category is nonempty. -/
private theorem nonempty_structuredArrow (k : ℕ) (Y : SimplexCategoryᵒᵖ) :
    Nonempty (StructuredArrow Y (SimplexCategory.Truncated.inclusion k).op) :=
  ⟨StructuredArrow.mk (Y := op (⟨⦋0⦌, by simp⟩ : SimplexCategory.Truncated k))
    (SimplexCategory.const ⦋0⦌ Y.unop 0).op⟩

end Finiteness

section Zero

/-- The only `0`-truncated simplex is `⦋0⦌`. -/
private theorem obj_eq_zero (X : SimplexCategory.Truncated 0) : X.obj = ⦋0⦌ := by
  rw [← SimplexCategory.mk_len X.obj, Nat.le_zero.mp X.2]

/-- `Δ_{≤0}` is the terminal category, hence discrete: `⦋0⦌` is its only object, and a morphism of
`Δ` with target `⦋0⦌` is unique. -/
private theorem isDiscrete_truncated_zero : IsDiscrete (SimplexCategory.Truncated 0) := by
  have : Subsingleton (SimplexCategory.Truncated 0) :=
    ⟨fun a b => ObjectProperty.FullSubcategory.ext (by rw [obj_eq_zero a, obj_eq_zero b])⟩
  have : Quiver.IsThin (SimplexCategory.Truncated 0) := fun a b => by
    obtain ⟨b, hb⟩ := b
    obtain rfl : b = ⦋0⦌ := obj_eq_zero ⟨b, hb⟩
    exact ⟨fun f g => InducedCategory.hom_ext (Subsingleton.elim _ _)⟩
  infer_instance

end Zero

variable {C : Type u} [Category.{v} C]

/-- For every `⦋n⦌` the shape `(Δ/⦋n⦌)_{≤0}ᵒᵖ` of the limit formula of [Stacks, Lemma 0183] is
finite, nonempty and discrete — discrete because `Δ_{≤0}` is the terminal category — so a category
with products of pairs of objects has the limits of that shape ([Stacks, Example 0182]). -/
private theorem hasLimitsOfShape_structuredArrow_inclusion_zero [HasBinaryProducts C]
    (Y : SimplexCategoryᵒᵖ) :
    HasLimitsOfShape (StructuredArrow Y (SimplexCategory.Truncated.inclusion 0).op) C :=
  have := finCategoryStructuredArrow 0 Y
  have := nonempty_structuredArrow 0 Y
  have := isDiscrete_truncated_zero
  have := isDiscrete_structuredArrow (SimplexCategory.Truncated.inclusion 0).op Y
  hasLimitsOfShape_of_isDiscrete _

/-- For every `⦋n⦌` the shape `(Δ/⦋n⦌)_{≤k}ᵒᵖ` of the limit formula of [Stacks, Lemma 0183] is a
finite category, and it is connected because `Δ_{≤k} ⊆ Δ` is initial for `k ≥ 1`. -/
private theorem hasLimitsOfShape_structuredArrow_inclusion
    (H : ∀ (J : Type) [SmallCategory J] [FinCategory J] [IsConnected J], HasLimitsOfShape J C)
    (k : ℕ) [NeZero k] (Y : SimplexCategoryᵒᵖ) :
    HasLimitsOfShape (StructuredArrow Y (SimplexCategory.Truncated.inclusion k).op) C :=
  have := finCategoryStructuredArrow k Y
  have : IsConnected (StructuredArrow Y (SimplexCategory.Truncated.inclusion k).op) :=
    Functor.Final.out Y
  H _

end Helpers

variable {C : Type u} [Category.{v} C]

/-- **Stacks 09VS**.
Let `C` be a category.

* If `C` has products of pairs of objects, then every `0`-truncated simplicial object `F` of `C`
  admits a pointwise right Kan extension along `(Δ_{≤0} ⊆ Δ)ᵒᵖ`; equivalently `cosk_0` exists, as
  the right adjoint `Truncated.cosk 0` of `sk_0` ([Stacks, Example 0182]).
* If `C` has finite connected limits, then for every `k ≥ 1` every `k`-truncated simplicial object
  `F` of `C` admits a pointwise right Kan extension along `(Δ_{≤k} ⊆ Δ)ᵒᵖ`; equivalently `cosk_k`
  exists. -/
@[stacks 09VS "the two items of the remark, as the two conjuncts; \"cosk_k exists\" is spelled \
  as the existence of the pointwise right Kan extensions along `(Δ_{≤k} ⊆ Δ)ᵒᵖ` that define \
  `Truncated.cosk k`, and each hypothesis is an antecedent of its own item so that item (1) \
  stays a claim about categories with products of pairs alone"]
public theorem hasPointwiseRightKanExtension_of_hasBinaryProducts_or_hasFiniteConnectedLimits :
    (HasBinaryProducts C → ∀ F : SimplicialObject.Truncated C 0,
        (SimplexCategory.Truncated.inclusion 0).op.HasPointwiseRightKanExtension F) ∧
      ((∀ (J : Type) [SmallCategory J] [FinCategory J] [IsConnected J], HasLimitsOfShape J C) →
        ∀ (k : ℕ), 0 < k → ∀ F : SimplicialObject.Truncated C k,
          (SimplexCategory.Truncated.inclusion k).op.HasPointwiseRightKanExtension F) := by
  refine ⟨fun _ F Y => ?_, fun H k hk F Y => ?_⟩
  · have := hasLimitsOfShape_structuredArrow_inclusion_zero (C := C) Y
    infer_instance
  · have : NeZero k := ⟨hk.ne'⟩
    have := hasLimitsOfShape_structuredArrow_inclusion H k Y
    infer_instance

/-- **Stacks 0183**.
If `C` has finite limits, every truncated simplicial object has the pointwise right Kan extension
along `( Δ_{≤ k} ⊆ Δ )ᵒᵖ` which defines its `k`-coskeleton. Pointwiseness says that its value
at `[n]` is the limit over the finite structured-arrow category
`((Δ/[n])_{≤ k})ᵒᵖ`, and functoriality supplies the maps induced by `[n] → [n']`. -/
@[stacks 0183 "existence and the displayed limit formula; the formula is the defining universal \
  property of `HasPointwiseRightKanExtension` at each simplex"]
public theorem hasPointwiseRightKanExtension_of_hasFiniteLimits [HasFiniteLimits C]
    (k : ℕ) (F : SimplicialObject.Truncated C k) :
    (SimplexCategory.Truncated.inclusion k).op.HasPointwiseRightKanExtension F := by
  obtain rfl | k := k
  · exact hasPointwiseRightKanExtension_of_hasBinaryProducts_or_hasFiniteConnectedLimits.1
      (by infer_instance) F
  · exact hasPointwiseRightKanExtension_of_hasBinaryProducts_or_hasFiniteConnectedLimits.2
      (fun _ _ _ _ ↦ inferInstance) (k + 1) (Nat.zero_lt_succ k) F

end CategoryTheory.SimplicialObject.Truncated

end
