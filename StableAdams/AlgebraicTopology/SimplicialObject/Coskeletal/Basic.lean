module

public import Mathlib.AlgebraicTopology.SimplicialObject.Basic
public import StableAdams.AlgebraicTopology.SimplicialObject.Coskeletal.Existence
import Mathlib.AlgebraicTopology.SimplicialObject.Coskeletal
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar

/- Adapted from the Stacks Project Lean formalization (AxiomMath/stacks-project, revision
   cb8adde2807a287278af6fc53e566f57d64789a2). -/

/-!
# Coskeleton functors

The coskeleton functors `cosk_n`, right adjoint to truncation: the `0`-coskeleton, the
compatibility of coskeleta of different levels, preservation of limits, and the truncated slice
categories.
-/

/-!
## Coskeleton functors

Let `C` be a category. Restriction along the inclusion `Δ_{≤ n} ⊆ Δ` is the skeleton functor
`sk_n : Simp(C) ⥤ Simp_n(C)`, `CategoryTheory.SimplicialObject.truncation n`, and its right
adjoint — right Kan extension along `(Δ_{≤ n})ᵒᵖ ⥤ Δᵒᵖ` — is the `n`-th *coskeleton* functor
`cosk_n`, `CategoryTheory.SimplicialObject.Truncated.cosk n`, with adjunction
`CategoryTheory.SimplicialObject.coskAdj n`.

At level `0` a truncated simplicial object is just an object `X` of `C`, and `cosk₀ X` is the
self-product simplicial object `n ↦ X^{n + 1}`, a nondecreasing map acting on coordinates by
reindexing: a morphism into it is determined by, and determines, a single morphism out of the
object of `0`-simplices of the source.

Being a right adjoint, `cosk_n` preserves all limits that exist; in particular it commutes with
fibre products. Coskeleta of different levels are compatible: for `n ≤ m` the further truncation
`Simp_m(C) ⥤ Simp_n(C)` is left adjoint to `sk_m cosk_n`, every `cosk_n U` is `m`-coskeletal,
and an `n`-coskeletal simplicial object is `m`-coskeletal.

### Main results

* `CategoryTheory.SimplicialObject.bijective_app_zero_comp_π`: the `0`-coskeleton of an object
  `X` is the self-product simplicial object `n ↦ X^{n + 1}`.

* `CategoryTheory.SimplicialObject.nonempty_truncCoskAdj_and_isIso_coskAdj_unit_app`: for
  `n ≤ m`, the further truncation `Simp_m(C) ⥤ Simp_n(C)` has right adjoint `sk_m cosk_n`, every
  `cosk_n U` is `m`-coskeletal, and an `n`-coskeletal object is `m`-coskeletal.
* `CategoryTheory.SimplicialObject.Truncated.cosk.preservesLimitsOfSize`: `cosk_n` preserves
  limits of every shape and size.

### References

* [Stacks, Tag 0182](https://stacks.math.columbia.edu/tag/0182)

* [Stacks, Tag 018B](https://stacks.math.columbia.edu/tag/018B)
* [Stacks, Tag 018D](https://stacks.math.columbia.edu/tag/018D)
-/

section

universe w w' v u v₁ u₁ v₂ u₂

namespace CategoryTheory.SimplicialObject

open Opposite Simplicial Limits

variable {C : Type u} [Category.{v} C]

/-- The components of the fan `Limits.Fan.mk P p` are the given morphisms `p`. -/
private lemma fan_mk_π_app {β : Type w} {f : β → C} (P : C) (p : ∀ b, P ⟶ f b)
    (j : Discrete β) : (Fan.mk P p).π.app j = p j.as :=
  rfl

section SelfProduct

variable {X : C} {U : SimplicialObject C}
  {π : ∀ n : ℕ, Fin (n + 1) → (U.obj (op ⦋n⦌) ⟶ X)}

/-- The `i`-th projection of `U_n` is the `i`-th vertex map followed by the projection of `U_0`;
the case of the coordinate formula `hπ` at the vertex maps `i : ⦋0⦌ ⟶ ⦋n⦌`. -/
private lemma map_const_op_comp_π_zero
    (hπ : ∀ {n m : ℕ} (φ : ⦋n⦌ ⟶ ⦋m⦌) (i : Fin (n + 1)),
      U.map φ.op ≫ π n i = π m (φ.toOrderHom i))
    (n : ℕ) (i : Fin (n + 1)) :
    U.map (SimplexCategory.const ⦋0⦌ ⦋n⦌ i).op ≫ π 0 0 = π n i :=
  hπ _ 0

/-- A morphism `V ⟶ U` into the self-product simplicial object of `X` is determined by the
composite of its degree-`0` component with the projection `π 0 0`. -/
private lemma injective_app_zero_comp_π
    (hU : ∀ n : ℕ, IsLimit (Fan.mk (U.obj (op ⦋n⦌)) (π n)))
    (hπ : ∀ {n m : ℕ} (φ : ⦋n⦌ ⟶ ⦋m⦌) (i : Fin (n + 1)),
      U.map φ.op ≫ π n i = π m (φ.toOrderHom i))
    (V : SimplicialObject C) :
    Function.Injective (fun f : V ⟶ U => f.app (op ⦋0⦌) ≫ π 0 0) := by
  intro f g h
  have h' : f.app (op ⦋0⦌) ≫ π 0 0 = g.app (op ⦋0⦌) ≫ π 0 0 := h
  ext n
  obtain ⟨⟨k⟩⟩ := n
  refine (hU k).hom_ext fun j => ?_
  have hf := f.naturality (SimplexCategory.const ⦋0⦌ ⦋k⦌ j.as).op
  have hg := g.naturality (SimplexCategory.const ⦋0⦌ ⦋k⦌ j.as).op
  rw [fan_mk_π_app, ← map_const_op_comp_π_zero hπ k j.as, ← Category.assoc, ← Category.assoc,
    ← hf, ← hg, Category.assoc, Category.assoc, h']

/-- Every morphism `g : V_0 ⟶ X` comes from a morphism `V ⟶ U` into the self-product simplicial
object of `X`, namely from the one whose coordinates are the composites `V(i) ≫ g` of `g` with
the vertex maps. -/
private lemma surjective_app_zero_comp_π
    (hU : ∀ n : ℕ, IsLimit (Fan.mk (U.obj (op ⦋n⦌)) (π n)))
    (hπ : ∀ {n m : ℕ} (φ : ⦋n⦌ ⟶ ⦋m⦌) (i : Fin (n + 1)),
      U.map φ.op ≫ π n i = π m (φ.toOrderHom i))
    (V : SimplicialObject C) :
    Function.Surjective (fun f : V ⟶ U => f.app (op ⦋0⦌) ≫ π 0 0) := by
  intro g
  refine ⟨⟨fun n => (hU n.unop.len).lift (Fan.mk _ (fun i =>
      V.map (SimplexCategory.const ⦋0⦌ ⦋n.unop.len⦌ i).op ≫ g)), ?_⟩, ?_⟩
  · intro n m ψ
    obtain ⟨⟨a⟩⟩ := n; obtain ⟨⟨b⟩⟩ := m
    refine (hU b).hom_ext fun j => ?_
    have h1 : U.map ψ ≫ π b j.as = π a (ψ.unop.toOrderHom j.as) := hπ ψ.unop j.as
    rw [fan_mk_π_app, Category.assoc, Category.assoc, h1, ← fan_mk_π_app _ (π b) j,
      ← fan_mk_π_app _ (π a) (Discrete.mk (ψ.unop.toOrderHom j.as)), IsLimit.fac, IsLimit.fac,
      fan_mk_π_app, fan_mk_π_app, ← Category.assoc, ← V.map_comp, ← Quiver.Hom.op_unop ψ,
      ← op_comp, SimplexCategory.const_comp, Quiver.Hom.unop_op]
  · have h0 : SimplexCategory.const ⦋0⦌ ⦋0⦌ 0 = 𝟙 ⦋0⦌ := by ext x : 3; simp [Fin.eq_zero]
    dsimp only
    rw [← fan_mk_π_app _ (π 0) (Discrete.mk 0), IsLimit.fac, fan_mk_π_app, h0, op_id, V.map_id,
      Category.id_comp]

end SelfProduct

/-- **Stacks 0182**.
The `0`-coskeleton of an object `X` is the simplicial object `n ↦ X^{n + 1}`. Let `U` be a
simplicial object of `C` whose term `U_n` is the product of `n + 1` copies of `X`, with projections
`π n i : U_n ⟶ X` indexed by the vertices `i` of `⦋n⦌` (`hU`), the simplicial structure maps acting
on coordinates by `(x_0, …, x_m) ↦ (x_{φ(0)}, …, x_{φ(n)})` (`hπ`). Then for every simplicial
object `V` of `C`, a morphism `V ⟶ U` is determined by and determines a single morphism `V_0 ⟶ X`,
namely the composite of its degree-`0` component with the projection `π 0 0`. In other words
`Mor(V, U) = Mor(V_0, X)`, so that `U` is the coskeleton `cosk₀(X)`. -/
@[stacks 0182 "the self-product simplicial object is stated abstractly, by product cones on \
  the terms of an arbitrary `U`, rather than by choosing a model of `X ^ (n + 1)`; the \
  hom-set formula is reduced, as in the source, to `Mor(V, U) = Mor(V₀, X)`"]
public theorem bijective_app_zero_comp_π {X : C} {U : SimplicialObject C}
    (π : ∀ n : ℕ, Fin (n + 1) → (U.obj (op ⦋n⦌) ⟶ X))
    (hU : ∀ n : ℕ, IsLimit (Fan.mk (U.obj (op ⦋n⦌)) (π n)))
    (hπ : ∀ {n m : ℕ} (φ : ⦋n⦌ ⟶ ⦋m⦌) (i : Fin (n + 1)),
      U.map φ.op ≫ π n i = π m (φ.toOrderHom i))
    (V : SimplicialObject C) :
    Function.Bijective (fun f : V ⟶ U => f.app (op ⦋0⦌) ≫ π 0 0) :=
  ⟨injective_app_zero_comp_π hU hπ V, surjective_app_zero_comp_π hU hπ V⟩

end CategoryTheory.SimplicialObject

namespace CategoryTheory.SimplicialObject.Truncated

open Opposite Simplicial Limits
open scoped SimplexCategory.Truncated CategoryTheory.SimplicialObject.Truncated

variable {C : Type u} [Category.{v} C] {n : ℕ}

section OneStepExtension

/-- The truncated slice category `(Δ/⦋n + 2⦌)_{≤ n + 1}`. -/
private abbrev slice (n : ℕ) := StructuredArrow (op (⦋n + 2⦌ : SimplexCategory))
    (SimplexCategory.Truncated.inclusion (n + 1)).op

/-- The diagram over the truncated slice category defined by `U`. -/
private abbrev diagram (U : SimplicialObject.Truncated C (n + 1)) : slice n ⥤ C :=
  StructuredArrow.proj _ _ ⋙ U

end OneStepExtension

end CategoryTheory.SimplicialObject.Truncated

namespace CategoryTheory.SimplicialObject

open Limits _root_.CategoryTheory.Functor

section KanExtension

variable {A B D H : Type*} [Category A] [Category B] [Category D] [Category H]

/-- A right extension whose universal property holds as a bijection of hom-sets is a right Kan
extension. -/
private lemma isRightKanExtension_of_bijective {L : A ⥤ D} {F : A ⥤ H} (F' : D ⥤ H)
    (α : L ⋙ F' ⟶ F)
    (hα : ∀ G : D ⥤ H, Function.Bijective (fun φ : G ⟶ F' ↦ whiskerLeft L φ ≫ α)) :
    F'.IsRightKanExtension α where
  nonempty_isUniversal := ⟨IsTerminal.ofUniqueHom
    (fun E ↦ CostructuredArrow.homMk ((Equiv.ofBijective _ (hα E.left)).symm E.hom)
      ((Equiv.ofBijective _ (hα E.left)).apply_symm_apply E.hom))
    fun E φ ↦ CostructuredArrow.hom_ext _ _ <| (hα E.left).injective <|
      (CostructuredArrow.w φ).trans
        ((Equiv.ofBijective _ (hα E.left)).apply_symm_apply E.hom).symm⟩

/-- If `L₂` is fully faithful and `X` is a pointwise right Kan extension of `F` along `L₁ ⋙ L₂`,
then `L₂ ⋙ X` is a right Kan extension of `F` along `L₁`, with the same structure map. -/
private lemma isRightKanExtension_restrict_of_comp (L₁ : A ⥤ B) (L₂ : B ⥤ D) [L₂.Full]
    [L₂.Faithful] {F : A ⥤ H} (X : D ⥤ H) (α : (L₁ ⋙ L₂) ⋙ X ⟶ F)
    [(L₁ ⋙ L₂).HasPointwiseRightKanExtension F] [X.IsRightKanExtension α] :
    (L₂ ⋙ X).IsRightKanExtension (L := L₁) α :=
  Functor.RightExtension.IsPointwiseRightKanExtension.isRightKanExtension
    (E := Functor.RightExtension.mk (L := L₁) (L₂ ⋙ X) α) fun Y ↦
      Truncated.restrictIsPointwiseRightKanExtensionAt (Functor.RightExtension.mk X α) Y
        (Functor.isPointwiseRightKanExtensionOfIsRightKanExtension X α _)

/-- Right Kan extensions compose: if `L₂` is fully faithful and `X` is a pointwise right Kan
extension of `F` along `L₁ ⋙ L₂`, then `X` is a right Kan extension of `L₂ ⋙ X` along `L₂`, via
the identity. -/
private lemma isRightKanExtension_id_of_comp (L₁ : A ⥤ B) (L₂ : B ⥤ D) [L₂.Full] [L₂.Faithful]
    {F : A ⥤ H} (X : D ⥤ H) (α : (L₁ ⋙ L₂) ⋙ X ⟶ F)
    [(L₁ ⋙ L₂).HasPointwiseRightKanExtension F] [X.IsRightKanExtension α] :
    X.IsRightKanExtension (𝟙 (L₂ ⋙ X)) := by
  have := isRightKanExtension_restrict_of_comp L₁ L₂ X α
  refine isRightKanExtension_of_bijective _ _ fun G ↦ ?_
  have key : (fun φ : G ⟶ X ↦ whiskerLeft L₂ φ ≫ 𝟙 (L₂ ⋙ X)) =
      (Functor.homEquivOfIsRightKanExtension X α G).trans
        (Functor.homEquivOfIsRightKanExtension (L := L₁) (L₂ ⋙ X) α (L₂ ⋙ G)).symm := by
    funext φ
    simp only [Equiv.trans_apply]
    refine (Equiv.eq_symm_apply _).mpr ?_
    ext a
    simp
  rw [key]
  exact Equiv.bijective _

/-- Precomposition with `L` is left adjoint to any functor `R` equipped with a natural
transformation `ε` exhibiting each `R.obj F` as a right Kan extension of `F` along `L`. This is
`Functor.ranAdjunction` for a chosen right Kan extension functor rather than for `L.ran`. -/
private noncomputable def adjunctionOfIsRightKanExtension (L : A ⥤ B) (R : (A ⥤ H) ⥤ (B ⥤ H))
    (ε : R ⋙ (whiskeringLeft A B H).obj L ⟶ 𝟭 _)
    (hR : ∀ F, (R.obj F).IsRightKanExtension (ε.app F)) :
    (whiskeringLeft A B H).obj L ⊣ R :=
  Adjunction.mkOfHomEquiv
    { homEquiv := fun G F ↦
        have := hR F
        (Functor.homEquivOfIsRightKanExtension (α := ε.app F) _ G).symm
      homEquiv_naturality_right := fun {G F₁ F₂} β f ↦ by
        have := hR F₁
        have := hR F₂
        refine Functor.hom_ext_of_isRightKanExtension _ (ε.app F₂) _ _ ?_
        ext X
        dsimp [Functor.homEquivOfIsRightKanExtension]
        rw [Functor.liftOfIsRightKanExtension_fac_app, NatTrans.comp_app, Category.assoc]
        have h := congr_app (ε.naturality f) X
        dsimp at h ⊢
        rw [h, Functor.liftOfIsRightKanExtension_fac_app_assoc]
      homEquiv_naturality_left_symm := fun {G₁ G₂ F} β f ↦ by
        have := hR F
        dsimp [Functor.homEquivOfIsRightKanExtension]
        rw [Category.assoc] }

end KanExtension

variable {C : Type u} [Category.{v} C]

section TwoLevels

variable {n m : ℕ} (h : n ≤ m)
  [∀ F : (SimplexCategory.Truncated n)ᵒᵖ ⥤ C,
    (SimplexCategory.Truncated.inclusion n).op.HasPointwiseRightKanExtension F]

/-- The inclusion `(Δ_{≤n} ⊆ Δ)ᵒᵖ` is the composite of `(Δ_{≤n} ⊆ Δ_{≤m})ᵒᵖ` and `(Δ_{≤m} ⊆ Δ)ᵒᵖ`,
so the coskeleton hypothesis at level `n` provides pointwise right Kan extensions along that
composite. -/
private lemma hasPointwiseRightKanExtension_op_incl_comp
    (F : (SimplexCategory.Truncated n)ᵒᵖ ⥤ C) :
    ((SimplexCategory.Truncated.incl n m h).op ⋙
      (SimplexCategory.Truncated.inclusion m).op).HasPointwiseRightKanExtension F :=
  inferInstanceAs ((SimplexCategory.Truncated.inclusion n).op.HasPointwiseRightKanExtension F)

include h in
/-- A simplicial object which is a right Kan extension of an `n`-truncated object along
`(Δ_{≤n} ⊆ Δ)ᵒᵖ` is `m`-coskeletal for every `m ≥ n`. -/
private lemma isCoskeletal_of_isRightKanExtension' (X : SimplicialObject C)
    {U : SimplicialObject.Truncated C n}
    (α : (SimplexCategory.Truncated.inclusion n).op ⋙ X ⟶ U)
    (hX : X.IsRightKanExtension α) : X.IsCoskeletal m :=
  have := hasPointwiseRightKanExtension_op_incl_comp h U
  have : X.IsRightKanExtension (L := (SimplexCategory.Truncated.incl n m h).op ⋙
    (SimplexCategory.Truncated.inclusion m).op) α := hX
  ⟨isRightKanExtension_id_of_comp (SimplexCategory.Truncated.incl n m h).op
    (SimplexCategory.Truncated.inclusion m).op X α⟩

/-- The `m`-truncation of the `n`-th coskeleton of an `n`-truncated simplicial object `U` is a
right Kan extension of `U` along `(Δ_{≤n} ⊆ Δ_{≤m})ᵒᵖ`, with structure map the counit of
`cosk_n`. -/
private lemma isRightKanExtension_ranCounit_app (U : SimplicialObject.Truncated C n) :
    ((Truncated.cosk n ⋙ truncation m).obj U).IsRightKanExtension
      (L := (SimplexCategory.Truncated.incl n m h).op) (F := U)
      ((SimplexCategory.Truncated.inclusion n).op.ranCounit.app U) :=
  have := hasPointwiseRightKanExtension_op_incl_comp h U
  have : ((Truncated.cosk n).obj U).IsRightKanExtension
      (L := (SimplexCategory.Truncated.incl n m h).op ⋙
        (SimplexCategory.Truncated.inclusion m).op)
      ((SimplexCategory.Truncated.inclusion n).op.ranCounit.app U) :=
    inferInstanceAs ((((SimplexCategory.Truncated.inclusion n).op.ran).obj U).IsRightKanExtension
      ((SimplexCategory.Truncated.inclusion n).op.ranCounit.app U))
  isRightKanExtension_restrict_of_comp _ _ ((Truncated.cosk n).obj U) _

/-- The further truncation `sk_n : Simp_m(C) ⥤ Simp_n(C)` is left adjoint to `sk_m cosk_n`. -/
private noncomputable def truncCoskAdj :
    Truncated.trunc C m n h ⊣ Truncated.cosk n ⋙ truncation m :=
  adjunctionOfIsRightKanExtension (SimplexCategory.Truncated.incl n m h).op _
    (SimplexCategory.Truncated.inclusion n).op.ranCounit (isRightKanExtension_ranCounit_app h)

end TwoLevels

/-- **Stacks 018B** (parts 2, 3 and 4).
Coskeleta of different levels. Let `C` be a category, let `n ≤ m` and assume the `n`-th and `m`-th
coskeleton functors of `C` exist. Then:

* (2) the further truncation `sk_n : Simp_m(C) ⥤ Simp_n(C)` has a right adjoint, namely
  `sk_m cosk_n`;
* (3) for every `n`-truncated simplicial object `U` of `C` the canonical map
  `cosk_n U ⟶ cosk_m sk_m cosk_n U` is an isomorphism, i.e. `cosk_m sk_m cosk_n U = cosk_n U`;
* (4) if the canonical map `X ⟶ cosk_n sk_n X` is an isomorphism for a simplicial object `X` of
  `C`, then so is the canonical map `X ⟶ cosk_m sk_m X`. -/
@[stacks 018B "parts (2), (3) and (4); part (1) is the hypothesis that the coskeleta exist, \
  i.e. Tag 0183 for a category with finite limits"]
public theorem nonempty_truncCoskAdj_and_isIso_coskAdj_unit_app {n m : ℕ} (h : n ≤ m)
    [∀ F : (SimplexCategory.Truncated n)ᵒᵖ ⥤ C,
      (SimplexCategory.Truncated.inclusion n).op.HasPointwiseRightKanExtension F]
    [∀ F : (SimplexCategory.Truncated m)ᵒᵖ ⥤ C,
      (SimplexCategory.Truncated.inclusion m).op.HasPointwiseRightKanExtension F] :
    Nonempty (Truncated.trunc C m n h ⊣ Truncated.cosk n ⋙ truncation m) ∧
      (∀ U : SimplicialObject.Truncated C n,
        IsIso ((coskAdj m).unit.app ((Truncated.cosk n).obj U))) ∧
      (∀ X : SimplicialObject C,
        IsIso ((coskAdj n).unit.app X) → IsIso ((coskAdj m).unit.app X)) :=
  ⟨⟨truncCoskAdj h⟩,
    fun U ↦ (SimplicialObject.isCoskeletal_iff_isIso _ m).mp
      (isCoskeletal_of_isRightKanExtension' h _
        ((SimplexCategory.Truncated.inclusion n).op.ranCounit.app U) inferInstance),
    fun X hX ↦
      have hc : X.IsCoskeletal n := (SimplicialObject.isCoskeletal_iff_isIso X n).mpr hX
      (SimplicialObject.isCoskeletal_iff_isIso X m).mp
        (isCoskeletal_of_isRightKanExtension' h X _ hc.isRightKanExtension)⟩

end CategoryTheory.SimplicialObject

namespace CategoryTheory.SimplicialObject.Truncated

open Limits

variable {C : Type u} [Category.{v} C]

/-- **Stacks 018D**.
The `n`-th coskeleton functor `cosk n : Simp_n(C) ⥤ Simp(C)` preserves all limits, being right
adjoint to `truncation n`. In particular, for morphisms `f : U ⟶ V` and `g : W ⟶ V` of
`n`-truncated simplicial objects of `C`, `cosk n (U ×_V W) = cosk n U ×_{cosk n V} cosk n W`
whenever both sides exist, the canonical comparison `Limits.pullbackComparison (cosk n) f g` being
an isomorphism. -/
@[stacks 018D]
public instance cosk.preservesLimitsOfSize (n : ℕ)
    [∀ F : (SimplexCategory.Truncated n)ᵒᵖ ⥤ C,
      (SimplexCategory.Truncated.inclusion n).op.HasRightKanExtension F] :
    PreservesLimitsOfSize.{w, w'} (Truncated.cosk (C := C) n) :=
  (SimplicialObject.coskAdj n).rightAdjoint_preservesLimits

end CategoryTheory.SimplicialObject.Truncated

end

/-!
## The truncated slice category

For `n : ℕ` the truncated slice category `(Δ/[n])_{≤ m}` has as objects the morphisms
`α : [k] → [n]` of the simplex category with `k ≤ m`, and as morphisms `α' → α` the maps
`ψ : [k'] → [k]` with `α ∘ ψ = α'`.

### Main definitions

* `TruncSlice`: the truncated slice category `(Δ/[n])_{≤ m}`.

### References

* [Stacks, Tag 0184](https://stacks.math.columbia.edu/tag/0184)
-/

section

@[expose] public section

open CategoryTheory CategoryTheory.Limits

namespace CategoryTheory.SimplicialObject.Truncated

variable {C : Type*} [Category C]

/-- The truncated slice category `(Δ/[n])_{≤ m}`, whose objects are the morphisms
`α : [k] → [n]` of the simplex category with `k ≤ m` and whose morphisms `α' → α` are the
simplex-category maps `ψ : [k'] → [k]` with `α ∘ ψ = α'`, realized as the category of
`CostructuredArrow` objects over `[n]` for the inclusion of the `m`-truncated simplex
category. -/
abbrev TruncSlice (m n : ℕ) : Type :=
  CostructuredArrow (SimplexCategory.Truncated.inclusion m) (SimplexCategory.mk n)

end CategoryTheory.SimplicialObject.Truncated

end

end

