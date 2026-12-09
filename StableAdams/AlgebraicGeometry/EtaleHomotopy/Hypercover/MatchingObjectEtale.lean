module

public import StableAdams.AlgebraicTopology.SimplicialObject.Coskeletal.Existence
public import Mathlib.AlgebraicGeometry.Morphisms.Etale
public import StableAdams.CategoryTheory.Sites.Hypercover.FromSimplicialObject
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar

@[expose] public section

/-!
# Matching objects of étale truncated simplicial objects are étale

Let `V` be a `k`-truncated simplicial object of `Sch/X` all of whose terms are étale over `X`.
Every term of its coskeleton `cosk_k V` is étale over `X`: it is the limit of `V` over the finite
category `(Δ/[m])_{≤k}ᵒᵖ`, and the étale `X`-schemes are closed under finite limits in `Sch/X`.
In particular all matching objects are locally noetherian when `X` is.

The finiteness of the shape follows the Stacks argument (`Coskeletal/Existence.lean`, Stacks
Project Lean formalization at `cb8adde2807a287278af6fc53e566f57d64789a2`), whose instance is
private there; the two short counting lemmas are re-proved here.
-/

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite Simplicial

namespace StableAdams.EtaleHomotopyType

/-- (After Stacks `finite_structuredArrow`.) -/
theorem finite_structuredArrow' {A : Type*} [Category A] {T : Type*} [Category T]
    (L : A ⥤ T) (Y : T) [Finite A] [∀ X : A, Finite (Y ⟶ L.obj X)] :
    Finite (StructuredArrow Y L) := by
  refine Finite.of_injective (fun f => (⟨f.right, f.hom⟩ : (X : A) × (Y ⟶ L.obj X))) ?_
  rintro ⟨l₁, r₁, w₁⟩ ⟨l₂, r₂, w₂⟩ h
  obtain ⟨rfl, h'⟩ := Sigma.mk.inj_iff.mp h
  obtain rfl := eq_of_heq h'
  cases l₁
  cases l₂
  rfl

/-- (After Stacks `finite_hom_structuredArrow`.) -/
theorem finite_hom_structuredArrow' {A : Type*} [Category A] {T : Type*} [Category T]
    (L : A ⥤ T) (Y : T) (X X' : StructuredArrow Y L) [Finite (X.right ⟶ X'.right)] :
    Finite (X ⟶ X') :=
  .of_injective CommaMorphism.right fun _ _ h => StructuredArrow.hom_ext _ _ h

/-- The shape `(Δ/[m])_{≤k}ᵒᵖ` of the coskeleton limit formula is a finite category. -/
@[instance_reducible]
noncomputable def finCategoryStructuredArrow (k : ℕ) (Y : SimplexCategoryᵒᵖ) :
    FinCategory (StructuredArrow Y (SimplexCategory.Truncated.inclusion k).op) :=
  have := SimplicialObject.Truncated.finite_truncated k
  have : Finite (SimplexCategory.Truncated k)ᵒᵖ := .of_equiv _ equivToOpposite
  have : ∀ X : (SimplexCategory.Truncated k)ᵒᵖ,
      Finite (Y ⟶ (SimplexCategory.Truncated.inclusion k).op.obj X) := fun _ =>
    SimplicialObject.Truncated.finite_hom_op _ _
  have : ∀ a b : (SimplexCategory.Truncated k)ᵒᵖ, Finite (a ⟶ b) := fun a b =>
    have := SimplicialObject.Truncated.finite_hom_fullSubcategory b.unop a.unop
    SimplicialObject.Truncated.finite_hom_op a b
  { fintypeObj := @Fintype.ofFinite _ (finite_structuredArrow' _ Y)
    fintypeHom := fun X X' => @Fintype.ofFinite _ (finite_hom_structuredArrow' _ Y X X') }

variable {X : Scheme.{u}}

/-- An object of `Sch/X` whose structure map is étale lies in the essential image of the
forgetful functor from étale `X`-schemes. -/
lemma mem_essImage_etale (T : Over X) [Etale T.hom] : (Scheme.Etale.forget X).essImage T :=
  ⟨⟨T, (inferInstance : Etale T.hom)⟩, ⟨Iso.refl _⟩⟩

lemma etale_of_mem_essImage {T : Over X} (h : (Scheme.Etale.forget X).essImage T) :
    Etale T.hom := by
  obtain ⟨Y, ⟨i⟩⟩ := h
  have : T.hom = i.inv.left ≫ ((Scheme.Etale.forget X).obj Y).hom := (Over.w i.inv).symm
  rw [this]
  have : Etale ((Scheme.Etale.forget X).obj Y).hom := Y.prop
  have : IsIso i.inv.left := inferInstanceAs (IsIso ((Over.forget X).map i.inv))
  infer_instance

/-- **Coskeleta of étale truncated simplicial objects are étale.** -/
theorem etale_cosk_obj {k : ℕ} (V : SimplicialObject.Truncated (Over X) k)
    (hV : ∀ j, Etale (V.obj j).hom) (m : SimplexCategoryᵒᵖ) :
    Etale (((SimplicialObject.Truncated.cosk k).obj V).obj m).hom := by
  have := finCategoryStructuredArrow k m
  have := SimplicialObject.Truncated.hasPointwiseRightKanExtension_of_hasFiniteLimits
    (C := Over X) k V
  apply etale_of_mem_essImage
  refine (Scheme.Etale.forget X).essImage.prop_of_iso
    ((SimplexCategory.Truncated.inclusion k).op.ranObjObjIsoLimit V m).symm ?_
  apply ObjectProperty.prop_limit
  intro j
  exact @mem_essImage_etale _ _ (hV j.right)

end StableAdams.EtaleHomotopyType
