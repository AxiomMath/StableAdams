module

public import StableAdams.AlgebraicTopology.SimplicialSet.Nerve.OppositeUniverseZero
public import StableAdams.AlgebraicTopology.BarConstruction.Simplicial.IndexEvaluation
public import Mathlib.CategoryTheory.Category.Cat.Op
import Mathlib.Tactic.Lemma
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The natural comparison of `N A` and `N(Aᵒᵖ)`, any universes

The comparison is constructed for `A : Type u` with `Category.{v}`
(`HammockTwoSidedGrothendieck.OpNerve` is restricted to `Type`, `Category.{0}`). For `J(A) = 𝖻(Δᵒᵖ, N A)`
(`SkeletalCoendPresentation.IndexBarU.B (nerve A)`, in `SSet.{max u v}`) there is the natural weak zigzag

`N A ←ε_A− J(A) −≅→ J(Aᵒᵖ) −ε_{Aᵒᵖ}→ N(Aᵒᵖ)`,

`ε = SkeletalCoendPresentation.IndexBarU.ev` (weak), the middle isomorphism `revIso A` by ordinal conjugation of the
index chain together with the reversed simplex; natural in functors (`revMap_naturality`, and as
natural transformations `evNat`, `revNat` of functors on `Cat`), with the common constant sections
`sec a` (`sec_revMap`). The middle map is not a simplicial reversal `N A → N(Aᵒᵖ)`.
-/

open CategoryTheory Opposite Simplicial

universe v u

namespace StableAdams.GammaSpaceHomotopyTheory.SkeletalCoendPresentation.OpNerveU

open StableAdams.GammaSpaceHomotopyTheory.SkeletalCoendPresentation.IndexBarU SimplexCategory
open StableAdams.GammaSpaceHomotopyTheory.SimplicialIndexBarEvaluation.IndexBar (β res)
open StableAdams.GammaSpaceHomotopyTheory.HammockTwoSidedGrothendieck.OpNerve (revF rev_toCat_revF comp_eq_self cj cj_cj)

/-! ### Reversal of composable arrows -/

variable {A : Type u} [Category.{v} A]

/-- The reversed simplex `x^{op}` of `N(Aᵒᵖ)`: `i ↦ op (x (n - i))`. -/
def rv {n : ℕ} (x : ComposableArrows A n) : ComposableArrows Aᵒᵖ n := revF n ⋙ x.op

/-- The inverse reversal `N(Aᵒᵖ) → N A`. -/
def rvInv {n : ℕ} (y : ComposableArrows Aᵒᵖ n) : ComposableArrows A n := revF n ⋙ y.leftOp

/-- **Reversing a restricted chain is restriction of the reversed chain along `α^{rev}`.** -/
lemma rv_whisker {m n : ℕ} (α : SimplexCategory.mk m ⟶ SimplexCategory.mk n)
    (x : ComposableArrows A n) :
    (toCat.map (rev.map α)).toFunctor ⋙ rv x = rv ((toCat.map α).toFunctor ⋙ x) := by
  change ((toCat.map (rev.map α)).toFunctor ⋙ revF n) ⋙ x.op =
    revF m ⋙ (toCat.map α).toFunctor.op ⋙ x.op
  rw [rev_toCat_revF]; rfl

lemma rvInv_whisker {m n : ℕ} (α : SimplexCategory.mk m ⟶ SimplexCategory.mk n)
    (y : ComposableArrows Aᵒᵖ n) :
    (toCat.map (rev.map α)).toFunctor ⋙ rvInv y = rvInv ((toCat.map α).toFunctor ⋙ y) := by
  change ((toCat.map (rev.map α)).toFunctor ⋙ revF n) ⋙ y.leftOp =
    revF m ⋙ (toCat.map α).toFunctor.op ⋙ y.leftOp
  rw [rev_toCat_revF]; rfl

lemma rvInv_rv {n : ℕ} (x : ComposableArrows A n) : rvInv (rv x) = x := by
  have e : rvInv (rv x) = (revF n ⋙ (revF n).leftOp) ⋙ x := rfl
  rw [e]
  exact comp_eq_self x _ fun i => Fin.rev_rev i

lemma rv_rvInv {n : ℕ} (y : ComposableArrows Aᵒᵖ n) : rv (rvInv y) = y := by
  have e : rv (rvInv y) = (revF n ⋙ (revF n).leftOp) ⋙ y := rfl
  rw [e]
  exact comp_eq_self y _ fun i => Fin.rev_rev i

/-! ### The middle isomorphism -/

variable (A) in
/-- The middle map `J(A) ⟶ J(Aᵒᵖ)`, `(σ, x₀) ↦ (σ ⋙ rev.op, x₀^{op})`. -/
def revMap : B (nerve A) ⟶ B (nerve Aᵒᵖ) where
  app p := TypeCat.ofHom fun z => ⟨cj z.1, rv z.2⟩
  naturality {p p'} θ := by
    ext z
    change (⟨res θ.unop (cj z.1), rv ((toCat.map (BarU.head z.1 θ.unop).unop).toFunctor ⋙ z.2)⟩ :
        (B (nerve Aᵒᵖ)).obj p') =
      ⟨res θ.unop (cj z.1), (toCat.map (rev.map (BarU.head z.1 θ.unop).unop)).toFunctor ⋙ rv z.2⟩
    exact Sigma.ext rfl (heq_of_eq (rv_whisker _ _).symm)

variable (A) in
/-- The inverse map `J(Aᵒᵖ) ⟶ J(A)`. -/
def revInvMap : B (nerve Aᵒᵖ) ⟶ B (nerve A) where
  app p := TypeCat.ofHom fun z => ⟨cj z.1, rvInv z.2⟩
  naturality {p p'} θ := by
    ext z
    change (⟨res θ.unop (cj z.1),
        rvInv ((toCat.map (BarU.head z.1 θ.unop).unop).toFunctor ⋙ z.2)⟩ :
        (B (nerve A)).obj p') =
      ⟨res θ.unop (cj z.1), (toCat.map (rev.map (BarU.head z.1 θ.unop).unop)).toFunctor ⋙ rvInv z.2⟩
    exact Sigma.ext rfl (heq_of_eq (rvInv_whisker _ _).symm)

lemma revMap_revInvMap : revMap A ≫ revInvMap A = 𝟙 _ := by
  ext p z
  change (⟨cj (cj z.1), rvInv (rv z.2)⟩ : (B (nerve A)).obj p) = z
  exact Sigma.ext (cj_cj z.1) (heq_of_eq (rvInv_rv z.2))

lemma revInvMap_revMap : revInvMap A ≫ revMap A = 𝟙 _ := by
  ext p z
  change (⟨cj (cj z.1), rv (rvInv z.2)⟩ : (B (nerve Aᵒᵖ)).obj p) = z
  exact Sigma.ext (cj_cj z.1) (heq_of_eq (rv_rvInv z.2))

variable (A) in
/-- **The middle isomorphism** `J(A) ≅ J(Aᵒᵖ)` (ordinal conjugation of the index chain). -/
def revIso : B (nerve A) ≅ B (nerve Aᵒᵖ) where
  hom := revMap A
  inv := revInvMap A
  hom_inv_id := revMap_revInvMap
  inv_hom_id := revInvMap_revMap

/-- **Naturality of the middle isomorphism in functors.** -/
theorem revMap_naturality {A' : Type u} [Category.{v} A'] (F : A ⥤ A') :
    Bmap (nerveMap F) ≫ revMap A' = revMap A ≫ Bmap (nerveMap F.op) := by
  ext p z
  rfl

/-! ### The constant sections -/

/-- The identity chain at `([0], a)`: the common constant section of the augmentations. -/
def sec (a : A) : Δ[0] ⟶ B (nerve A) where
  app p := TypeCat.ofHom fun _ =>
    ⟨(Functor.const _).obj (op ⦋0⦌), ComposableArrows.mk₀ a⟩
  naturality {p p'} θ := by
    ext t
    change (⟨(Functor.const _).obj (op ⦋0⦌), ComposableArrows.mk₀ a⟩ : (B (nerve A)).obj p') =
      ⟨res θ.unop ((Functor.const _).obj (op ⦋0⦌)),
        (toCat.map (BarU.head ((Functor.const _).obj (op ⦋0⦌)) θ.unop).unop).toFunctor ⋙
          ComposableArrows.mk₀ a⟩
    exact Sigma.ext rfl (heq_of_eq (ComposableArrows.ext₀ rfl))

/-- The vertex `a` of `N A`. -/
abbrev vtx (a : A) : Δ[0] ⟶ nerve A := SSet.yonedaEquiv.symm (ComposableArrows.mk₀ a)

/-- The middle isomorphism fixes the section. -/
theorem sec_revMap (a : A) : sec a ≫ revMap A = sec (op a) := by
  ext p t
  change (⟨cj ((Functor.const _).obj (op ⦋0⦌)), rv (ComposableArrows.mk₀ a)⟩ :
    (B (nerve Aᵒᵖ)).obj p) = ⟨(Functor.const _).obj (op ⦋0⦌), ComposableArrows.mk₀ (op a)⟩
  refine Sigma.ext (CategoryTheory.Functor.ext (fun _ => rfl) (fun _ _ _ => ?_))
    (heq_of_eq (ComposableArrows.ext₀ rfl))
  simp only [Functor.comp_map, Functor.const_obj_map, eqToHom_refl, Category.id_comp,
    Category.comp_id]
  exact rev.op.map_id _

/-! ### Simplicial families -/

/-- `J = 𝖻(Δᵒᵖ, N -)` as a functor on small categories. -/
def Jfun : Cat.{v, u} ⥤ SSet.{max u v} where
  obj C := B (nerve C)
  map F := Bmap (nerveMap F.toFunctor)
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The first-vertex augmentation, natural in the category. -/
def evNat : Jfun ⟶ nerveFunctor.{v, u} where
  app C := ev (nerve C)
  naturality _ _ F := ev_naturality (nerveMap F.toFunctor)

/-- The middle isomorphism, natural in the category. -/
def revNat : Jfun ⟶ Cat.opFunctor ⋙ Jfun where
  app C := revMap C
  naturality _ _ F := revMap_naturality F.toFunctor

instance (C : Cat.{v, u}) : IsIso (revNat.app C) := (revIso C).isIso_hom

instance : IsIso revNat := NatIso.isIso_of_isIso_app _

end StableAdams.GammaSpaceHomotopyTheory.SkeletalCoendPresentation.OpNerveU
