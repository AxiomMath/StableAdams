module

public import StableAdams.AlgebraicTopology.ModelCategory.Reedy.FunctorialFactorization.LatchingObject
public import StableAdams.AlgebraicTopology.ModelCategory.Reedy.FunctorialFactorization.SimplexCategory
public import Mathlib.AlgebraicTopology.SimplicialSet.Boundary
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar

@[expose] public section

/-!
# The boundary `∂Δ[m]` as the colimit of its proper faces

For the Reedy structure `SimplexReedy.reedyOp` on `Δᵒᵖ`, the matching index at `[m]` consists of
the proper faces `b : [k] ↪ [m]`. The cocone `Δ[k] ⟶ ∂Δ[m]` over (the opposite of) this index is
a colimit (`faceCoconeIsColimit`): every simplex of `∂Δ[m]` factors uniquely as a surjection
followed by a proper face. This identifies matching objects of diagrams of the form
`[m] ↦ (Δ[m] ⟹ K)` with `∂Δ[m] ⟹ K`.
-/

open CategoryTheory Limits Opposite Simplicial MorphismProperty

universe u

namespace StableAdams.GammaSpaceHomotopyTheory

namespace Diagonal

open ReedyFunctorialFactorization Reedy SimplexReedy SSet

/-- The matching index of `Δᵒᵖ` at `[m]`: proper faces `[k] ↪ [m]`. -/
abbrev Face (m : ℕ) := MatchObj (monomorphisms SimplexCategory).op (op ⦋m⦌)

lemma Face.len_lt {m : ℕ} (b : Face m) : b.tgt.unop.len < m :=
  MatchObj.deg_lt (r := reedyOp) b

lemma eq_of_identities {C : Type*} [Category C] {X Y : C} {f : X ⟶ Y}
    (h : MorphismProperty.identities C f) : X = Y := by
  cases h; rfl

/-- A proper face from a monomorphism of smaller length. -/
def Face.mk' {m : ℕ} {a : SimplexCategory} (g : a ⟶ ⦋m⦌) (hg : Mono g) (h : a.len < m) :
    Face m where
  tgt := op a
  hom := g.op
  inv := hg
  ne hid := by
    have := congrArg (fun X : SimplexCategoryᵒᵖ => X.unop.len) (eq_of_identities hid)
    simp at this
    omega

lemma not_surjective_of_len_lt {a b : SimplexCategory} (f : a ⟶ b) (h : a.len < b.len) :
    ¬ Function.Surjective f.toOrderHom := fun hs => by
  have := Fintype.card_le_of_surjective _ hs
  simp only [Fintype.card_fin] at this
  omega

/-- The diagram of proper faces, `b ↦ Δ[k]` (contravariantly). -/
noncomputable abbrev faceDiag (m : ℕ) : Face m ⥤ SSet.{u}ᵒᵖ :=
  matchDiag reedyOp (le_refl (reedyOp.deg (op ⦋m⦌))) ⋙ (lt reedyOp (reedyOp.deg (op ⦋m⦌))).ι ⋙
    SSet.stdSimplex.op

/-- The inclusion of a proper face into the boundary. -/
noncomputable def faceι {m : ℕ} (b : Face m) : SSet.stdSimplex.obj b.tgt.unop ⟶ (∂Δ[m] : SSet.{u}) :=
  Subcomplex.lift (SSet.stdSimplex.map b.hom.unop) (by
    rintro n _ ⟨z, rfl⟩ hs
    refine not_surjective_of_len_lt b.hom.unop b.len_lt ?_
    exact Function.Surjective.of_comp (f := ⇑b.hom.unop.toOrderHom)
      (g := ⇑(stdSimplex.objEquiv z).toOrderHom) hs)

@[reassoc (attr := simp)]
lemma faceι_ι {m : ℕ} (b : Face m) :
    faceι.{u} b ≫ (∂Δ[m]).ι = SSet.stdSimplex.map b.hom.unop := rfl

/-- The cocone of proper faces on the boundary. -/
@[simps]
noncomputable def faceCocone (m : ℕ) : Cocone (faceDiag.{u} m).leftOp where
  pt := ∂Δ[m]
  ι :=
    { app b := faceι b.unop
      naturality b b' g := by
        dsimp only [Functor.const_obj_map]
        change SSet.stdSimplex.map g.unop.hom.unop ≫ faceι b'.unop = faceι b.unop ≫ 𝟙 _
        rw [Category.comp_id, ← cancel_mono (∂Δ[m]).ι, Category.assoc, faceι_ι, faceι_ι,
          ← Functor.map_comp]
        exact congrArg (fun φ => SSet.stdSimplex.map (Quiver.Hom.unop φ)) g.unop.w }

section Colimit

variable {m : ℕ} (s : Cocone (faceDiag.{u} m).leftOp)

lemma len_lt_of_fac {n : SimplexCategoryᵒᵖ} {x : (Δ[m] : SSet.{u}).obj n}
    (hx : x ∈ (∂Δ[m]).obj n)
    (F : (epimorphisms SimplexCategory).MapFactorizationData (monomorphisms SimplexCategory)
      (stdSimplex.objEquiv x)) : F.Z.len < m := by
  have hm : F.Z.len ≤ m := by
    have : Mono F.p := F.hp
    exact SimplexCategory.len_le_of_mono F.p
  rcases hm.lt_or_eq with h | h
  · exact h
  · exfalso
    apply hx
    have hp : Function.Injective F.p.toOrderHom := by
      have : Mono F.p := F.hp
      exact SimplexCategory.mono_iff_injective.1 this
    have hi : Function.Surjective F.i.toOrderHom := by
      have : Epi F.i := F.hi
      exact SimplexCategory.epi_iff_surjective.1 this
    have hp' : Function.Surjective F.p.toOrderHom := by
      refine ((Fintype.bijective_iff_injective_and_card _).2 ⟨hp, ?_⟩).2
      simp [h]
    have := hp'.comp hi
    change Function.Surjective (stdSimplex.objEquiv x).toOrderHom
    rw [← F.fac]
    exact this

/-- The proper face through which a boundary simplex factors. -/
noncomputable def faceOfFac {n : SimplexCategoryᵒᵖ} {x : (Δ[m] : SSet.{u}).obj n}
    (hx : x ∈ (∂Δ[m]).obj n)
    (F : (epimorphisms SimplexCategory).MapFactorizationData (monomorphisms SimplexCategory)
      (stdSimplex.objEquiv x)) : Face m :=
  Face.mk' F.p F.hp (len_lt_of_fac hx F)

/-- The value of the descended map on a boundary simplex, computed from a factorization. -/
noncomputable def val {n : SimplexCategoryᵒᵖ} {x : (Δ[m] : SSet.{u}).obj n}
    (hx : x ∈ (∂Δ[m]).obj n)
    (F : (epimorphisms SimplexCategory).MapFactorizationData (monomorphisms SimplexCategory)
      (stdSimplex.objEquiv x)) : s.pt.obj n :=
  (s.ι.app (op (faceOfFac hx F))).app n (stdSimplex.objEquiv.symm F.i)

lemma val_eq {n : SimplexCategoryᵒᵖ} {x : (Δ[m] : SSet.{u}).obj n}
    (hx : x ∈ (∂Δ[m]).obj n)
    (F G : (epimorphisms SimplexCategory).MapFactorizationData (monomorphisms SimplexCategory)
      (stdSimplex.objEquiv x)) : val s hx F = val s hx G := by
  have := factorization_subsingleton (stdSimplex.objEquiv x)
  rw [Subsingleton.elim F G]

/-- The value on a boundary simplex does not depend on the face used to represent it. -/
lemma app_eq_val (b : Face m) {n : SimplexCategoryᵒᵖ} {x : (Δ[m] : SSet.{u}).obj n}
    (hx : x ∈ (∂Δ[m]).obj n) (y : n.unop ⟶ b.tgt.unop)
    (hy : y ≫ b.hom.unop = stdSimplex.objEquiv x) :
    (s.ι.app (op b)).app n (stdSimplex.objEquiv.symm y) =
      val s hx (imageFactorization (stdSimplex.objEquiv x)) := by
  let F' := imageFactorization y
  have hmono : Mono (F'.p ≫ b.hom.unop) := by
    have : Mono F'.p := F'.hp
    have : Mono b.hom.unop := b.inv
    exact mono_comp _ _
  let G : (epimorphisms SimplexCategory).MapFactorizationData (monomorphisms SimplexCategory)
      (stdSimplex.objEquiv x) :=
    { Z := F'.Z
      i := F'.i
      p := F'.p ≫ b.hom.unop
      fac := by rw [← Category.assoc, F'.fac, hy]
      hi := F'.hi
      hp := hmono }
  rw [← val_eq s hx G]
  let φ : b ⟶ faceOfFac hx G :=
    { hom := F'.p.op
      inv := F'.hp
      w := rfl }
  have hw := s.w φ.op
  have e : stdSimplex.objEquiv.symm y =
      (SSet.stdSimplex.map F'.p).app n (stdSimplex.objEquiv.symm F'.i) := by
    rw [← stdSimplex.objEquiv_symm_comp, F'.fac]
  refine (congrArg (fun z => (s.ι.app (op b)).app n z) e).trans ?_
  change ((faceDiag m).leftOp.map φ.op ≫ s.ι.app (op b)).app n _ = _
  rw [hw]
  rfl

/-- The map `∂Δ[m] ⟶ s.pt` induced by a cocone of proper faces. -/
noncomputable def faceDesc : (∂Δ[m] : SSet.{u}) ⟶ s.pt where
  app n := TypeCat.ofHom fun x => val s x.2 (imageFactorization (stdSimplex.objEquiv x.1))
  naturality n n' θ := by
    ext x
    change val s _ (imageFactorization _) = s.pt.map θ (val s x.2 (imageFactorization _))
    let F := imageFactorization (stdSimplex.objEquiv x.1)
    change _ = s.pt.map θ ((s.ι.app (op (faceOfFac x.2 F))).app n (stdSimplex.objEquiv.symm F.i))
    have key := NatTrans.naturality_apply (s.ι.app (op (faceOfFac x.2 F))) θ
      (stdSimplex.objEquiv.symm F.i)
    refine Eq.trans ?_ key
    refine (app_eq_val s (faceOfFac x.2 F) _ (θ.unop ≫ F.i) ?_).symm
    change θ.unop ≫ F.i ≫ F.p = θ.unop ≫ stdSimplex.objEquiv x.1
    rw [F.fac]

lemma faceDesc_app (n : SimplexCategoryᵒᵖ) (x : (∂Δ[m] : SSet.{u}).obj n) :
    (faceDesc s).app n x = val s x.2 (imageFactorization (stdSimplex.objEquiv x.1)) := rfl

end Colimit

/-- **`∂Δ[m]` is the colimit of its proper faces.** -/
noncomputable def faceCoconeIsColimit (m : ℕ) : IsColimit (faceCocone.{u} m) where
  desc s := faceDesc s
  fac s j := by
    induction j using Opposite.rec with | op b => ?_
    ext n z
    change (faceDesc s).app n ((faceι b).app n z) = (s.ι.app (op b)).app n z
    rw [faceDesc_app]
    exact (app_eq_val s b _ (stdSimplex.objEquiv z) rfl).symm
  uniq s f hf := by
    ext n (x : (∂Δ[m] : SSet.{u}).obj n)
    change f.app n x = val s x.2 (imageFactorization (stdSimplex.objEquiv x.1))
    let F := imageFactorization (stdSimplex.objEquiv x.1)
    have hx : (faceι (faceOfFac x.2 F)).app n (stdSimplex.objEquiv.symm F.i) = x := by
      apply Subtype.ext
      change stdSimplex.objEquiv.symm (F.i ≫ F.p) = x.1
      rw [F.fac, Equiv.symm_apply_apply]
    conv_lhs => rw [← hx]
    exact ConcreteCategory.congr_hom (NatTrans.congr_app (hf (op (faceOfFac x.2 F))) n) _


end Diagonal

end StableAdams.GammaSpaceHomotopyTheory
