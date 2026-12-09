module

public import StableAdams.Geometry.ComplexAnalytic.RiemannExistence.Reduction.GluingDatum
public import StableAdams.Geometry.ComplexAnalytic.RiemannExistence.Reduction.HomeomorphDescent
import Mathlib.Tactic.Lemma
import StableAdams.Geometry.ComplexAnalytic.RiemannExistence.Reduction.FiberwiseDescent
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Assembly of Riemann existence from a descended finite étale cover

Setting:
* `π : X ⟶ Z` is finite surjective, with `Z` affine of finite type;
* `f : E → Pt Z` is a surjective covering;
* `v : V ⟶ X` is finite étale with `α : Pt V ≃ₜ E ×_{Pt Z} Pt X` over `Pt X`.

Let `g : W ⟶ Z` be finite étale and `ψ : W ×_Z X ≅ V` an isomorphism over `X`, where
`W ×_Z X = pbOver g π` is the `pullFE π`-object. Suppose `ψ` is compatible with the canonical
gluing on points (`hcompat`), i.e. the point evaluation of the descent-compatibility equation.

* `descA`: `A (w, x) = e (α (ψ (w, x)))`;
* **`riemannExistence_of_descended`**: `Pt W ≃ₜ E` over `Pt Z`, with `g` finite étale surjective.
  * `x`-independence of `A` comes from `hcompat` and `canFun_fst`;
  * fibrewise bijectivity of `A` comes from `α` and `ψ`;
  * then apply `riemannExistence_witness_of_descent`.
-/

noncomputable section

set_option backward.isDefEq.respectTransparency false

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry StableAdams.AlgebraicPermutativeCategories Topology

namespace StableAdams.EtaleHomotopyType

namespace Artin

lemma ptFunctor_map_inv_hom {A B : Over SpecC} (ψ : A ≅ B) (b : ptFunctor.obj B) :
    ptFunctor.map ψ.hom (ptFunctor.map ψ.inv b) = b := by
  apply Subtype.ext
  change (b.1 ≫ ψ.inv.left) ≫ ψ.hom.left = b.1
  rw [Category.assoc, ← Over.comp_left, ψ.inv_hom_id, Over.id_left, Category.comp_id]

lemma ptFunctor_map_hom_inv {A B : Over SpecC} (ψ : A ≅ B) (a : ptFunctor.obj A) :
    ptFunctor.map ψ.inv (ptFunctor.map ψ.hom a) = a := ptFunctor_map_inv_hom ψ.symm a

variable {Z X V W : Over SpecC} (π : X ⟶ Z) {E : Type} [TopologicalSpace E] (f : E → Pt Z.hom)
  (v : V ⟶ X) (α : Pt V.hom ≃ₜ EX π f) (hα : ∀ a, (α a).1.2 = ptFunctor.map v a)
  (g : W ⟶ Z) (ψ : pbOver g π ≅ V) (hψ : ψ.hom ≫ v = pbProj g π)

/-- A point of `R = X ×_Z X` from two points with the same image. -/
def mkR (x x' : ptFunctor.obj X) (h : ptFunctor.map π x = ptFunctor.map π x') : ptFunctor.obj (RR π) :=
  ⟨pullback.lift x.1 x'.1 (congrArg Subtype.val h), by
    change pullback.lift x.1 x'.1 _ ≫ pullback.fst π.left π.left ≫ π.left ≫ Z.hom = _
    simp only [pullback.lift_fst_assoc]
    rw [Over.w π]
    exact x.2⟩

lemma rp₁_mkR (x x' : ptFunctor.obj X) (h) : ptFunctor.map (rp₁ π) (mkR π x x' h) = x :=
  Subtype.ext (pullback.lift_fst _ _ _)

lemma rp₂_mkR (x x' : ptFunctor.obj X) (h) : ptFunctor.map (rp₂ π) (mkR π x x' h) = x' :=
  Subtype.ext (pullback.lift_snd _ _ _)

/-- `ψ` on points: `(w, x) ↦ ψ (w, x) ∈ Pt V`. -/
def ψpt (q : PbSet g π) : ptFunctor.obj V := ptFunctor.map ψ.hom ((pbPtHomeo g π).symm q)

include hψ in
lemma v_ψpt (q : PbSet g π) : ptFunctor.map v (ψpt π g ψ q) = q.1.2 := by
  apply Subtype.ext
  change ((((pbPtHomeo g π).symm q).1 ≫ ψ.hom.left) ≫ v.left) = q.1.2.1
  rw [Category.assoc, ← Over.comp_left, hψ]
  change ((pbPtHomeo g π).symm q).1 ≫ pullback.snd g.left π.left = _
  rw [← pbPtHomeo_snd, Homeomorph.apply_symm_apply]

lemma continuous_ψpt : Continuous (ψpt π g ψ) :=
  (ptFunctor.map ψ.hom).hom.continuous.comp (pbPtHomeo g π).symm.continuous

lemma ψpt_injective : Function.Injective (ψpt π g ψ) := by
  intro q q' h
  have := congrArg (ptFunctor.map ψ.inv) h
  simp only [ψpt] at this
  rw [ptFunctor_map_hom_inv, ptFunctor_map_hom_inv] at this
  exact (pbPtHomeo g π).symm.injective this

/-- The point of `pullback v pᵢ` over `r` given by `ψ (w, pᵢ r)`. -/
def ψR (p : RR π ⟶ X) (w : ptFunctor.obj W) (r : ptFunctor.obj (RR π))
    (h : ptFunctor.map g w = ptFunctor.map π (ptFunctor.map p r)) : PbSet v p :=
  ⟨(ψpt π g ψ ⟨(w, ptFunctor.map p r), h⟩, r), v_ψpt π v g ψ hψ _⟩

/-- **The descended map** `A (w, x) = e (α (ψ (w, x)))`. -/
def descA (q : PtFib π g) : E := (α (ψpt π g ψ q)).1.1

variable [IsAffine Z.left] [LocallyOfFiniteType Z.hom] [IsFinite π.left] [Surjective π.left]
  [IsFinite v.left] [Etale v.left] [IsFinite g.left] [Etale g.left]

omit [IsFinite v.left] [Etale v.left] in
include hα hψ in
/-- **Riemann existence for `f` from a descended finite étale cover compatible with the canonical
gluing on points.** -/
theorem riemannExistence_of_descended (hcov : IsCoveringMap f) (hsurj : Function.Surjective f)
    (hcompat : ∀ (w : ptFunctor.obj W) (r : ptFunctor.obj (RR π))
      (h₁ : ptFunctor.map g w = ptFunctor.map π (ptFunctor.map (rp₁ π) r))
      (h₂ : ptFunctor.map g w = ptFunctor.map π (ptFunctor.map (rp₂ π) r)),
      canTop π f v α hα (ψR π v g ψ hψ (rp₁ π) w r h₁) = ψR π v g ψ hψ (rp₂ π) w r h₂) :
    ∃ (W' : Over SpecC) (g' : W' ⟶ Z),
      AlgebraicGeometry.IsFinite g'.left ∧ Etale g'.left ∧ Surjective g'.left ∧
        ∃ e : ptFunctor.obj W' ≃ₜ E, ∀ w : ptFunctor.obj W', f (e w) = (ptFunctor.map g') w := by
  let A : PtFib π g → E := descA π f α g ψ
  have hAc : Continuous A :=
    continuous_fst.comp (continuous_subtype_val.comp (α.continuous.comp (continuous_ψpt π g ψ)))
  have hAf : ∀ q, f (A q) = ptFunctor.map g q.1.1 := fun q => by
    change f (α (ψpt π g ψ q)).1.1 = _
    rw [(α _).2, hα, v_ψpt π v g ψ hψ]
    exact q.2.symm
  have hAind : ∀ q q' : PtFib π g, q.1.1 = q'.1.1 → A q = A q' := by
    rintro ⟨⟨w, x⟩, hx⟩ ⟨⟨w', x'⟩, hx'⟩ hw
    change w = w' at hw
    subst hw
    have hxx : ptFunctor.map π x = ptFunctor.map π x' := hx.symm.trans hx'
    let r := mkR π x x' hxx
    have h₁ : ptFunctor.map g w = ptFunctor.map π (ptFunctor.map (rp₁ π) r) := by
      rw [rp₁_mkR]; exact hx
    have h₂ : ptFunctor.map g w = ptFunctor.map π (ptFunctor.map (rp₂ π) r) := by
      rw [rp₂_mkR]; exact hx'
    have hc := congrArg (fun q => (α q.1.1).1.1) (hcompat w r h₁ h₂)
    have hfst := canFun_fst π f v α hα (rp₁ π) (rp₂ π) (pr_comm π) (ψR π v g ψ hψ (rp₁ π) w r h₁)
    have e₁ : (⟨(w, x), hx⟩ : PtFib π g) = ⟨(w, ptFunctor.map (rp₁ π) r), h₁⟩ :=
      Subtype.ext (Prod.ext rfl (rp₁_mkR π x x' hxx).symm)
    have e₂ : (⟨(w, x'), hx'⟩ : PtFib π g) = ⟨(w, ptFunctor.map (rp₂ π) r), h₂⟩ :=
      Subtype.ext (Prod.ext rfl (rp₂_mkR π x x' hxx).symm)
    change descA π f α g ψ _ = descA π f α g ψ _
    rw [e₁, e₂]
    exact hfst.symm.trans hc
  have hAbij : ∀ (x : Pt X.hom) (e : E), f e = ptFunctor.map π x →
      ∃! w : Pt W.hom, ∃ h : ptFunctor.map g w = ptFunctor.map π x, A ⟨(w, x), h⟩ = e := by
    intro x e he
    let a : ptFunctor.obj V := α.symm ⟨(e, x), he⟩
    let b : PbSet g π := pbPtHomeo g π (ptFunctor.map ψ.inv a)
    have hb : ψpt π g ψ b = a := by
      change ptFunctor.map ψ.hom ((pbPtHomeo g π).symm (pbPtHomeo g π _)) = a
      rw [Homeomorph.symm_apply_apply, ptFunctor_map_inv_hom]
    have hbx : b.1.2 = x := by
      rw [← v_ψpt π v g ψ hψ b, hb, ← hα]
      change (α (α.symm _)).1.2 = x
      rw [Homeomorph.apply_symm_apply]
    have hbw : ptFunctor.map g b.1.1 = ptFunctor.map π x := by rw [← hbx]; exact b.2
    refine ⟨b.1.1, ⟨hbw, ?_⟩, ?_⟩
    · have hq : (⟨(b.1.1, x), hbw⟩ : PtFib π g) = b := Subtype.ext (Prod.ext rfl hbx.symm)
      change (α (ψpt π g ψ _)).1.1 = e
      rw [hq, hb]
      change (α (α.symm _)).1.1 = e
      rw [Homeomorph.apply_symm_apply]
    · rintro w' ⟨hw', hAw'⟩
      have hα' : α (ψpt π g ψ ⟨(w', x), hw'⟩) = ⟨(e, x), he⟩ := by
        apply Subtype.ext
        refine Prod.ext hAw' ?_
        rw [hα, v_ψpt π v g ψ hψ]
      have h1 : ψpt π g ψ ⟨(w', x), hw'⟩ = ψpt π g ψ b := by
        rw [hb]
        exact (α.symm_apply_eq.2 hα'.symm).symm
      exact congrArg (fun q : PbSet g π => q.1.1) (ψpt_injective π g ψ h1)
  let Et : TopCat.{0} := TopCat.of E
  let ft : Et ⟶ ptFunctor.obj Z := TopCat.ofHom ⟨f, hcov.continuous⟩
  exact riemannExistence_witness_of_descent π g ft hcov hsurj A hAc hAf hAind hAbij

end Artin

end StableAdams.EtaleHomotopyType
