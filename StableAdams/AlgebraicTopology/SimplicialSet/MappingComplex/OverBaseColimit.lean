module

public import StableAdams.AlgebraicTopology.SimplicialSet.MappingComplex.OverBaseHomEquiv
import Mathlib.Tactic.Lemma
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Mapping complexes over a base send colimits of sources to limits

`Map_S(-, Z)` sends a pushout square of sources to a pullback square (of restriction maps), a
coproduct to a product, and an arbitrary colimit cocone to a limit cone. All three are proved
through `homEquiv`: maps `W → Map_S(C, Z)` are maps `C × W → Z` over `S`, and `- × W` preserves
colimits.
-/

open CategoryTheory MonoidalCategory MonoidalClosed Limits Simplicial CartesianMonoidalCategory Opposite

namespace StableAdams.SectionedFibrationClassification

universe v w u

namespace FibWeak

open SSet MapOver

variable {S Z : SSet.{u}} (q : Z ⟶ S)

/-- **`Map_S(-, Z)` sends pushouts to pullbacks.** -/
theorem isPullback_of_isPushout {K A L C : SSet.{u}} {t : K ⟶ A} {l : K ⟶ L} {r : A ⟶ C} {b : L ⟶ C}
    (sq : IsPushout t l r b) (c : C ⟶ S) (a : A ⟶ S) (la : L ⟶ S) (k : K ⟶ S)
    (ea : r ≫ c = a) (el : b ≫ c = la) (ek : t ≫ a = k) (ek' : l ≫ la = k) :
    IsPullback (resE q r c a ea) (resE q b c la el) (resE q t a k ek) (resE q l la k ek') := by
  have w : resE q r c a ea ≫ resE q t a k ek = resE q b c la el ≫ resE q l la k ek' := by
    rw [resE_comp _ _ _ _ _ _ _ (by rw [Category.assoc, ea, ek]),
      resE_comp _ _ _ _ _ _ _ (by rw [Category.assoc, el, ek'])]
    exact resE_congr sq.w _ _ _ _
  let L' : ∀ s : PullbackCone (resE q t a k ek) (resE q l la k ek'), s.pt ⟶ MapS q C c := fun s =>
    (homEquiv q C c s.pt).symm ⟨(sq.map (tensorRight s.pt)).desc (homEquiv q A a s.pt s.fst).1
      (homEquiv q L la s.pt s.snd).1 (by
        change t ▷ s.pt ≫ _ = l ▷ s.pt ≫ _
        rw [← homEquiv_resE t a k ek, ← homEquiv_resE l la k ek', s.condition]), by
      apply (sq.map (tensorRight s.pt)).hom_ext
      · rw [IsPushout.inl_desc_assoc, (homEquiv q A a s.pt s.fst).2]
        change _ = (r ▷ s.pt ≫ fst C s.pt) ≫ c
        rw [whiskerRight_fst, Category.assoc, ea]
      · rw [IsPushout.inr_desc_assoc, (homEquiv q L la s.pt s.snd).2]
        change _ = (b ▷ s.pt ≫ fst C s.pt) ≫ c
        rw [whiskerRight_fst, Category.assoc, el]⟩
  refine IsPullback.of_isLimit (PullbackCone.IsLimit.mk w L' (fun s => ?_) (fun s => ?_)
    (fun s m h₁ h₂ => ?_))
  · apply hom_ext
    rw [homEquiv_resE, homEquiv_symm_val]
    exact (sq.map (tensorRight s.pt)).inl_desc _ _ _
  · apply hom_ext
    rw [homEquiv_resE, homEquiv_symm_val]
    exact (sq.map (tensorRight s.pt)).inr_desc _ _ _
  · apply hom_ext
    rw [homEquiv_symm_val]
    apply (sq.map (tensorRight s.pt)).hom_ext
    · rw [IsPushout.inl_desc, ← h₁, homEquiv_resE]
      rfl
    · rw [IsPushout.inr_desc, ← h₂, homEquiv_resE]
      rfl

/-- **`Map_S(-, Z)` sends coproducts to products.** -/
noncomputable def isLimitFan {I : Type u} {X : I → SSet.{u}} {C : SSet.{u}} (ι : ∀ i, X i ⟶ C)
    (hc : IsColimit (Cofan.mk C ι)) (c : C ⟶ S) :
    IsLimit (Fan.mk (MapS q C c) (fun i => resE q (ι i) c (ι i ≫ c) rfl)) := by
  refine Fan.IsLimit.mk _ (fun s => ?_) (fun s i => ?_) (fun s m hm => ?_)
  · exact (homEquiv q C c s.pt).symm
      ⟨Cofan.IsColimit.desc (isColimitCofanMkObjOfIsColimit (tensorRight s.pt) X ι hc)
        (fun i => (homEquiv q (X i) (ι i ≫ c) s.pt (s.proj i)).1), by
      apply Cofan.IsColimit.hom_ext (isColimitCofanMkObjOfIsColimit (tensorRight s.pt) X ι hc)
      intro i
      rw [Cofan.IsColimit.fac_assoc, (homEquiv q (X i) (ι i ≫ c) s.pt (s.proj i)).2]
      rfl⟩
  · apply hom_ext
    change (homEquiv q (X i) (ι i ≫ c) s.pt (_ ≫ resE q (ι i) c (ι i ≫ c) rfl)).1 = _
    rw [homEquiv_resE, homEquiv_symm_val]
    exact Cofan.IsColimit.fac (isColimitCofanMkObjOfIsColimit (tensorRight s.pt) X ι hc) _ i
  · apply hom_ext
    rw [homEquiv_symm_val]
    apply Cofan.IsColimit.hom_ext (isColimitCofanMkObjOfIsColimit (tensorRight s.pt) X ι hc)
    intro i
    rw [Cofan.IsColimit.fac, ← hm i]
    change _ = (homEquiv q (X i) (ι i ≫ c) s.pt (m ≫ resE q (ι i) c (ι i ≫ c) rfl)).1
    rw [homEquiv_resE]
    rfl

section Diagram

variable {J : Type v} [Category.{w} J] {D : J ⥤ SSet.{u}} (s : Cocone D) (c : s.pt ⟶ S)

/-- The diagram `j ↦ Map_S(D j, Z)` of restriction maps. -/
@[simps]
noncomputable def diag : Jᵒᵖ ⥤ SSet.{u} where
  obj j := MapS q (D.obj j.unop) (s.ι.app j.unop ≫ c)
  map g := resE q (D.map g.unop) _ _ (by rw [← Category.assoc, s.w])
  map_id j := by
    rw [resE_congr (by rw [unop_id, D.map_id]) _ _ _ (Category.id_comp _), resE_id]
  map_comp g g' := by
    rw [resE_comp _ _ _ _ _ _ _ (by simp only [Category.assoc, Cocone.w_assoc])]
    exact resE_congr (by rw [unop_comp, D.map_comp]) _ _ _ _

/-- The cone of restrictions from `Map_S(colim D, Z)`. -/
@[simps]
noncomputable def cone : Cone (diag q s c) where
  pt := MapS q s.pt c
  π :=
    { app j := resE q (s.ι.app j.unop) c _ rfl
      naturality j j' g := by
        refine (Category.id_comp _).trans ?_
        exact (resE_congr (s.w g.unop).symm _ _ _ _).trans
          (resE_comp _ _ _ _ _ rfl (by rw [← Category.assoc, Cocone.w])
            (by rw [Category.assoc, Cocone.w_assoc])).symm }

lemma homEquiv_cone (j : J) {K : SSet.{u}} (h : K ⟶ MapS q s.pt c) :
    (homEquiv q (D.obj j) (s.ι.app j ≫ c) K (h ≫ (cone q s c).π.app (op j))).1 =
      s.ι.app j ▷ K ≫ (homEquiv q s.pt c K h).1 :=
  homEquiv_resE _ _ _ rfl _

/-- **`Map_S(-, Z)` sends colimits to limits.** -/
noncomputable def isLimitCone (hs : IsColimit s) : IsLimit (cone q s c) where
  lift s' := (homEquiv q s.pt c s'.pt).symm
    ⟨(isColimitOfPreserves (tensorRight s'.pt) hs).desc
      { pt := Z
        ι :=
          { app j := (homEquiv q (D.obj j) (s.ι.app j ≫ c) s'.pt (s'.π.app (op j))).1
            naturality j j' g := by
              dsimp
              rw [Category.comp_id, ← s'.w g.op]
              exact (homEquiv_resE (D.map g) _ _ (by rw [← Category.assoc, s.w]) _).symm } }, by
      apply (isColimitOfPreserves (tensorRight s'.pt) hs).hom_ext
      intro j
      rw [IsColimit.fac_assoc]
      dsimp
      rw [(homEquiv q (D.obj j) (s.ι.app j ≫ c) s'.pt (s'.π.app (op j))).2]
      rfl⟩
  fac s' j := by
    apply hom_ext
    refine (homEquiv_cone q s c _ _).trans ?_
    rw [homEquiv_symm_val]
    exact (isColimitOfPreserves (tensorRight s'.pt) hs).fac _ j.unop
  uniq s' m hm := by
    apply hom_ext
    rw [homEquiv_symm_val]
    apply (isColimitOfPreserves (tensorRight s'.pt) hs).hom_ext
    intro j
    rw [IsColimit.fac]
    exact ((homEquiv_cone q s c j m).symm.trans
      (congrArg (fun x => (homEquiv q (D.obj j) (s.ι.app j ≫ c) s'.pt x).1) (hm (op j))))

end Diagram

end FibWeak

end StableAdams.SectionedFibrationClassification
