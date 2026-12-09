module

public import StableAdams.AlgebraicTopology.BarConstruction.MixedVariance.BifunctorCategory
public import StableAdams.AlgebraicTopology.BarConstruction.TwoSidedGrothendieck.SimplicialFamily
public import StableAdams.AlgebraicTopology.BarConstruction.MixedVariance.BarComparison
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The constructions of the mixed comparison as functors of the data

On the category
`MData` of bifunctors `K : Sᵒᵖ × T ⥤ Type` with changes `(u, v, φ)`:

* `elMap a α : ∫ F ⥤ ∫ F'` for `α : F ⟶ a ⋙ F'` (change of base of element categories);
* `Zmap f : Z(K) ⥤ Z(K')`, `(s, t, x) ↦ (u s, v t, φ x)`, and `Zfun : MData ⥤ Cat`;
* `EcovMap f : E ⟶ v ⋙ E'` and the functors `EC, HC : MData ⥤ CData` (`(T, E)`, `(T, H)`),
  `ET, HT : MData ⥤ TSData` (`(T, *, E)`, `(T, *, H)`);
* `ElFun : MData ⥤ Cat` (`∫_{Sᵒᵖ × T} K`) and `PFun : MData ⥤ SSet` (`𝖻(Sᵒᵖ × T, K)`).
-/

open CategoryTheory Opposite Simplicial

universe w v₁ v₂ u₁ u₂

namespace StableAdams.GammaSpaceHomotopyTheory.MixedVarianceBarComparison.MixedData

open StableAdams.GammaSpaceHomotopyTheory.StrictSequentialSpectrumModel.RoofConv.Bar StableAdams.GammaSpaceHomotopyTheory.MonadicBarRectification.MixedZ StableAdams.GammaSpaceHomotopyTheory.MonadicBarRectification.MixedBar
  StableAdams.GammaSpaceHomotopyTheory.SignedWordHammockDiagram.TwoSided StableAdams.GammaSpaceHomotopyTheory.OperadicCoendMonad.TwoSided StableAdams.GammaSpaceHomotopyTheory.ReducedSuspensionCWStructure.TwoSided

/-! ### Change of base of element categories -/

section El

variable {C : Type u₁} [Category.{v₁} C] {C' : Type u₂} [Category.{v₂} C']

/-- **`∫ F ⥤ ∫ F'`** along `a : C ⥤ C'` and `α : F ⟶ a ⋙ F'`. -/
def elMap (a : C ⥤ C') {F : C ⥤ Type w} {F' : C' ⥤ Type w} (α : F ⟶ a ⋙ F') :
    F.Elements ⥤ F'.Elements where
  obj P := F'.elementsMk (a.obj P.1) (α.app P.1 P.2)
  map {P Q} f := ⟨a.map f.1, by
    exact (NatTrans.naturality_apply α f.1 P.2).symm.trans (congrArg (α.app Q.1) f.2)⟩
  map_id P := Functor.Elements.hom_ext (a.map_id P.1)
  map_comp f g := Functor.Elements.hom_ext (a.map_comp f.1 g.1)

@[simp] lemma elMap_map_val (a : C ⥤ C') {F : C ⥤ Type w} {F' : C' ⥤ Type w} (α : F ⟶ a ⋙ F')
    {P Q : F.Elements} (f : P ⟶ Q) : ((elMap a α).map f).1 = a.map f.1 := rfl

end El

variable {D D' D'' : MData.{w}}

/-! ### Compatibility of `φ` with the two actions -/

lemma phi_act1 (f : D ⟶ D') {s : D.S} {t t' : D.T} (b : t ⟶ t') (x : D.K.obj (op s, t)) :
    (f : MData.Hom D D').φ.app (op s, t') (act1 D.K b x) =
      act1 D'.K (f.v.map b) (f.φ.app (op s, t) x) := by
  have h := NatTrans.naturality_apply f.φ ((𝟙 (op s), b) : (op s, t) ⟶ (op s, t')) x
  refine h.trans (congrArg (fun g => D'.K.map g (f.φ.app (op s, t) x)) ?_)
  exact Prod.ext (by simp) rfl

lemma phi_act2 (f : D ⟶ D') {s s' : D.S} {t : D.T} (a : s ⟶ s') (x : D.K.obj (op s', t)) :
    (f : MData.Hom D D').φ.app (op s, t) (act2 D.K a x) =
      act2 D'.K (f.u.map a) (f.φ.app (op s', t) x) := by
  have h := NatTrans.naturality_apply f.φ ((a.op, 𝟙 t) : (op s', t) ⟶ (op s, t)) x
  refine h.trans (congrArg (fun g => D'.K.map g (f.φ.app (op s', t) x)) ?_)
  exact Prod.ext rfl (f.v.map_id t)

/-! ### `Z` as a functor -/

/-- **`Z(K) ⥤ Z(K')`**, `(s, t, x) ↦ (u s, v t, φ x)`, `(a, b) ↦ (u a, v b)`. -/
def Zmap (f : D ⟶ D') : ZObj D.K ⥤ ZObj D'.K where
  obj P := ⟨(f : MData.Hom D D').u.obj P.s, f.v.obj P.t, f.φ.app (op P.s, P.t) P.x⟩
  map {P Q} g := ⟨f.u.map (g : ZHom P Q).a, f.v.map g.b, by
    rw [← phi_act1, g.w, phi_act2]⟩
  map_id P := ZHom.ext' (f.u.map_id _) (f.v.map_id _)
  map_comp g g' := ZHom.ext' (f.u.map_comp _ _) (f.v.map_comp _ _)

/-- **`(S, T, K) ↦ Z(K)`.** -/
def Zfun : MData.{w} ⥤ Cat.{w, w} where
  obj D := Cat.of (ZObj D.K)
  map f := (Zmap f).toCatHom
  map_id _ := rfl
  map_comp _ _ := rfl

/-! ### The fiberwise element categories as functors -/

/-- The fiber of `φ` at `t`, `K(-, t) ⟶ uᵒᵖ ⋙ K'(-, v t)`. -/
def phiFib (f : D ⟶ D') (t : D.T) :
    (Kfl D.K).obj t ⟶ (f : MData.Hom D D').u.op ⋙ (Kfl D'.K).obj (f.v.obj t) where
  app s := f.φ.app (s, t)
  naturality s s' a := by
    ext x
    have h := NatTrans.naturality_apply f.φ ((a, 𝟙 t) : (s, t) ⟶ (s', t)) x
    refine h.trans (congrArg (fun g => D'.K.map g (f.φ.app (s, t) x)) ?_)
    exact Prod.ext rfl (f.v.map_id t)

lemma eqToHom_elem_val {C : Type*} [Category C] {G : C ⥤ Type w} {P Q : G.Elements}
    (h : P = Q) : (eqToHom h).1 = eqToHom (congrArg Functor.Elements.obj h) := by
  subst h; rfl

/-- **`E ⟶ v ⋙ E'`**, `(s, x) ↦ (u s, φ x)`. -/
def EcovMap (f : D ⟶ D') : Ecov D.K ⟶ (f : MData.Hom D D').v ⋙ Ecov D'.K where
  app t := (elMap f.u.op (phiFib f t)).toCatHom
  naturality t t' b := by
    apply Cat.Hom.ext
    refine CategoryTheory.Functor.ext (fun P => ?_) fun P Q g => ?_
    · refine congrArg (Functor.elementsMk _ _) ?_
      change f.φ.app (P.1, t') (D.K.map (𝟙 P.1, b) P.2) =
        D'.K.map (𝟙 (op (f.u.obj P.1.unop)), f.v.map b) (f.φ.app (P.1, t) P.2)
      exact phi_act1 f (s := P.1.unop) b P.2
    · apply Functor.Elements.hom_ext
      erw [Functor.Elements.comp_hom, Functor.Elements.comp_hom, eqToHom_elem_val,
        eqToHom_elem_val]
      erw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id]
      rfl

/-- `(S, T, K) ↦ (T, E)`. -/
def EC : MData.{w} ⥤ CData.{w} where
  obj D := ⟨D.T, Ecov D.K⟩
  map f := ⟨(f : MData.Hom _ _).v, EcovMap f⟩
  map_id D := CData.Hom.ext rfl (heq_of_eq (by ext; rfl))
  map_comp f g := CData.Hom.ext rfl (heq_of_eq (by ext; rfl))

/-- `(S, T, K) ↦ (T, H)`, `H = Eᵒᵖ`. -/
def HC : MData.{w} ⥤ CData.{w} := EC ⋙ post Cat.opFunctor

/-- The trivial coefficient map `* ⟶ vᵒᵖ ⋙ *`. -/
def ptNat {T T' : Type w} [SmallCategory T] [SmallCategory T'] (v : T ⥤ T') :
    constF (W := T) pt.{w} ⟶ v.op ⋙ constF (W := T') pt.{w} := 𝟙 _

/-- `(S, T, K) ↦ (T, *, E)`. -/
def ET : MData.{w} ⥤ TSData.{w} where
  obj D := ⟨D.T, constF pt.{w}, Ecov D.K⟩
  map f := ⟨(f : MData.Hom _ _).v, ptNat f.v, EcovMap f⟩
  map_id D := TSData.Hom.ext rfl (heq_of_eq rfl) (heq_of_eq (by ext; rfl))
  map_comp f g := TSData.Hom.ext rfl (heq_of_eq rfl) (heq_of_eq (by ext; rfl))

/-- `(S, T, K) ↦ (T, *, H)`. -/
def HT : MData.{w} ⥤ TSData.{w} where
  obj D := ⟨D.T, constF pt.{w}, Hfun D.K⟩
  map f := ⟨(f : MData.Hom _ _).v, ptNat f.v, Functor.whiskerRight (EcovMap f) Cat.opFunctor⟩
  map_id D := TSData.Hom.ext rfl (heq_of_eq rfl) (heq_of_eq (by ext; rfl))
  map_comp f g := TSData.Hom.ext rfl (heq_of_eq rfl) (heq_of_eq (by ext; rfl))

/-! ### The product element category and the product-index bar -/

/-- **`(S, T, K) ↦ ∫_{Sᵒᵖ × T} K`.** -/
def ElFun : MData.{w} ⥤ Cat.{w, w} where
  obj D := Cat.of D.K.Elements
  map f := (elMap ((f : MData.Hom _ _).u.op.prod f.v) f.φ).toCatHom
  map_id _ := rfl
  map_comp _ _ := rfl

/-- **`(S, T, K) ↦ 𝖻(Sᵒᵖ × T, K)`.** -/
def PFun : MData.{w} ⥤ SSet.{w} where
  obj D := Bisimplicial.diag.obj (bar (discrete D.K))
  map {D₁ D₂} f := Bisimplicial.diag.map (barMapV ((f : MData.Hom D₁ D₂).u.op.prod f.v)
    (F' := discrete D₂.K) (Functor.whiskerRight f.φ (Functor.const SimplexCategoryᵒᵖ)))
  map_id D := by
    rw [← Bisimplicial.diag.map_id]
    rfl
  map_comp f g := by
    rw [← Bisimplicial.diag.map_comp]
    rfl

end StableAdams.GammaSpaceHomotopyTheory.MixedVarianceBarComparison.MixedData
