module

public import StableAdams.AlgebraicTopology.HomotopyLimit.BousfieldKan.TotULift
public import StableAdams.AlgebraicTopology.HomotopyLimit.BousfieldKan.Basic
import Mathlib.Tactic.Lemma

@[expose] public section

noncomputable section

universe w v₁ u₁

open CategoryTheory MonoidalCategory Opposite Simplicial SSet

namespace StableAdams.EtaleHomotopyType

namespace HolimTot

open StableAdams.ArithmeticFractureSquare.Totalization HoLim

variable {I : Type u₁} [Category.{v₁} I] (W : I ⥤ CosimplicialObject SSet.{w})

abbrev pairL {r : SimplexCategory} {k l : SimplexCategoryᵒᵖ} {i : I}
    (ac : ((HoLim.cyl.{w} (J := I) k.unop).obj i).obj l)
    (b : (stdSimplex.{max u₁ v₁ w}.obj r).obj k) : ((HoLim.cyl.{w} (J := I) r).obj i).obj l :=
  (Prod.mk ac.1 ((stdSimplex.obj r).map (stdSimplex.objEquiv ac.2).op b) :
    ((overNerve.{w} I).obj i).obj l × (stdSimplex.{max u₁ v₁ w}.obj r).obj l)

abbrev pairR {s : SimplexCategory} {k l : SimplexCategoryᵒᵖ} {i : I}
    (ac : ((HoLim.cyl.{w} (J := I) k.unop).obj i).obj l)
    (d : (stdSimplex.{max u₁ v₁ w}.obj s).obj k) :
    ((StableAdams.ArithmeticFractureSquare.Totalization.cyl.{w}.obj l.unop).obj s).obj l :=
  (Prod.mk (stdSimplex.objEquiv.symm (𝟙 l.unop))
    (trS ((stdSimplex.obj s).map (stdSimplex.objEquiv ac.2).op d)) :
    (stdSimplex.{w}.obj l.unop).obj l × (stdSimplex.{w}.obj s).obj l)

variable {W}


lemma sx_comp_id {n : SimplexCategory} {l : SimplexCategoryᵒᵖ} (c : (SSet.stdSimplex.{w}.obj n).obj l) :
    (SSet.stdSimplex.map (SSet.stdSimplex.objEquiv c)).app l
      (SSet.stdSimplex.objEquiv.symm (𝟙 l.unop)) = c := by
  rw [← SSet.stdSimplex.objEquiv_symm_comp, Category.id_comp, Equiv.symm_apply_apply]

lemma sx_map_idS.{a} {l : SimplexCategoryᵒᵖ} (X : SSet.{a}) (c : X.obj l) :
    X.map (SSet.stdSimplex.objEquiv (SSet.stdSimplex.objEquiv.symm (𝟙 l.unop) :
      (SSet.stdSimplex.{a}.obj l.unop).obj l)).op c = c := by
  rw [Equiv.apply_symm_apply]; simp

lemma trS_trS.{a, a'} {n : SimplexCategory} {k : SimplexCategoryᵒᵖ} (x : (stdSimplex.{a}.obj n).obj k) :
    trS.{a', a} (trS.{a, a'} x) = x := by
  simp [trS]

def thetaApp {r : SimplexCategory} (η : HoLim.cyl.{w} (J := I) r ⟶ lift (W ⋙ Tot.{w}))
    (s : SimplexCategory) {k : SimplexCategoryᵒᵖ} (b : (stdSimplex.{max u₁ v₁ w}.obj r).obj k)
    (d : (stdSimplex.{max u₁ v₁ w}.obj s).obj k) (i : I) :
    (HoLim.cyl.{w} (J := I) k.unop).obj i ⟶ (lift (W.flip.obj s)).obj i where
  app l := TypeCat.ofHom fun ac =>
    ULift.up (((((η.app i).app l (pairL ac b)).down.app s).app l (pairR ac d)))
  naturality l l' f := ConcreteCategory.hom_ext _ _ fun ac => by
    have h1 : (η.app i).app l' (((HoLim.cyl.{w} (J := I) r).obj i).map f (pairL ac b)) =
        ((lift (W ⋙ Tot.{w})).obj i).map f ((η.app i).app l (pairL ac b)) :=
      ConcreteCategory.congr_hom ((η.app i).naturality f) (pairL ac b)
    have h2 : ((((η.app i).app l (pairL ac b)).down.app s).app l')
        (((StableAdams.ArithmeticFractureSquare.Totalization.cyl.{w}.obj l.unop).obj s).map f (pairR ac d)) =
        ((W.obj i).obj s).map f ((((η.app i).app l (pairL ac b)).down.app s).app l (pairR ac d)) :=
      ConcreteCategory.congr_hom ((((η.app i).app l (pairL ac b)).down.app s).naturality f) (pairR ac d)
    change ULift.up (((((η.app i).app l' (((HoLim.cyl.{w} (J := I) r).obj i).map f (pairL ac b))).down.app s).app l'
      (pairR (((HoLim.cyl.{w} (J := I) k.unop).obj i).map f ac) d))) = _
    rw [h1]
    exact congrArg ULift.up h2


def theta {r : SimplexCategory} (η : HoLim.cyl.{w} (J := I) r ⟶ lift (W ⋙ Tot.{w}))
    (s : SimplexCategory) {k : SimplexCategoryᵒᵖ} (b : (stdSimplex.{max u₁ v₁ w}.obj r).obj k)
    (d : (stdSimplex.{max u₁ v₁ w}.obj s).obj k) :
    HoLim.cyl.{w} (J := I) k.unop ⟶ lift (W.flip.obj s) where
  app i := thetaApp η s b d i
  naturality i i' g := NatTrans.ext (funext fun l => ConcreteCategory.hom_ext _ _ fun ac => by
    have h1 : (η.app i').app l (((HoLim.cyl.{w} (J := I) r).map g).app l (pairL ac b)) =
        (((lift (W ⋙ Tot.{w})).map g).app l) ((η.app i).app l (pairL ac b)) :=
      ConcreteCategory.congr_hom (NatTrans.congr_app (η.naturality g) l) (pairL ac b)
    change ULift.up (((((η.app i').app l (((HoLim.cyl.{w} (J := I) r).map g).app l (pairL ac b))).down.app s).app l
      (pairR ac d))) = _
    rw [h1]
    rfl)

def toR {r : SimplexCategory} (η : HoLim.cyl.{w} (J := I) r ⟶ lift (W ⋙ Tot.{w})) :
    StableAdams.ArithmeticFractureSquare.Totalization.cyl.{max u₁ v₁ w}.obj r ⟶ W.flip ⋙ holim I where
  app s :=
    { app := fun k => TypeCat.ofHom fun bd => theta η s bd.1 bd.2
      naturality := fun k k' f => ConcreteCategory.hom_ext _ _ fun bd => rfl }
  naturality s s' α := NatTrans.ext (funext fun k => ConcreteCategory.hom_ext _ _ fun bd =>
    NatTrans.ext (funext fun i => NatTrans.ext (funext fun l => ConcreteCategory.hom_ext _ _ fun ac => by
      have h := ConcreteCategory.congr_hom
        (NatTrans.congr_app ((((η.app i).app l (pairL ac bd.1)).down).naturality α) l) (pairR ac bd.2)
      exact congrArg ULift.up h)))

/-- The pair `(b ∘ c, d)` in `Δ[r] ⊗ Δ[s]` at level `l`. -/
abbrev pairT.{a, a'} {r s : SimplexCategory} {k l : SimplexCategoryᵒᵖ}
    (c : (stdSimplex.{a}.obj k.unop).obj l) (b : (stdSimplex.{a'}.obj r).obj k)
    (d : (stdSimplex.{a}.obj s).obj l) :
    ((StableAdams.ArithmeticFractureSquare.Totalization.cyl.{a'}.obj r).obj s).obj l :=
  (Prod.mk ((stdSimplex.obj r).map (stdSimplex.objEquiv c).op b) (trS d) :
    (stdSimplex.{a'}.obj r).obj l × (stdSimplex.{a'}.obj s).obj l)

/-- The pair `(a ∘ c, id)` in `N(I/i) ⊗ Δ[l]` at level `l`. -/
abbrev pairN {k l : SimplexCategoryᵒᵖ} {i : I}
    (c : (stdSimplex.{w}.obj k.unop).obj l) (a : ((overNerve.{w} I).obj i).obj k) :
    ((HoLim.cyl.{w} (J := I) l.unop).obj i).obj l :=
  (Prod.mk (((overNerve.{w} I).obj i).map (stdSimplex.objEquiv c).op a)
    (stdSimplex.objEquiv.symm (𝟙 l.unop)) :
    ((overNerve.{w} I).obj i).obj l × (stdSimplex.{max u₁ v₁ w}.obj l.unop).obj l)

def zetaAt {r : SimplexCategory}
    (ζ : StableAdams.ArithmeticFractureSquare.Totalization.cyl.{max u₁ v₁ w}.obj r ⟶ W.flip ⋙ holim I)
    (i : I) {k : SimplexCategoryᵒᵖ} (a : ((overNerve.{w} I).obj i).obj k)
    (b : (stdSimplex.{max u₁ v₁ w}.obj r).obj k) :
    StableAdams.ArithmeticFractureSquare.Totalization.cyl.{w}.obj k.unop ⟶ W.obj i where
  app s :=
    { app := fun l => TypeCat.ofHom fun cd =>
        ((((ζ.app s).app l (pairT cd.1 b cd.2)).app i).app l (pairN cd.1 a)).down
      naturality := fun l l' f => ConcreteCategory.hom_ext _ _ fun cd => by
        have h1 : (ζ.app s).app l' (((StableAdams.ArithmeticFractureSquare.Totalization.cyl.{max u₁ v₁ w}.obj r).obj s).map f
            (pairT cd.1 b cd.2)) = ((W.flip ⋙ holim I).obj s).map f ((ζ.app s).app l (pairT cd.1 b cd.2)) :=
          ConcreteCategory.congr_hom ((ζ.app s).naturality f) (pairT cd.1 b cd.2)
        have h2 := ConcreteCategory.congr_hom
          ((((ζ.app s).app l (pairT cd.1 b cd.2)).app i).naturality f) (pairN cd.1 a)
        change ((((ζ.app s).app l' (((StableAdams.ArithmeticFractureSquare.Totalization.cyl.{max u₁ v₁ w}.obj r).obj s).map f
            (pairT cd.1 b cd.2))).app i).app l' _).down = _
        rw [h1]
        exact congrArg ULift.down h2 }
  naturality s s' α := NatTrans.ext (funext fun l => ConcreteCategory.hom_ext _ _ fun cd => by
    have h : (ζ.app s').app l (((StableAdams.ArithmeticFractureSquare.Totalization.cyl.{max u₁ v₁ w}.obj r).map α).app l
        (pairT cd.1 b cd.2)) = ((W.flip ⋙ holim I).map α).app l ((ζ.app s).app l (pairT cd.1 b cd.2)) :=
      ConcreteCategory.congr_hom (NatTrans.congr_app (ζ.naturality α) l) (pairT cd.1 b cd.2)
    change ((((ζ.app s').app l (((StableAdams.ArithmeticFractureSquare.Totalization.cyl.{max u₁ v₁ w}.obj r).map α).app l
        (pairT cd.1 b cd.2))).app i).app l (pairN cd.1 a)).down = _
    rw [h]
    rfl)

def toL {r : SimplexCategory}
    (ζ : StableAdams.ArithmeticFractureSquare.Totalization.cyl.{max u₁ v₁ w}.obj r ⟶ W.flip ⋙ holim I) :
    HoLim.cyl.{w} (J := I) r ⟶ lift (W ⋙ Tot.{w}) where
  app i :=
    { app := fun k => TypeCat.ofHom fun (ab : ((HoLim.cyl.{w} (J := I) r).obj i).obj k) =>
        (ULift.up (zetaAt ζ i ab.1 ab.2) : ((lift (W ⋙ Tot.{w})).obj i).obj k)
      naturality := fun k k' f => ConcreteCategory.hom_ext _ _ fun ab => by
        refine ULift.ext ?_
        change ((_ : StableAdams.ArithmeticFractureSquare.Totalization.cyl.{w}.obj k'.unop ⟶ W.obj i)) = _
        ext s l : 2
        rfl }
  naturality i i' g := NatTrans.ext (funext fun k => ConcreteCategory.hom_ext _ _
    fun (ab : ((HoLim.cyl.{w} (J := I) r).obj i).obj k) => by
    refine ULift.ext ?_
    change ((_ : StableAdams.ArithmeticFractureSquare.Totalization.cyl.{w}.obj k.unop ⟶ W.obj i')) = _
    ext s l : 2
    refine ConcreteCategory.hom_ext _ _ fun cd => ?_
    have h : ((((ζ.app s).app l (pairT cd.1 ab.2 cd.2)).app i').app l)
        ((((HoLim.cyl.{w} (J := I) l.unop).map g).app l) (pairN cd.1 ab.1)) =
        (((lift (W.flip.obj s)).map g).app l)
          ((((ζ.app s).app l (pairT cd.1 ab.2 cd.2)).app i).app l (pairN cd.1 ab.1)) :=
      ConcreteCategory.congr_hom
        (NatTrans.congr_app (((ζ.app s).app l (pairT cd.1 ab.2 cd.2)).naturality g) l)
        (pairN cd.1 ab.1)
    exact congrArg ULift.down h)

lemma toL_toR {r : SimplexCategory} (η : HoLim.cyl.{w} (J := I) r ⟶ lift (W ⋙ Tot.{w})) :
    toL (toR η) = η := by
  refine NatTrans.ext (funext fun i => NatTrans.ext (funext fun k => ConcreteCategory.hom_ext _ _
    fun (ab : ((HoLim.cyl.{w} (J := I) r).obj i).obj k) => ?_))
  refine ULift.ext ?_
  change ((_ : StableAdams.ArithmeticFractureSquare.Totalization.cyl.{w}.obj k.unop ⟶ W.obj i)) = _
  ext s l : 2
  refine ConcreteCategory.hom_ext _ _ fun cd => ?_
  have h1 : (η.app i).app l (((HoLim.cyl.{w} (J := I) r).obj i).map (stdSimplex.objEquiv cd.1).op ab) =
      ((lift (W ⋙ Tot.{w})).obj i).map (stdSimplex.objEquiv cd.1).op ((η.app i).app k ab) :=
    ConcreteCategory.congr_hom ((η.app i).naturality _) ab
  change (((η.app i).app l (((HoLim.cyl.{w} (J := I) r).obj i).map (stdSimplex.objEquiv cd.1).op ab)).down.app
    s).app l (pairR (pairN cd.1 ab.1) (pairT cd.1 ab.2 cd.2).2) = _
  rw [h1]
  change ((((η.app i).app k ab).down.app s).app l)
    (((SSet.stdSimplex.map (SSet.stdSimplex.objEquiv cd.1) ▷ SSet.stdSimplex.obj s).app l)
      (pairR (pairN cd.1 ab.1) (pairT cd.1 ab.2 cd.2).2)) = _
  congr 1
  refine Prod.ext (sx_comp_id cd.1) ?_
  change trS ((SSet.stdSimplex.obj s).map (SSet.stdSimplex.objEquiv
    (SSet.stdSimplex.objEquiv.symm (𝟙 l.unop) : (SSet.stdSimplex.{max u₁ v₁ w}.obj l.unop).obj l)).op
    (trS cd.2)) = cd.2
  rw [sx_map_idS, trS_trS]

lemma toR_toL {r : SimplexCategory}
    (ζ : StableAdams.ArithmeticFractureSquare.Totalization.cyl.{max u₁ v₁ w}.obj r ⟶ W.flip ⋙ holim I) :
    toR (toL ζ) = ζ := by
  refine NatTrans.ext (funext fun s => NatTrans.ext (funext fun k => ConcreteCategory.hom_ext _ _
    fun (bd : ((StableAdams.ArithmeticFractureSquare.Totalization.cyl.{max u₁ v₁ w}.obj r).obj s).obj k) => ?_))
  refine NatTrans.ext (funext fun i => NatTrans.ext (funext fun l => ConcreteCategory.hom_ext _ _
    fun (ac : ((HoLim.cyl.{w} (J := I) k.unop).obj i).obj l) => ?_))
  have h : (ζ.app s).app l (((StableAdams.ArithmeticFractureSquare.Totalization.cyl.{max u₁ v₁ w}.obj r).obj s).map
      (stdSimplex.objEquiv ac.2).op bd) =
      ((W.flip ⋙ holim I).obj s).map (stdSimplex.objEquiv ac.2).op ((ζ.app s).app k bd) :=
    ConcreteCategory.congr_hom ((ζ.app s).naturality _) bd
  change ULift.up ((((ζ.app s).app l (((StableAdams.ArithmeticFractureSquare.Totalization.cyl.{max u₁ v₁ w}.obj r).obj s).map
      (stdSimplex.objEquiv ac.2).op bd)).app i).app l
      (pairN (stdSimplex.objEquiv.symm (𝟙 l.unop)) ac.1)).down = _
  rw [h]
  have hY : ((HoLim.cylMap.{w} (J := I) (stdSimplex.objEquiv ac.2)).app i).app l
      (pairN (stdSimplex.objEquiv.symm (𝟙 l.unop)) ac.1) = ac :=
    Prod.ext (sx_map_idS _ ac.1) (sx_comp_id ac.2)
  change ULift.up ((((((ζ.app s).app k bd).app i).app l)
    (((HoLim.cylMap.{w} (J := I) (stdSimplex.objEquiv ac.2)).app i).app l
      (pairN (stdSimplex.objEquiv.symm (𝟙 l.unop)) ac.1))).down) = _
  rw [hY]
  rfl

variable (W) in
/-- **The mixed Fubini isomorphism** `holim_I (Tot ∘ W) ≅ Tot (holim_I ∘ W.flip)`. -/
def holimTotIso : (holim I).obj (W ⋙ Tot.{w}) ≅ Tot.{max u₁ v₁ w}.obj (W.flip ⋙ holim I) :=
  NatIso.ofComponents (fun _ => Equiv.toIso
    { toFun := fun η => toR η
      invFun := fun ζ => toL ζ
      left_inv := fun η => toL_toR η
      right_inv := fun ζ => toR_toL ζ })
    (fun _ => rfl)

lemma holimTotIso_naturality {W' : I ⥤ CosimplicialObject SSet.{w}} (e : W ⟶ W') :
    (holim I).map (Functor.whiskerRight e Tot.{w}) ≫ (holimTotIso W').hom =
      (holimTotIso W).hom ≫
        Tot.{max u₁ v₁ w}.map (Functor.whiskerRight ((flipFunctor _ _ _).map e) (holim I)) :=
  rfl

end HolimTot

end StableAdams.EtaleHomotopyType
