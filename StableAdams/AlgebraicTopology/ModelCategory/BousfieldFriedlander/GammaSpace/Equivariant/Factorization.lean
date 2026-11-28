module

public import StableAdams.AlgebraicTopology.ModelCategory.BousfieldFriedlander.GammaSpace.Equivariant.FreeRelativeCells
public import StableAdams.AlgebraicTopology.ModelCategory.ProjectiveCells
import Mathlib.Tactic.Lemma
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The pointed group model: functorial factorizations

Functorial
factorizations in `Action PtSSet G` of every equivariant pointed map as

* a pointed `G`-cofibration (mono with free action off the image) followed by an equivariant
  map whose underlying map is a trivial Kan fibration (`gFactCof`);
* a weak pointed `G`-cofibration followed by an underlying Kan fibration (`gFactTriv`).

They are the projective small-object factorizations of `BG`-diagrams (`StableAdams.SectionedFibrationClassification.ProjModel`),
evaluated at the object of `BG` and pointed by the image of the source basepoint; the left factors
are free relative cells by `GC_of_projCof`.
-/

open CategoryTheory Limits Opposite Simplicial StableAdams.GammaSpaceHomotopyTheory MorphismProperty HomotopicalAlgebra

universe u

namespace StableAdams.SectionedFibrationClassification.BFGamma.GroupModel

open SSet SSet.modelCategoryQuillen PointedSimplicialSetModel.PointedModel CommaRect

attribute [local instance] KanQuillen.modelCategory

variable {G : Type} [Group G]

/-- Equivariant pointed maps which are pointed `G`-cofibrations. -/
def GCofP : MorphismProperty (Action PtSSet.{u} G) := fun _ Y i => IsPtGCof Y i.hom

/-- Equivariant maps with underlying trivial fibration. -/
def UTFib : MorphismProperty (Action PtSSet.{u} G) := fun _ _ p => tfibP p.hom

/-- Weak pointed `G`-cofibrations. -/
def GTCofP : MorphismProperty (Action PtSSet.{u} G) := fun _ Y i => IsPtGCof Y i.hom ∧ weP i.hom

/-- Equivariant maps with underlying Kan fibration. -/
def UFib : MorphismProperty (Action PtSSet.{u} G) := fun _ _ p => fibP p.hom

/-- Arrows of pointed `G`-objects as arrows of `BG`-diagrams. -/
noncomputable abbrev dArr : Arrow (Action PtSSet.{u} G) ⥤ Arrow (BG.{u} G ⥤ SSet.{u}) :=
  ((U (G := G)) ⋙ (eqv (G := G)).functor).mapArrow

section Pointing

variable {Q₁ Q₂ : MorphismProperty (BG.{u} G ⥤ SSet.{u})} (F : FunctorialFactorizationData Q₁ Q₂)

/-- The intermediate diagram. -/
noncomputable abbrev Wd (f : Arrow (Action PtSSet.{u} G)) : BG.{u} G ⥤ SSet.{u} :=
  F.Z.obj ((dArr (G := G)).obj f)

/-- Its basepoint, the image of the source basepoint. -/
noncomputable abbrev zpt (f : Arrow (Action PtSSet.{u} G)) : ((Wd F f).obj st) _⦋0⦌ :=
  ((F.i.app ((dArr (G := G)).obj f)).app st).app (op ⦋0⦌) ((f.left.V.obj (op ⦋0⦌)).point)

/-- The intermediate pointed simplicial set. -/
noncomputable abbrev ZV (f : Arrow (Action PtSSet.{u} G)) : PtSSet.{u} :=
  ofSSet ((Wd F f).obj st) (zpt F f)

/-- `toSSet (ZV f) ≅ Wd f (st)`. -/
noncomputable abbrev eZ (f : Arrow (Action PtSSet.{u} G)) := ofSSetIso ((Wd F f).obj st) (zpt F f)

lemma i_point_n (f : Arrow (Action PtSSet.{u} G)) (n : SimplexCategoryᵒᵖ) :
    ((F.i.app ((dArr (G := G)).obj f)).app st).app n (f.left.V.obj n).point =
      ((ZV F f).obj n).point := by
  rw [point_eq f.left.V n]
  exact NatTrans.naturality_apply ((F.i.app ((dArr (G := G)).obj f)).app st) (toZero n) _

lemma zpt_act (f : Arrow (Action PtSSet.{u} G)) (g : G) :
    ((Wd F f).map (gh g)).app (op ⦋0⦌) (zpt F f) = zpt F f := by
  have h := ConcreteCategory.congr_hom (NatTrans.congr_app
    ((F.i.app ((dArr (G := G)).obj f)).naturality (gh g)) (op ⦋0⦌))
    ((f.left.V.obj (op ⦋0⦌)).point)
  refine h.symm.trans ?_
  change ((F.i.app ((dArr (G := G)).obj f)).app st).app (op ⦋0⦌)
    (((f.left.ρ g).asHom.app (op ⦋0⦌)).toFun ((f.left.V.obj (op ⦋0⦌)).point)) = _
  rw [((f.left.ρ g).asHom.app (op ⦋0⦌)).map_point]

lemma act_point (f : Arrow (Action PtSSet.{u} G)) (g : G) (n : SimplexCategoryᵒᵖ) :
    ((eZ F f).hom ≫ (Wd F f).map (gh g) ≫ (eZ F f).inv).app n ((ZV F f).obj n).point =
      ((ZV F f).obj n).point := by
  change ((Wd F f).map (gh g)).app n (((Wd F f).obj st).map (toZero n) (zpt F f)) =
    ((Wd F f).obj st).map (toZero n) (zpt F f)
  refine (NatTrans.naturality_apply ((Wd F f).map (gh g)) (toZero n) _).trans ?_
  rw [zpt_act]

/-- The action on the intermediate object. -/
noncomputable def ρZ (f : Arrow (Action PtSSet.{u} G)) (g : G) : ZV F f ⟶ ZV F f :=
  liftHom ((eZ F f).hom ≫ (Wd F f).map (gh g) ≫ (eZ F f).inv) (act_point F f g)

lemma toSSet_ρZ (f : Arrow (Action PtSSet.{u} G)) (g : G) :
    PtSSet.toSSet.map (ρZ F f g) = (eZ F f).hom ≫ (Wd F f).map (gh g) ≫ (eZ F f).inv :=
  toSSet_map_liftHom _ _

lemma gh_one : (gh (1 : G) : (st : BG.{u} G) ⟶ st) = 𝟙 _ := rfl

lemma gh_mul (g h : G) : (gh (g * h) : (st : BG.{u} G) ⟶ st) = gh h ≫ gh g := rfl

/-- The intermediate pointed `G`-object. -/
noncomputable def ZA (f : Arrow (Action PtSSet.{u} G)) : Action PtSSet.{u} G where
  V := ZV F f
  ρ := { toFun := fun g => .of (ρZ F f g)
         map_one' := End.ext (ext_of_toSSet (by
           rw [toSSet_ρZ, gh_one, CategoryTheory.Functor.map_id]
           rfl))
         map_mul' := fun g h => End.ext (ext_of_toSSet (by
           rw [toSSet_ρZ, gh_mul, CategoryTheory.Functor.map_comp, End.mul_asHom,
             Functor.map_comp, toSSet_ρZ, toSSet_ρZ]
           rfl)) }

/-- The first factor. -/
noncomputable def iA (f : Arrow (Action PtSSet.{u} G)) : f.left ⟶ ZA F f where
  hom := liftHom ((F.i.app ((dArr (G := G)).obj f)).app st ≫ (eZ F f).inv) (i_point_n F f)
  comm g := ext_of_toSSet (NatTrans.ext (funext fun n => ConcreteCategory.hom_ext _ _ fun x =>
    ConcreteCategory.congr_hom (NatTrans.congr_app
      ((F.i.app ((dArr (G := G)).obj f)).naturality (gh g)) n) x))

lemma p_point_n (f : Arrow (Action PtSSet.{u} G)) (n : SimplexCategoryᵒᵖ) :
    ((eZ F f).hom ≫ (F.p.app ((dArr (G := G)).obj f)).app st).app n ((ZV F f).obj n).point =
      (f.right.V.obj n).point := by
  change ((F.p.app ((dArr (G := G)).obj f)).app st).app n
    (((Wd F f).obj st).map (toZero n) (zpt F f)) = _
  refine (NatTrans.naturality_apply ((F.p.app ((dArr (G := G)).obj f)).app st) (toZero n) _).trans ?_
  have : ((F.p.app ((dArr (G := G)).obj f)).app st).app (op ⦋0⦌) (zpt F f) =
      (f.right.V.obj (op ⦋0⦌)).point := by
    have h := ConcreteCategory.congr_hom (NatTrans.congr_app (NatTrans.congr_app
      (F.fac_app (f := (dArr (G := G)).obj f)) st) (op ⦋0⦌)) ((f.left.V.obj (op ⦋0⦌)).point)
    exact h.trans ((f.hom.hom.app _).map_point)
  change (f.right.V.map (toZero n)).toFun _ = _
  rw [this]; exact (point_eq f.right.V n).symm

/-- The second factor. -/
noncomputable def pA (f : Arrow (Action PtSSet.{u} G)) : ZA F f ⟶ f.right where
  hom := liftHom ((eZ F f).hom ≫ (F.p.app ((dArr (G := G)).obj f)).app st) (p_point_n F f)
  comm g := ext_of_toSSet (NatTrans.ext (funext fun n => ConcreteCategory.hom_ext _ _ fun x =>
    ConcreteCategory.congr_hom (NatTrans.congr_app
      ((F.p.app ((dArr (G := G)).obj f)).naturality (gh g)) n) x))

lemma Zmap_point_n {f g : Arrow (Action PtSSet.{u} G)} (φ : f ⟶ g) (n : SimplexCategoryᵒᵖ) :
    ((eZ F f).hom ≫ (F.Z.map ((dArr (G := G)).map φ)).app st ≫ (eZ F g).inv).app n
      ((ZV F f).obj n).point = ((ZV F g).obj n).point := by
  change ((F.Z.map ((dArr (G := G)).map φ)).app st).app n
    (((Wd F f).obj st).map (toZero n) (zpt F f)) = ((Wd F g).obj st).map (toZero n) (zpt F g)
  refine (NatTrans.naturality_apply ((F.Z.map ((dArr (G := G)).map φ)).app st) (toZero n) _).trans ?_
  congr 1
  change ((F.Z.map ((dArr (G := G)).map φ)).app st).app _ (((F.i.app _).app st).app _ _) =
    ((F.i.app _).app st).app _ _
  rw [← (φ.left.hom.app (op ⦋0⦌)).map_point]
  exact (ConcreteCategory.congr_hom (NatTrans.congr_app (NatTrans.congr_app
    (F.i.naturality ((dArr (G := G)).map φ)) st) (op ⦋0⦌)) _).symm

/-- The map of intermediate objects. -/
noncomputable def Zmap {f g : Arrow (Action PtSSet.{u} G)} (φ : f ⟶ g) : ZA F f ⟶ ZA F g where
  hom := liftHom ((eZ F f).hom ≫ (F.Z.map ((dArr (G := G)).map φ)).app st ≫ (eZ F g).inv)
    (Zmap_point_n F φ)
  comm γ := ext_of_toSSet (NatTrans.ext (funext fun n => ConcreteCategory.hom_ext _ _ fun x =>
    ConcreteCategory.congr_hom (NatTrans.congr_app
      ((F.Z.map ((dArr (G := G)).map φ)).naturality (gh γ)) n) x))

/-- The functor of intermediate objects. -/
noncomputable def ZFun : Arrow (Action PtSSet.{u} G) ⥤ Action PtSSet.{u} G where
  obj f := ZA F f
  map φ := Zmap F φ
  map_id f := Action.Hom.ext (NatTrans.ext (funext fun n => Pointed.Hom.ext (funext fun x => by
    change ((F.Z.map ((dArr (G := G)).map (𝟙 f))).app st).app n x = x
    rw [CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id]; rfl)))
  map_comp φ ψ := Action.Hom.ext (NatTrans.ext (funext fun n => Pointed.Hom.ext (funext fun x => by
    change ((F.Z.map ((dArr (G := G)).map (φ ≫ ψ))).app st).app n x =
      ((F.Z.map ((dArr (G := G)).map ψ)).app st).app n
        (((F.Z.map ((dArr (G := G)).map φ)).app st).app n x)
    rw [CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_comp]; rfl)))

/-- The first natural map. -/
noncomputable def iNat : Arrow.leftFunc ⟶ ZFun F where
  app f := iA F f
  naturality {f g} φ := Action.Hom.ext (NatTrans.ext (funext fun n => Pointed.Hom.ext (funext
    fun x => ConcreteCategory.congr_hom (NatTrans.congr_app (NatTrans.congr_app
      (F.i.naturality ((dArr (G := G)).map φ)) st) n) x)))

/-- The second natural map. -/
noncomputable def pNat : ZFun F ⟶ Arrow.rightFunc where
  app f := pA F f
  naturality {f g} φ := Action.Hom.ext (NatTrans.ext (funext fun n => Pointed.Hom.ext (funext
    fun x => ConcreteCategory.congr_hom (NatTrans.congr_app (NatTrans.congr_app
      (F.p.naturality ((dArr (G := G)).map φ)) st) n) x)))

lemma fac_nat : iNat F ≫ pNat F = Arrow.leftToRight := by
  ext f : 2
  exact Action.Hom.ext (NatTrans.ext (funext fun n => Pointed.Hom.ext (funext fun x =>
    ConcreteCategory.congr_hom (NatTrans.congr_app (NatTrans.congr_app
      (F.fac_app (f := (dArr (G := G)).obj f)) st) n) x)))

lemma iA_gcof (f : Arrow (Action PtSSet.{u} G)) (h : GC (F.i.app ((dArr (G := G)).obj f))) :
    IsPtGCof (ZA F f) (iA F f).hom :=
  ⟨(PtSSet.mono_iff_injective _).2 fun K => (h K).1, fun K y hy g hg => (h K).2 y hy g hg⟩

lemma toSSet_pA (f : Arrow (Action PtSSet.{u} G)) :
    PtSSet.toSSet.map (pA F f).hom = (F.p.app ((dArr (G := G)).obj f)).app st := rfl

lemma toSSet_iA (f : Arrow (Action PtSSet.{u} G)) :
    PtSSet.toSSet.map (iA F f).hom = (F.i.app ((dArr (G := G)).obj f)).app st := rfl

end Pointing

attribute [local instance] Cardinal.fact_isRegular_aleph0 Cardinal.orderBotAleph0OrdToType

/-- **Functorial (pointed `G`-cofibration, underlying trivial fibration) factorizations.** -/
noncomputable def gFactCof : FunctorialFactorizationData (GCofP (G := G)) (UTFib.{u} (G := G)) :=
  let F := functorialFactorizationData (Ibd (B := BG.{u} G)).rlp.llp (Ibd (B := BG.{u} G)).rlp
  { Z := ZFun F
    i := iNat F
    p := pNat F
    fac := fac_nat F
    hi := fun f => iA_gcof F f (GC_of_projCof _ (F.hi _))
    hp := fun f => by
      have h := (ProjModel.Fobj_Wobj_iff _).2 ((ProjModel.rlp_Ibd _).1 (F.hp ((dArr (G := G)).obj f)))
      exact ⟨h.1 st, (weP_iff _).2 (h.2 st)⟩ }

/-- **Functorial (weak pointed `G`-cofibration, underlying fibration) factorizations.** -/
noncomputable def gFactTriv : FunctorialFactorizationData (GTCofP (G := G)) (UFib.{u} (G := G)) :=
  let F := functorialFactorizationData (ProjModel.Jproj (B := BG.{u} G)).rlp.llp
    (ProjModel.Jproj (B := BG.{u} G)).rlp
  { Z := ZFun F
    i := iNat F
    p := pNat F
    fac := fac_nat F
    hi := fun f => ⟨iA_gcof F f (GC_of_projCof _ (ProjModel.Jproj_llp_le_Ibd_llp _
        (F.hi ((dArr (G := G)).obj f)))),
      (weP_iff _).2 (ProjModel.Jproj_llp_le_Wobj _ (F.hi ((dArr (G := G)).obj f)) st)⟩
    hp := fun f => ((ProjModel.rlp_Jproj _).1 (F.hp ((dArr (G := G)).obj f))) st }

end StableAdams.SectionedFibrationClassification.BFGamma.GroupModel
