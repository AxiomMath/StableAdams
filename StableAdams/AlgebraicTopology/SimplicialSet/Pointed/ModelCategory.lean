module

public import StableAdams.AlgebraicTopology.SimplicialSet.Pointed.MappingObject.KanComplex
public import StableAdams.AlgebraicTopology.SimplicialSet.Pointed.Limits
public import StableAdams.AlgebraicTopology.ModelCategory.KanQuillen.ModelStructure
public import StableAdams.AlgebraicTopology.ModelCategory.BousfieldFriedlander.Localization.Rectification
import Mathlib.CategoryTheory.Limits.FunctorCategory.Finite
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar
import StableAdams.AlgebraicTopology.ModelCategory.KanQuillen.Properness
import StableAdams.AlgebraicTopology.SimplicialSet.Pointed.FilteredColimit
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The model structure on pointed simplicial sets

For `PtSSet = SimplicialObject Pointed`
and the selected Kan–Quillen classes
(`KanQuillen.modelCategory`):

* `modelCategory`: the model structure whose weak equivalences, fibrations and cofibrations are
  the maps whose underlying simplicial maps are geometric weak equivalences, Kan fibrations and
  monomorphisms (`weP_iff`, `fibP_iff`, `cofP_iff`);
* `functorialFactorizationCofTrivFib`, `functorialFactorizationTrivCofFib`: both factorizations
  are functorial (from any chosen functorial factorizations of simplicial sets);
* `isCofibrant`: every object is cofibrant;
* `isLeftProper`, `isRightProper`: the model is proper;
* `mapIncl_naturality`: the inclusion of the based mapping simplicial set `M(A, K)`
  (`PtSSet.mapObj`, `M(A,K)_m = Map_*(A ∧ Δ[m]₊, K)` with precomposition) into the internal hom of
  underlying simplicial sets is natural in `K`.
-/

open CategoryTheory Limits MorphismProperty HomotopicalAlgebra Simplicial MonoidalCategory
  MonoidalClosed Opposite SimplicialCategory

universe u

namespace StableAdams.GammaSpaceHomotopyTheory.PointedSimplicialSetModel.PointedModel

open PtSSet SSet SSet.modelCategoryQuillen

attribute [local instance] KanQuillen.modelCategory

/-! ### Underlying maps -/

lemma toSSet_map_app {X Y : PtSSet.{u}} (f : X ⟶ Y) (n : SimplexCategoryᵒᵖ) (x : X.obj n) :
    (toSSet.map f).app n x = (f.app n).toFun x := rfl

lemma ext_of_toSSet {X Y : PtSSet.{u}} {f g : X ⟶ Y} (h : toSSet.map f = toSSet.map g) :
    f = g := by
  refine NatTrans.ext (funext fun n => Pointed.Hom.ext (funext fun x => ?_))
  exact ConcreteCategory.congr_hom (NatTrans.congr_app h n) x

/-- A simplicial map preserving the degreewise basepoints, as a pointed map. -/
def liftHom {X Y : PtSSet.{u}} (g : toSSet.obj X ⟶ toSSet.obj Y)
    (hg : ∀ n, g.app n (X.obj n).point = (Y.obj n).point) : X ⟶ Y where
  app n := ⟨fun x => g.app n x, hg n⟩
  naturality m n θ := Pointed.Hom.ext (funext fun x => by
    change g.app n ((X.map θ).toFun x) = (Y.map θ).toFun (g.app m x)
    exact NatTrans.naturality_apply g θ x)

@[simp]
lemma toSSet_map_liftHom {X Y : PtSSet.{u}} (g : toSSet.obj X ⟶ toSSet.obj Y)
    (hg : ∀ n, g.app n (X.obj n).point = (Y.obj n).point) : toSSet.map (liftHom g hg) = g :=
  NatTrans.ext (funext fun _ => ConcreteCategory.hom_ext _ _ fun _ => rfl)

/-- The degeneracy `[n] ⟶ [0]`. -/
abbrev toZero (n : SimplexCategoryᵒᵖ) : op ⦋0⦌ ⟶ n := (SimplexCategory.const n.unop ⦋0⦌ 0).op

lemma toZero_comp {m n : SimplexCategoryᵒᵖ} (θ : m ⟶ n) : toZero m ≫ θ = toZero n :=
  Quiver.Hom.unop_inj (Subsingleton.elim _ _)

lemma point_eq (X : PtSSet.{u}) (n : SimplexCategoryᵒᵖ) :
    (X.obj n).point = (X.map (toZero n)).toFun (X.obj (op ⦋0⦌)).point :=
  ((X.map (toZero n)).map_point).symm

/-- A simplicial set with a vertex, as a pointed simplicial set. -/
def ofSSet (Z : SSet.{u}) (z : Z _⦋0⦌) : PtSSet.{u} where
  obj n := ⟨Z.obj n, Z.map (toZero n) z⟩
  map {m n} θ := ⟨fun x => Z.map θ x, by
    change Z.map θ (Z.map (toZero m) z) = Z.map (toZero n) z
    rw [← Functor.map_comp_apply, toZero_comp]⟩
  map_id n := Pointed.Hom.ext (funext fun x => by
    change Z.map (𝟙 n) x = x; simp)
  map_comp f g := Pointed.Hom.ext (funext fun x => by
    change Z.map (f ≫ g) x = Z.map g (Z.map f x); simp)

/-- Its underlying simplicial set is `Z`. -/
def ofSSetIso (Z : SSet.{u}) (z : Z _⦋0⦌) : toSSet.obj (ofSSet Z z) ≅ Z :=
  NatIso.ofComponents (fun _ => Iso.refl _) (fun _ => rfl)

lemma ofSSet_point_zero (Z : SSet.{u}) (z : Z _⦋0⦌) : ((ofSSet Z z).obj (op ⦋0⦌)).point = z := by
  change Z.map (toZero (op ⦋0⦌)) z = z
  rw [show toZero (op ⦋0⦌) = 𝟙 _ from Quiver.Hom.unop_inj (Subsingleton.elim _ _)]
  simp

/-! ### The classes -/

/-- Weak equivalences: underlying geometric weak equivalences. -/
abbrev weP : MorphismProperty PtSSet.{u} := (weakEquivalences SSet.{u}).inverseImage toSSet
/-- Fibrations: underlying Kan fibrations. -/
abbrev fibP : MorphismProperty PtSSet.{u} := (fibrations SSet.{u}).inverseImage toSSet
/-- Cofibrations: underlying monomorphisms. -/
abbrev cofP : MorphismProperty PtSSet.{u} := (cofibrations SSet.{u}).inverseImage toSSet

lemma weP_iff {X Y : PtSSet.{u}} (f : X ⟶ Y) : weP f ↔ SSetW.IsWeakEquivalence (toSSet.map f) :=
  Iff.rfl
lemma fibP_iff {X Y : PtSSet.{u}} (f : X ⟶ Y) : fibP f ↔ J.rlp (toSSet.map f) := Iff.rfl
lemma cofP_iff {X Y : PtSSet.{u}} (f : X ⟶ Y) : cofP f ↔ Mono (toSSet.map f) :=
  (monomorphisms.iff _)

lemma inverseImage_isStableUnderRetracts {D E : Type*} [Category D] [Category E]
    (P : MorphismProperty E) [P.IsStableUnderRetracts] (F : D ⥤ E) :
    (P.inverseImage F).IsStableUnderRetracts where
  of_retract R h := P.of_retract (R.map F) h

lemma weP_twoOutOfThree : (weP.{u}).HasTwoOutOfThreeProperty where
  comp_mem f g hf hg := by
    change weakEquivalences _ (toSSet.map (f ≫ g)); rw [Functor.map_comp]
    exact (weakEquivalences SSet).comp_mem _ _ hf hg
  of_postcomp f g hg hfg := by
    have : weakEquivalences SSet (toSSet.map f ≫ toSSet.map g) := by
      rw [← Functor.map_comp]; exact hfg
    exact (weakEquivalences SSet).of_postcomp _ _ hg this
  of_precomp f g hf hfg := by
    have : weakEquivalences SSet (toSSet.map f ≫ toSSet.map g) := by
      rw [← Functor.map_comp]; exact hfg
    exact (weakEquivalences SSet).of_precomp _ _ hf this

/-! ### Lifting -/

/-- Lifting problems of pointed maps reduce to their underlying simplicial lifting problems. -/
lemma hasLiftingProperty_of {A B X Y : PtSSet.{u}} (i : A ⟶ B) (p : X ⟶ Y)
    (h : HasLiftingProperty (toSSet.map i) (toSSet.map p)) : HasLiftingProperty i p := by
  refine ⟨fun {t b} sq => ?_⟩
  have sq' : CommSq (toSSet.map t) (toSSet.map i) (toSSet.map p) (toSSet.map b) :=
    ⟨by rw [← Functor.map_comp, sq.w, Functor.map_comp]⟩
  let l := sq'.lift
  have hl₁ : toSSet.map i ≫ l = toSSet.map t := sq'.fac_left
  have hl₂ : l ≫ toSSet.map p = toSSet.map b := sq'.fac_right
  have hpt : ∀ n, l.app n (B.obj n).point = (X.obj n).point := fun n => by
    rw [← (i.app n).map_point]
    change (toSSet.map i ≫ l).app n (A.obj n).point = _
    rw [hl₁]; exact (t.app n).map_point
  refine ⟨⟨⟨liftHom l hpt, ext_of_toSSet ?_, ext_of_toSSet ?_⟩⟩⟩
  · rw [Functor.map_comp, toSSet_map_liftHom, hl₁]
  · rw [Functor.map_comp, toSSet_map_liftHom, hl₂]

/-! ### Factorization -/

/-- A factorization of the underlying map gives a factorization of pointed maps. -/
noncomputable def factor {A B : PtSSet.{u}} (f : A ⟶ B) (W₁ W₂ : MorphismProperty SSet.{u})
    [W₁.RespectsIso] [W₂.RespectsIso] (F : MapFactorizationData W₁ W₂ (toSSet.map f)) :
    MapFactorizationData (W₁.inverseImage toSSet) (W₂.inverseImage toSSet) f := by
  let z := F.i.app (op ⦋0⦌) (A.obj (op ⦋0⦌)).point
  let Z := ofSSet F.Z z
  have hi : ∀ n, F.i.app n (A.obj n).point = (Z.obj n).point := fun n => by
    rw [point_eq A n]
    exact NatTrans.naturality_apply F.i (toZero n) _
  have hp : ∀ n, F.p.app n (Z.obj n).point = (B.obj n).point := fun n => by
    change F.p.app n (F.Z.map (toZero n) z) = _
    refine (NatTrans.naturality_apply F.p (toZero n) z).trans ?_
    have : F.p.app (op ⦋0⦌) z = (B.obj (op ⦋0⦌)).point := by
      change (F.i ≫ F.p).app _ _ = _
      rw [F.fac]; exact (f.app _).map_point
    change (B.map (toZero n)).toFun (F.p.app (op ⦋0⦌) z) = _
    rw [this]; exact (point_eq B n).symm
  let i' : A ⟶ Z := liftHom (F.i ≫ (ofSSetIso F.Z z).inv) hi
  let p' : Z ⟶ B := liftHom ((ofSSetIso F.Z z).hom ≫ F.p) hp
  have e₁ : toSSet.map i' = F.i ≫ (ofSSetIso F.Z z).inv := toSSet_map_liftHom _ hi
  have e₂ : toSSet.map p' = (ofSSetIso F.Z z).hom ≫ F.p := toSSet_map_liftHom _ hp
  refine ⟨Z, i', p', ext_of_toSSet ?_, ?_, ?_⟩
  · rw [Functor.map_comp, e₁, e₂, Category.assoc, Iso.inv_hom_id_assoc, F.fac]
  · change W₁ (toSSet.map i')
    rw [e₁]
    exact (W₁.cancel_right_of_respectsIso _ _).2 F.hi
  · change W₂ (toSSet.map p')
    rw [e₂]
    exact (W₂.cancel_left_of_respectsIso _ _).2 F.hp

/-! ### The model structure -/

section Model

lemma llp_respectsIso {D : Type*} [Category D] (T : MorphismProperty D) : T.llp.RespectsIso :=
  respectsIso_of_isStableUnderComposition fun _ _ f (_ : IsIso f) => llp_of_isIso _ f

lemma rlp_respectsIso {D : Type*} [Category D] (T : MorphismProperty D) : T.rlp.RespectsIso :=
  respectsIso_of_isStableUnderComposition fun _ _ f (_ : IsIso f) => rlp_of_isIso _ f

instance cof_respectsIso : (cofibrations SSet.{u}).RespectsIso := by
  rw [← llp_eq_of_wfs (cofibrations SSet) (trivialFibrations SSet)]; exact llp_respectsIso _
instance trivCof_respectsIso : (trivialCofibrations SSet.{u}).RespectsIso := by
  rw [← llp_eq_of_wfs (trivialCofibrations SSet) (fibrations SSet)]; exact llp_respectsIso _
instance fib_respectsIso : (fibrations SSet.{u}).RespectsIso := by
  rw [← rlp_eq_of_wfs (trivialCofibrations SSet) (fibrations SSet)]; exact rlp_respectsIso _
instance trivFib_respectsIso : (trivialFibrations SSet.{u}).RespectsIso := by
  rw [← rlp_eq_of_wfs (cofibrations SSet) (trivialFibrations SSet)]; exact rlp_respectsIso _

lemma hasFactorization_of (W₁ W₂ : MorphismProperty SSet.{u}) [W₁.RespectsIso] [W₂.RespectsIso]
    [HasFactorization W₁ W₂] :
    HasFactorization (W₁.inverseImage toSSet) (W₂.inverseImage toSSet) where
  nonempty_mapFactorizationData f :=
    ⟨factor f W₁ W₂ (MorphismProperty.factorizationData W₁ W₂ (toSSet.map f))⟩

lemma wfs_of (W₁ W₂ : MorphismProperty SSet.{u}) [W₁.RespectsIso] [W₂.RespectsIso]
    [IsWeakFactorizationSystem W₁ W₂] :
    IsWeakFactorizationSystem (W₁.inverseImage toSSet) (W₂.inverseImage toSSet) := by
  have : W₁.IsStableUnderRetracts := by
    rw [← llp_eq_of_wfs W₁ W₂]; infer_instance
  have : W₂.IsStableUnderRetracts := by
    rw [← rlp_eq_of_wfs W₁ W₂]; infer_instance
  have := hasFactorization_of W₁ W₂
  have := inverseImage_isStableUnderRetracts W₁ toSSet
  have := inverseImage_isStableUnderRetracts W₂ toSSet
  exact IsWeakFactorizationSystem.mk' _ _ fun i p hi hp =>
    hasLiftingProperty_of i p (hasLiftingProperty_of_wfs _ _ hi hp)

/-- Weak equivalences of pointed simplicial sets (underlying). -/
@[instance_reducible]
def categoryWithWeakEquivalences : CategoryWithWeakEquivalences PtSSet.{u} := ⟨weP⟩
/-- Fibrations of pointed simplicial sets (underlying Kan fibrations). -/
@[instance_reducible]
def categoryWithFibrations : CategoryWithFibrations PtSSet.{u} := ⟨fibP⟩
/-- Cofibrations of pointed simplicial sets (underlying monomorphisms). -/
@[instance_reducible]
def categoryWithCofibrations : CategoryWithCofibrations PtSSet.{u} := ⟨cofP⟩

attribute [local instance] categoryWithWeakEquivalences categoryWithFibrations
  categoryWithCofibrations

/-- **The model structure on pointed simplicial sets.** -/
@[instance_reducible]
noncomputable def modelCategory : ModelCategory PtSSet.{u} :=
  have : (weakEquivalences PtSSet.{u}).HasTwoOutOfThreeProperty := weP_twoOutOfThree
  have : IsWeakFactorizationSystem (cofibrations PtSSet.{u}) (trivialFibrations PtSSet.{u}) :=
    wfs_of (cofibrations SSet) (trivialFibrations SSet)
  have : IsWeakFactorizationSystem (trivialCofibrations PtSSet.{u}) (fibrations PtSSet.{u}) :=
    wfs_of (trivialCofibrations SSet) (fibrations SSet)
  ModelCategory.mk' PtSSet.{u}

end Model

/-! ### Functorial factorizations -/

section Functorial

variable {W₁ W₂ : MorphismProperty SSet.{u}} [W₁.RespectsIso] [W₂.RespectsIso]
  (F : FunctorialFactorizationData W₁ W₂)

namespace Fun

/-- The basepoint of the intermediate object. -/
noncomputable abbrev zpt (f : Arrow PtSSet.{u}) : (F.Z.obj (toSSet.mapArrow.obj f)) _⦋0⦌ :=
  (F.i.app (toSSet.mapArrow.obj f)).app (op ⦋0⦌) ((f.left.obj (op ⦋0⦌)).point)

/-- The intermediate pointed simplicial set. -/
noncomputable abbrev Zobj (f : Arrow PtSSet.{u}) : PtSSet.{u} :=
  ofSSet (F.Z.obj (toSSet.mapArrow.obj f)) (zpt F f)

noncomputable abbrev e (f : Arrow PtSSet.{u}) := ofSSetIso (F.Z.obj (toSSet.mapArrow.obj f)) (zpt F f)

lemma i_point (f : Arrow PtSSet.{u}) (n : SimplexCategoryᵒᵖ) :
    ((F.i.app (toSSet.mapArrow.obj f)) ≫ (e F f).inv).app n (f.left.obj n).point =
      ((Zobj F f).obj n).point := by
  change (F.i.app (toSSet.mapArrow.obj f)).app n (f.left.obj n).point = _
  rw [point_eq f.left n]
  exact NatTrans.naturality_apply (F.i.app (toSSet.mapArrow.obj f)) (toZero n) _

lemma p_point (f : Arrow PtSSet.{u}) (n : SimplexCategoryᵒᵖ) :
    ((e F f).hom ≫ F.p.app (toSSet.mapArrow.obj f)).app n ((Zobj F f).obj n).point =
      (f.right.obj n).point := by
  change (F.p.app (toSSet.mapArrow.obj f)).app n
    ((F.Z.obj (toSSet.mapArrow.obj f)).map (toZero n) (zpt F f)) = _
  refine (NatTrans.naturality_apply (F.p.app (toSSet.mapArrow.obj f)) (toZero n) _).trans ?_
  have : (F.p.app (toSSet.mapArrow.obj f)).app (op ⦋0⦌) (zpt F f) =
      (f.right.obj (op ⦋0⦌)).point := by
    change ((F.i.app _) ≫ (F.p.app _)).app _ _ = _
    rw [F.fac_app]; exact (f.hom.app _).map_point
  change (f.right.map (toZero n)).toFun _ = _
  rw [this]; exact (point_eq f.right n).symm

lemma Zmap_point {f g : Arrow PtSSet.{u}} (φ : f ⟶ g) (n : SimplexCategoryᵒᵖ) :
    ((e F f).hom ≫ F.Z.map (toSSet.mapArrow.map φ) ≫ (e F g).inv).app n ((Zobj F f).obj n).point =
      ((Zobj F g).obj n).point := by
  change (F.Z.map (toSSet.mapArrow.map φ)).app n
    ((F.Z.obj (toSSet.mapArrow.obj f)).map (toZero n) (zpt F f)) =
      (F.Z.obj (toSSet.mapArrow.obj g)).map (toZero n) (zpt F g)
  refine (NatTrans.naturality_apply _ (toZero n) _).trans ?_
  congr 1
  change (F.Z.map (toSSet.mapArrow.map φ)).app _ ((F.i.app _).app _ _) = (F.i.app _).app _ _
  rw [← (φ.left.app (op ⦋0⦌)).map_point]
  exact (ConcreteCategory.congr_hom
    (NatTrans.congr_app (F.i.naturality (toSSet.mapArrow.map φ)) (op ⦋0⦌)) _).symm

/-- The map of intermediate objects. -/
noncomputable def Zmap {f g : Arrow PtSSet.{u}} (φ : f ⟶ g) : Zobj F f ⟶ Zobj F g :=
  liftHom ((e F f).hom ≫ F.Z.map (toSSet.mapArrow.map φ) ≫ (e F g).inv) (Zmap_point F φ)

/-- The first component. -/
noncomputable def iApp (f : Arrow PtSSet.{u}) : f.left ⟶ Zobj F f :=
  liftHom (F.i.app (toSSet.mapArrow.obj f) ≫ (e F f).inv) (i_point F f)

lemma toSSet_map_iApp (f : Arrow PtSSet.{u}) :
    toSSet.map (iApp F f) = F.i.app (toSSet.mapArrow.obj f) ≫ (e F f).inv :=
  toSSet_map_liftHom _ _

/-- The second component. -/
noncomputable def pApp (f : Arrow PtSSet.{u}) : Zobj F f ⟶ f.right :=
  liftHom ((e F f).hom ≫ F.p.app (toSSet.mapArrow.obj f)) (p_point F f)

lemma toSSet_map_pApp (f : Arrow PtSSet.{u}) :
    toSSet.map (pApp F f) = (e F f).hom ≫ F.p.app (toSSet.mapArrow.obj f) :=
  toSSet_map_liftHom _ _

end Fun

open Fun in
/-- The functor of intermediate objects. -/
noncomputable def ZFunctor : Arrow PtSSet.{u} ⥤ PtSSet.{u} where
  obj f := Zobj F f
  map φ := Zmap F φ
  map_id f := NatTrans.ext (funext fun n => Pointed.Hom.ext (funext fun x => by
    change (F.Z.map (toSSet.mapArrow.map (𝟙 f))).app n x = x
    rw [CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id]; rfl))
  map_comp φ ψ := NatTrans.ext (funext fun n => Pointed.Hom.ext (funext fun x => by
    change (F.Z.map (toSSet.mapArrow.map (φ ≫ ψ))).app n x =
      (F.Z.map (toSSet.mapArrow.map ψ)).app n ((F.Z.map (toSSet.mapArrow.map φ)).app n x)
    rw [CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_comp]; rfl))

open Fun in
/-- The first natural map. -/
noncomputable def iNat : Arrow.leftFunc ⟶ ZFunctor F where
  app f := iApp F f
  naturality {f g} φ := NatTrans.ext (funext fun n => Pointed.Hom.ext (funext fun x =>
    ConcreteCategory.congr_hom (NatTrans.congr_app (F.i.naturality (toSSet.mapArrow.map φ)) n) x))

open Fun in
/-- The second natural map. -/
noncomputable def pNat : ZFunctor F ⟶ Arrow.rightFunc where
  app f := pApp F f
  naturality {f g} φ := NatTrans.ext (funext fun n => Pointed.Hom.ext (funext fun x =>
    ConcreteCategory.congr_hom (NatTrans.congr_app (F.p.naturality (toSSet.mapArrow.map φ)) n) x))

/-- **Functorial factorizations of pointed maps** from functorial factorizations of simplicial
sets. -/
noncomputable def functorialFactorization :
    FunctorialFactorizationData (W₁.inverseImage toSSet) (W₂.inverseImage toSSet) where
  Z := ZFunctor F
  i := iNat F
  p := pNat F
  fac := by
    ext f : 2
    exact NatTrans.ext (funext fun n => Pointed.Hom.ext (funext fun x =>
      ConcreteCategory.congr_hom (NatTrans.congr_app (F.fac_app (f := toSSet.mapArrow.obj f)) n) x))
  hi f := by
    change W₁ (toSSet.map (Fun.iApp F f))
    rw [Fun.toSSet_map_iApp]
    exact (W₁.cancel_right_of_respectsIso _ _).2 (F.hi _)
  hp f := by
    change W₂ (toSSet.map (Fun.pApp F f))
    rw [Fun.toSSet_map_pApp]
    exact (W₂.cancel_left_of_respectsIso _ _).2 (F.hp _)

end Functorial

/-- Both functorial factorizations of the pointed model (from those of simplicial sets). -/
noncomputable def functorialFactorizationCofTrivFib
    (F : FunctorialFactorizationData (cofibrations SSet.{u}) (trivialFibrations SSet.{u})) :
    FunctorialFactorizationData (cofP.{u}) ((fibrations SSet.{u} ⊓ weakEquivalences SSet).inverseImage
      toSSet) :=
  functorialFactorization F

noncomputable def functorialFactorizationTrivCofFib
    (F : FunctorialFactorizationData (trivialCofibrations SSet.{u}) (fibrations SSet.{u})) :
    FunctorialFactorizationData ((cofibrations SSet.{u} ⊓ weakEquivalences SSet).inverseImage
      toSSet) fibP.{u} :=
  functorialFactorization F

/-! ### Every object is cofibrant -/

/-- The one-point pointed simplicial set. -/
def ptPt : PtSSet.{u} := (Functor.const _).obj (Pointed.of PUnit.unit)

/-- The map from the point. -/
def fromPtPt (X : PtSSet.{u}) : ptPt.{u} ⟶ X where
  app n := ⟨fun _ => (X.obj n).point, rfl⟩
  naturality _ _ θ := Pointed.Hom.ext (funext fun _ => ((X.map θ).map_point).symm)

/-- `ptPt` is initial. -/
def isInitialPtPt : IsInitial ptPt.{u} :=
  IsInitial.ofUniqueHom fromPtPt
    (fun X f => NatTrans.ext (funext fun n => Pointed.Hom.ext (funext fun x => by
      cases x; exact (f.app n).map_point)))

lemma subsingleton_initial (n : SimplexCategoryᵒᵖ) : Subsingleton ((⊥_ PtSSet.{u}).obj n) := by
  let e : ⊥_ PtSSet.{u} ≅ ptPt := initialIsoIsInitial isInitialPtPt
  refine ⟨fun a b => ?_⟩
  have ha : (e.inv.app n).toFun ((e.hom.app n).toFun a) = a := by
    change ((e.hom ≫ e.inv).app n).toFun a = a; rw [e.hom_inv_id]; rfl
  have hb : (e.inv.app n).toFun ((e.hom.app n).toFun b) = b := by
    change ((e.hom ≫ e.inv).app n).toFun b = b; rw [e.hom_inv_id]; rfl
  have : (e.hom.app n).toFun a = (e.hom.app n).toFun b := Subsingleton.elim (α := PUnit) _ _
  rw [← ha, ← hb, this]

attribute [local instance] categoryWithWeakEquivalences categoryWithFibrations
  categoryWithCofibrations modelCategory

/-- **Every pointed simplicial set is cofibrant.** -/
theorem isCofibrant (X : PtSSet.{u}) : IsCofibrant X := by
  rw [isCofibrant_iff, HomotopicalAlgebra.cofibration_iff]
  change Mono (toSSet.map (initial.to X))
  rw [NatTrans.mono_iff_mono_app]
  intro n
  rw [CategoryTheory.mono_iff_injective]
  intro a b _
  have := subsingleton_initial.{u} n
  exact Subsingleton.elim (α := (⊥_ PtSSet.{u}).obj n) a b

/-! ### Properness -/

instance : PreservesColimitsOfShape WalkingSpan PtSSet.forgetPt.{u} :=
  preservesColimitsOfShape_of_natIso (NatIso.ofComponents (fun _ => Iso.refl _) (fun _ => rfl) :
    PointedLim.forgetUnder.{u} ≅ PtSSet.forgetPt)

instance : PreservesLimitsOfShape WalkingCospan PtSSet.forgetPt.{u} :=
  preservesLimitsOfShape_of_natIso (NatIso.ofComponents (fun _ => Iso.refl _) (fun _ => rfl) :
    forget Pointed.{u} ≅ PtSSet.forgetPt)

instance : PreservesColimitsOfShape WalkingSpan PtSSet.toSSet.{u} := by
  change PreservesColimitsOfShape WalkingSpan ((Functor.whiskeringRight _ _ _).obj PtSSet.forgetPt)
  infer_instance

instance : PreservesLimitsOfShape WalkingCospan PtSSet.toSSet.{u} := by
  change PreservesLimitsOfShape WalkingCospan ((Functor.whiskeringRight _ _ _).obj PtSSet.forgetPt)
  infer_instance

lemma lp_helper {A B X P : SSet.{u}} {t : A ⟶ B} {l : A ⟶ X} {r : B ⟶ P}
    {b : X ⟶ P} (h : IsPushout t l r b) (ht : weakEquivalences SSet t) (hl : cofibrations SSet l) :
    weakEquivalences SSet b := by
  have := (weakEquivalence_iff _).2 ht
  have := (cofibration_iff _).2 hl
  exact (weakEquivalence_iff _).1 (ProperModelDerivedPullback.IsLeftProper.weakEquivalence_of_isPushout h)

lemma rp_helper {P X Y B : SSet.{u}} {fst : P ⟶ X} {snd : P ⟶ Y} {f : X ⟶ B}
    {g : Y ⟶ B} (h : IsPullback fst snd f g) (hf : weakEquivalences SSet f)
    (hg : fibrations SSet g) : weakEquivalences SSet snd := by
  have := (weakEquivalence_iff _).2 hf
  have := (fibration_iff _).2 hg
  exact (weakEquivalence_iff _).1 (ProperModelDerivedPullback.IsRightProper.weakEquivalence_of_isPullback h)

/-- **The pointed model is left proper.** -/
theorem isLeftProper : ProperModelDerivedPullback.IsLeftProper PtSSet.{u} where
  weakEquivalence_of_isPushout {A B X P t l r b} h ht hl := by
    rw [HomotopicalAlgebra.weakEquivalence_iff] at ht ⊢
    rw [HomotopicalAlgebra.cofibration_iff] at hl
    exact lp_helper (h.map toSSet) ht hl

/-- **The pointed model is right proper.** -/
theorem isRightProper : ProperModelDerivedPullback.IsRightProper PtSSet.{u} where
  weakEquivalence_of_isPullback {P X Y B fst snd f g} h hf hg := by
    rw [HomotopicalAlgebra.weakEquivalence_iff] at hf ⊢
    rw [HomotopicalAlgebra.fibration_iff] at hg
    exact rp_helper (h.map toSSet) hf hg

/-! ### The based mapping complex -/

section Mapping

open PuncturedCellRetraction

variable (A : PtSSet.{u}) {K L : PtSSet.{u}} (p : K ⟶ L)

lemma mapIncl_naturality :
    mapIncl A K ≫ (ihom (toSSet.obj A)).map (toSSet.map p) =
      toSSet.map (mapObjMap (A := A) p) ≫ mapIncl A L := by
  ext m φ
  apply Functor.HomObj.ext
  funext k α
  ext a
  rfl

end Mapping

end StableAdams.GammaSpaceHomotopyTheory.PointedSimplicialSetModel.PointedModel
