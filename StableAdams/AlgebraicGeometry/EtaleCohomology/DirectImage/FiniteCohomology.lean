/-
Copyright (c) 2026 AxiomMath. All rights reserved.
-/
module

public import StableAdams.CategoryTheory.Sites.Hypercover.Verdier.RepresentableCochains
public import Mathlib.Algebra.Homology.DerivedCategory.Ext.Basic
public import Mathlib.Combinatorics.Quiver.ReflQuiver
public import Mathlib.RingTheory.WittVector.IsPoly
public import Mathlib.Tactic.ReduceModChar
public import StableAdams.AlgebraicGeometry.EtaleCohomology.InverseImage.Basic
import Mathlib.Algebra.Category.Grp.Zero
import Mathlib.Algebra.Homology.ShortComplex.ExactFunctor
import Mathlib.CategoryTheory.Adjunction.Additive
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar
import StableAdams.AlgebraicGeometry.EtaleCohomology.DirectImage.EtaleBaseChange
import StableAdams.AlgebraicGeometry.EtaleCohomology.DirectImage.EtaleRestrictionStalk
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The sheaf `ℤ_X`: global sections and inverse images

Let `f : X ⟶ Y` be a morphism of schemes. Write `T_X` for the terminal object `(X, 𝟙)` of
the small étale site and `ℤ_X = a(ℤ[y T_X])` for the free abelian sheaf on it (`freeSh`), so that
`Ext^n(ℤ_X, F)` is the étale cohomology of `F` in the existing `Ext.{w'}` model.

* `globalSectionsEquiv X F : (ℤ_X ⟶ F) ≃+ F(T_X)`: the global-section adjunction
  identification in degree `0` (sheafification ⊣ inclusion, free ⊣ forget, Yoneda);
  `globalSectionsEquiv_naturality`;
* `mono_etInvImage_map`: `f^* = etInvImage f` preserves monomorphisms, by stalks
  (`etInvImageStalkIso`) and Mathlib's conservative family of étale points;
* `termPullIso f : (etPull f).obj T_Y ≅ T_X`, `freePullIso f : f^* ℤ_Y ≅ ℤ_X` (Yoneda);
* for finite `f`, the direct image `f_*` preserves finite limits and finite colimits (instances);
* `extIsoPre`: precomposition with an isomorphism `A ≅ A'` gives `Ext^n(A', B) ≃+ Ext^n(A, B)`.
-/

noncomputable section

universe w' u

open CategoryTheory Limits Opposite AlgebraicGeometry GrothendieckTopology Abelian

namespace StableAdams.EtaleHomotopyType

namespace Constructible

open SheafCech

/-- **The terminal object** `(X, 𝟙)` of the small étale site. -/
abbrev etTerm (X : Scheme.{u}) : X.Etale :=
  MorphismProperty.Over.mk ⊤ (𝟙 X) (inferInstance : Etale (𝟙 X))

lemma etTerm_hom_ext {X : Scheme.{u}} {T : X.Etale} (a b : T ⟶ etTerm X) : a = b := by
  apply etale_hom_ext
  have ha : a.left ≫ 𝟙 X = T.hom := MorphismProperty.Over.w a
  have hb : b.left ≫ 𝟙 X = T.hom := MorphismProperty.Over.w b
  exact ((Category.comp_id _).symm.trans ha).trans ((Category.comp_id _).symm.trans hb).symm

/-- The constant abelian sheaf `ℤ_X = a(ℤ[y T_X])`. -/
abbrev freeTerm (X : Scheme.{u}) : Sheaf X.smallEtaleTopology AddCommGrpCat.{u} :=
  freeSh X.smallEtaleTopology (yoneda.obj (etTerm X))

/-- **Global sections in degree `0`**: `(ℤ_X ⟶ F) ≃+ F(T_X)`. -/
def globalSectionsEquiv (X : Scheme.{u}) (F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u}) :
    (freeTerm X ⟶ F) ≃+ F.obj.obj (op (etTerm X)) :=
  (homFreeShEquiv X.smallEtaleTopology (yoneda.obj (etTerm X)) F).trans
    (homFreeYonedaEquiv (etTerm X) F.obj)

lemma globalSectionsEquiv_apply (X : Scheme.{u}) (F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u})
    (a : freeTerm X ⟶ F) :
    globalSectionsEquiv X F a = (etaF X.smallEtaleTopology (yoneda.obj (etTerm X)) ≫ a.hom).app
      (op (etTerm X)) (gen (etTerm X)) := by
  change homFreeYonedaEquiv (etTerm X) F.obj (homFreeShEquiv _ _ F a) = _
  rw [homFreeYonedaEquiv_apply, homFreeShEquiv_apply]

/-- Naturality of the degree-`0` identification. -/
lemma globalSectionsEquiv_naturality (X : Scheme.{u})
    {F F' : Sheaf X.smallEtaleTopology AddCommGrpCat.{u}} (φ : F ⟶ F') (a : freeTerm X ⟶ F) :
    globalSectionsEquiv X F' (a ≫ φ) = φ.hom.app (op (etTerm X)) (globalSectionsEquiv X F a) := by
  rw [globalSectionsEquiv_apply, globalSectionsEquiv_apply]
  rfl

variable {X Y : Scheme.{u}} (f : X ⟶ Y)

/-- Stalks of `f^*` of a monomorphism are monomorphisms. -/
lemma mono_stalk_etInvImage_map {G G' : Sheaf Y.smallEtaleTopology AddCommGrpCat.{u}}
    (m : G ⟶ G') [Mono m] {Ω : Type u} [Field Ω] [IsSepClosed Ω] (xb : Spec (.of Ω) ⟶ X) :
    Mono ((X.pointSmallEtale xb).sheafFiber.map ((etInvImage f).map m)) := by
  have h := NatIso.naturality_1 (etInvImageStalkIso f xb) m
  change Mono ((etInvImage f ⋙ (X.pointSmallEtale xb).sheafFiber).map m)
  rw [← h]
  infer_instance

/-- `f^*` preserves monomorphisms (stalks). -/
theorem mono_etInvImage_map {G G' : Sheaf Y.smallEtaleTopology AddCommGrpCat.{u}} (m : G ⟶ G')
    [Mono m] : Mono ((etInvImage f).map m) := by
  have h := (Scheme.isConservativeFamilyOfPoints_pointSmallEtale' X).jointlyReflectMonomorphisms
    AddCommGrpCat.{u}
  refine @JointlyReflectMonomorphisms.mono _ _ _ _ _ _ h _ _ ((etInvImage f).map m) ?_
  intro Φ
  rcases Φ with ⟨_, ⟨s⟩⟩
  exact mono_stalk_etInvImage_map f m _

instance preservesMonomorphisms_etInvImage : (etInvImage f).PreservesMonomorphisms :=
  ⟨fun m _ => mono_etInvImage_map f m⟩

instance isLeftAdjoint_etInvImage : (etInvImage f).IsLeftAdjoint := (etInvImageAdj f).isLeftAdjoint

instance additive_etInvImage : (etInvImage f).Additive := (etInvImageAdj f).left_adjoint_additive

instance preservesHomology_etInvImage : (etInvImage f).PreservesHomology :=
  Functor.preservesHomology_of_preservesMonos_and_cokernels _

/-- **`f^*` is exact**: it preserves finite limits. -/
instance preservesFiniteLimits_etInvImage : PreservesFiniteLimits (etInvImage f) :=
  Functor.preservesFiniteLimits_of_preservesHomology _

instance preservesFiniteColimits_etInvImage : PreservesFiniteColimits (etInvImage f) :=
  Functor.preservesFiniteColimits_of_preservesHomology _

/-- `T_Y ×_Y X ≅ T_X`. -/
def termPullIso : (etPull f).obj (etTerm Y) ≅ etTerm X where
  hom := MorphismProperty.Over.homMk (pullback.snd (𝟙 Y) f) (Category.comp_id _)
  inv := MorphismProperty.Over.homMk
    (pullback.lift f (𝟙 X) ((Category.comp_id f).trans (Category.id_comp f).symm))
    (pullback.lift_snd _ _ _)
  hom_inv_id := by
    apply etale_hom_ext
    change pullback.snd (𝟙 Y) f ≫ pullback.lift f (𝟙 X) _ = 𝟙 _
    apply pullback.hom_ext
    · refine (Category.assoc _ _ _).trans ?_
      refine (congrArg (pullback.snd (𝟙 Y) f ≫ ·) (pullback.lift_fst _ _ _)).trans ?_
      exact (pullback.condition.symm.trans (Category.comp_id _)).trans (Category.id_comp _).symm
    · refine (Category.assoc _ _ _).trans ?_
      refine (congrArg (pullback.snd (𝟙 Y) f ≫ ·) (pullback.lift_snd _ _ _)).trans ?_
      exact (Category.comp_id _).trans (Category.id_comp _).symm
  inv_hom_id := etTerm_hom_ext _ _

lemma termPull_hom_inv (F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u})
    (x : F.obj.obj (op ((etPull f).obj (etTerm Y)))) :
    F.obj.map (termPullIso f).hom.op (F.obj.map (termPullIso f).inv.op x) = x := by
  rw [← ConcreteCategory.comp_apply, ← Functor.map_comp, ← op_comp, Iso.hom_inv_id, op_id,
    CategoryTheory.Functor.map_id, ConcreteCategory.id_apply]

lemma termPull_inv_hom (F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u})
    (x : F.obj.obj (op (etTerm X))) :
    F.obj.map (termPullIso f).inv.op (F.obj.map (termPullIso f).hom.op x) = x := by
  rw [← ConcreteCategory.comp_apply, ← Functor.map_comp, ← op_comp, Iso.inv_hom_id, op_id,
    CategoryTheory.Functor.map_id, ConcreteCategory.id_apply]

/-- Sections over `T_Y ×_Y X` and over `T_X`. -/
def termPullSecEquiv (F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u}) :
    ((directImage f AddCommGrpCat.{u}).obj F).obj.obj (op (etTerm Y)) ≃ F.obj.obj (op (etTerm X))
    where
  toFun x := F.obj.map (termPullIso f).inv.op x
  invFun x := F.obj.map (termPullIso f).hom.op x
  left_inv x := termPull_hom_inv f F x
  right_inv x := termPull_inv_hom f F x

/-- The natural bijection `(f^* ℤ_Y ⟶ F) ≃ (ℤ_X ⟶ F)`. -/
def freePullEquiv (F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u}) :
    ((etInvImage f).obj (freeTerm Y) ⟶ F) ≃ (freeTerm X ⟶ F) :=
  ((etInvImageAdj f).homEquiv _ _).trans
    ((globalSectionsEquiv Y ((directImage f AddCommGrpCat.{u}).obj F)).toEquiv.trans
      ((termPullSecEquiv f F).trans (globalSectionsEquiv X F).symm.toEquiv))

lemma freePullEquiv_apply (F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u})
    (a : (etInvImage f).obj (freeTerm Y) ⟶ F) :
    freePullEquiv f F a = (globalSectionsEquiv X F).symm (F.obj.map (termPullIso f).inv.op
      (globalSectionsEquiv Y ((directImage f AddCommGrpCat.{u}).obj F)
        ((etInvImageAdj f).homEquiv _ _ a))) := rfl

lemma freePullEquiv_naturality {F F' : Sheaf X.smallEtaleTopology AddCommGrpCat.{u}} (φ : F ⟶ F')
    (a : (etInvImage f).obj (freeTerm Y) ⟶ F) :
    freePullEquiv f F' (a ≫ φ) = freePullEquiv f F a ≫ φ := by
  apply (globalSectionsEquiv X F').injective
  rw [freePullEquiv_apply, freePullEquiv_apply, AddEquiv.apply_symm_apply,
    globalSectionsEquiv_naturality, AddEquiv.apply_symm_apply,
    Adjunction.homEquiv_naturality_right, globalSectionsEquiv_naturality]
  exact (NatTrans.naturality_apply φ.hom (termPullIso f).inv.op _).symm

/-- **`f^* ℤ_Y ≅ ℤ_X`**, by Yoneda from `freePullEquiv`. -/
def freePullIso : (etInvImage f).obj (freeTerm Y) ≅ freeTerm X :=
  (Coyoneda.fullyFaithful.preimageIso
    (NatIso.ofComponents (fun F => (freePullEquiv f F).toIso)
      (fun {F F'} φ => by
        ext a
        exact freePullEquiv_naturality f φ a))).unop.symm

/-- `freePullIso` represents `freePullEquiv`. -/
lemma freePullIso_inv_comp (F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u})
    (a : (etInvImage f).obj (freeTerm Y) ⟶ F) : (freePullIso f).inv ≫ a = freePullEquiv f F a := by
  change freePullEquiv f _ (𝟙 _) ≫ a = _
  rw [← freePullEquiv_naturality, Category.id_comp]

variable [IsFinite f]

instance preservesFiniteLimits_directImage_isFinite :
    PreservesFiniteLimits (directImage f AddCommGrpCat.{u}) :=
  Functor.preservesFiniteLimits_of_preservesHomology _

instance preservesFiniteColimits_directImage_isFinite :
    PreservesFiniteColimits (directImage f AddCommGrpCat.{u}) :=
  Functor.preservesFiniteColimits_of_preservesHomology _

variable [HasExt.{w'} (Sheaf X.smallEtaleTopology AddCommGrpCat.{u})]
  [HasExt.{w'} (Sheaf Y.smallEtaleTopology AddCommGrpCat.{u})]

/-- Precomposition with an isomorphism on `Ext`. -/
def extIsoPre {C : Type*} [Category C] [Abelian C] [HasExt.{w'} C] {A A' : C} (e : A ≅ A') (B : C)
    (n : ℕ) : Ext.{w'} A' B n ≃+ Ext.{w'} A B n where
  toFun x := (Ext.mk₀ e.hom).comp x (zero_add n)
  invFun x := (Ext.mk₀ e.inv).comp x (zero_add n)
  left_inv x := by
    simp only
    rw [Ext.mk₀_comp_mk₀_assoc, e.inv_hom_id, Ext.mk₀_id_comp]
  right_inv x := by
    simp only
    rw [Ext.mk₀_comp_mk₀_assoc, e.hom_inv_id, Ext.mk₀_id_comp]
  map_add' x y := by simp [Ext.comp_add]

end Constructible

end StableAdams.EtaleHomotopyType
