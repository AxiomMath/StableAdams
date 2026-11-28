/-
Copyright (c) 2026 AxiomMath. All rights reserved.
-/
module

public import StableAdams.Topology.Sheaves.DirectImage.FiniteFiberExact
public import StableAdams.AlgebraicGeometry.EtaleCohomology.DirectImage.FiniteCohomology
public import Mathlib.Topology.Sheaves.Abelian
public import StableAdams.Algebra.Homology.DerivedCategory.Ext.ExactRightAdjoint
public import Mathlib.Algebra.Category.Grp.Zero
public import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.EnoughInjectives
public import Mathlib.CategoryTheory.Adjunction.Additive
public import Mathlib.Tactic.Lemma
public import Mathlib.Topology.Sheaves.Points
public import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Cohomology of finite-fibre direct images of sheaves on spaces

For `f : X ⟶ Y` with `IsFiniteClosed f`, write `ℤ_X = a(ℤ[y ⊤])` (`topFree X`) for the free
abelian sheaf on the terminal open, so that `Ext^n(ℤ_X, F)` is the sheaf cohomology of `F` in
the `Ext.{w'}` model of `TopCat.Sheaf AddCommGrpCat X`.

* `OSh X = Sheaf (Opens.grothendieckTopology X) AddCommGrpCat` is `TopCat.Sheaf AddCommGrpCat X`,
  and `oPush f`, `oPull f`, `oAdj f` are **by `rfl`** Mathlib's `TopCat.Sheaf.pushforward`,
  `TopCat.Sheaf.pullback` and `TopCat.Sheaf.pullbackPushforwardAdjunction` (`oPush_eq`, ...);
* `mono_oPull_map`: `f^*` preserves monomorphisms, checked on Mathlib's conservative family of
  points `Opens.pointGrothendieckTopology x` through `Point.sheafFiberComapIso`; hence `f_*`
  preserves injectives (`injective_oPush`);
* `topSectionsEquiv X F : (ℤ_X ⟶ F) ≃+ F(⊤)`; `freePullIso f : f^* ℤ_Y ≅ ℤ_X` (Yoneda), whose
  underlying bijection is the restriction `F(f⁻¹ ⊤) = F(⊤)` (`topSectionsEquiv_freePullEquiv`);
* **`anExtEquiv f hf F n : Ext^n(ℤ_Y, f_* F) ≃+ Ext^n(ℤ_X, F)`** for every `n`, from the actual
  adjunction `TopCat.Sheaf.pullbackPushforwardAdjunction` through the generic
  `Constructible.extAdjEquiv` (exact `f_*`, mono-preserving `f^*`);
* `anExtEquiv_zero`: degree `0` is the restriction `(f_* F)(⊤) = F(f⁻¹ ⊤) → F(⊤)`;
  `anExtEquiv_naturality`: naturality in `F`; `anExtEquiv_unit`: the unit square.
-/

noncomputable section

universe w' u

open CategoryTheory Limits TopologicalSpace Opposite Topology AlgebraicGeometry Abelian

namespace StableAdams.EtaleHomotopyType

namespace FiniteAnalytic

open Constructible SheafCech

/-- Abelian sheaves on the opens of a space. -/
abbrev OSh (X : TopCat.{u}) : Type _ := Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u}

variable {X Y : TopCat.{u}} (f : X ⟶ Y)

/-- The direct image. -/
abbrev oPush : OSh X ⥤ OSh Y :=
  (Opens.map f).sheafPushforwardContinuous AddCommGrpCat.{u} (Opens.grothendieckTopology Y)
    (Opens.grothendieckTopology X)

/-- The inverse image. -/
abbrev oPull : OSh Y ⥤ OSh X :=
  (Opens.map f).sheafPullback AddCommGrpCat.{u} (Opens.grothendieckTopology Y)
    (Opens.grothendieckTopology X)

/-- The inverse/direct image adjunction. -/
abbrev oAdj : oPull f ⊣ oPush f :=
  (Opens.map f).sheafAdjunctionContinuous AddCommGrpCat.{u} (Opens.grothendieckTopology Y)
    (Opens.grothendieckTopology X)

lemma oPush_eq : TopCat.Sheaf.pushforward AddCommGrpCat.{u} f = oPush f := rfl
lemma oPull_eq : TopCat.Sheaf.pullback AddCommGrpCat.{u} f = oPull f := rfl
lemma oAdj_eq : oAdj f = oAdj f := rfl

/-- **`f^*` preserves monomorphisms**, on the conservative family of points. -/
theorem mono_oPull_map {G G' : OSh Y} (m : G ⟶ G') [Mono m] : Mono ((oPull f).map m) := by
  have h := (Opens.isConservativeFamilyOfPoints_pointsGrothendieckTopology X).jointlyReflectMonomorphisms
    AddCommGrpCat.{u}
  refine @JointlyReflectMonomorphisms.mono _ _ _ _ _ _ h _ _ ((oPull f).map m) ?_
  intro Φ
  have : InitiallySmall.{u} (Opens.map f ⋙ Φ.obj.fiber).Elements :=
    initiallySmall_of_essentiallySmall _
  have e := NatIso.naturality_1 (Φ.obj.sheafFiberComapIso (Opens.map f)
    (coverPreserving_opens_map f) AddCommGrpCat.{u}) m
  change Mono ((oPull f ⋙ Φ.obj.sheafFiber).map m)
  rw [← e]
  have : PreservesFiniteLimits ((Φ.obj.comap (Opens.map f)
      (coverPreserving_opens_map f)).sheafFiber (A := AddCommGrpCat.{u})) := inferInstance
  exact mono_comp' inferInstance (mono_comp' (Functor.map_mono _ m) inferInstance)

instance preservesMonomorphisms_oPull : (oPull f).PreservesMonomorphisms :=
  ⟨fun m _ => mono_oPull_map f m⟩

/-- **`f_*` preserves injectives.** -/
lemma injective_oPush (I : OSh X) (hI : Injective I) : Injective ((oPush f).obj I) :=
  (oAdj f).map_injective _ hI

instance additive_oPush : (oPush f).Additive :=
  Functor.additive_of_preserves_binary_products _

instance isLeftAdjoint_oPull : (oPull f).IsLeftAdjoint := (oAdj f).isLeftAdjoint

instance additive_oPull : (oPull f).Additive := (oAdj f).left_adjoint_additive

/-- **`f^*` is exact.** -/
instance preservesHomology_oPull : (oPull f).PreservesHomology :=
  Functor.preservesHomology_of_preservesMonos_and_cokernels _

instance preservesFiniteLimits_oPull : PreservesFiniteLimits (oPull f) :=
  Functor.preservesFiniteLimits_of_preservesHomology _

instance preservesFiniteColimits_oPull : PreservesFiniteColimits (oPull f) :=
  Functor.preservesFiniteColimits_of_preservesHomology _

/-- The free abelian sheaf `ℤ_X` on the terminal open. -/
abbrev topFree (X : TopCat.{u}) : OSh X :=
  freeSh (Opens.grothendieckTopology X) (yoneda.obj ⊤)

/-- **Global sections in degree `0`**: `(ℤ_X ⟶ F) ≃+ F(⊤)`. -/
def topSectionsEquiv (X : TopCat.{u}) (F : OSh X) :
    (topFree X ⟶ F) ≃+ F.1.obj (op ⊤) :=
  (homFreeShEquiv (Opens.grothendieckTopology X) (yoneda.obj ⊤) F).trans
    (homFreeYonedaEquiv ⊤ F.obj)

lemma topSectionsEquiv_apply (X : TopCat.{u}) (F : OSh X)
    (a : topFree X ⟶ F) :
    topSectionsEquiv X F a = (etaF (Opens.grothendieckTopology X) (yoneda.obj ⊤) ≫ a.hom).app
      (op ⊤) (gen ⊤) := by
  change homFreeYonedaEquiv ⊤ F.obj (homFreeShEquiv _ _ F a) = _
  rw [homFreeYonedaEquiv_apply, homFreeShEquiv_apply]

lemma topSectionsEquiv_naturality (X : TopCat.{u}) {F F' : OSh X}
    (φ : F ⟶ F') (a : topFree X ⟶ F) :
    topSectionsEquiv X F' (a ≫ φ) = φ.hom.app (op ⊤) (topSectionsEquiv X F a) := by
  rw [topSectionsEquiv_apply, topSectionsEquiv_apply]
  rfl

/-- `⊤ ≤ f⁻¹ ⊤`. -/
abbrev topIn : (⊤ : Opens X) ⟶ (Opens.map f).obj ⊤ := homOfLE fun _ _ => trivial

/-- `f⁻¹ ⊤ ≤ ⊤`. -/
abbrev topOut : (Opens.map f).obj ⊤ ⟶ (⊤ : Opens X) := homOfLE le_top

/-- Restricting back and forth between two opens is the identity. -/
lemma map_map_self (F : OSh X) {U V : Opens X} (i : U ⟶ V) (j : V ⟶ U)
    (x : ToType (F.obj.obj (op V))) : F.obj.map j.op (F.obj.map i.op x) = x := by
  rw [← ConcreteCategory.comp_apply, ← F.obj.map_comp, ← op_comp, Subsingleton.elim (j ≫ i) (𝟙 V),
    op_id, CategoryTheory.Functor.map_id, ConcreteCategory.id_apply]

/-- Sections of `f_* F` over `⊤` are sections of `F` over `⊤`. -/
def pushTopSecEquiv (F : OSh X) :
    ((oPush f).obj F).obj.obj (op ⊤) ≃ F.obj.obj (op ⊤) where
  toFun x := F.obj.map (topIn f).op x
  invFun x := F.obj.map (topOut f).op x
  left_inv x := map_map_self F (topIn f) (topOut f) x
  right_inv x := map_map_self F (topOut f) (topIn f) x

/-- The natural bijection `(f^* ℤ_Y ⟶ F) ≃ (ℤ_X ⟶ F)`. -/
def freePullEquiv (F : OSh X) :
    ((oPull f).obj (topFree Y) ⟶ F) ≃ (topFree X ⟶ F) :=
  ((oAdj f).homEquiv _ _).trans
    ((topSectionsEquiv Y ((oPush f).obj F)).toEquiv.trans
      ((pushTopSecEquiv f F).trans (topSectionsEquiv X F).symm.toEquiv))

lemma freePullEquiv_apply (F : OSh X)
    (a : (oPull f).obj (topFree Y) ⟶ F) :
    freePullEquiv f F a = (topSectionsEquiv X F).symm (F.1.map (topIn f).op
      (topSectionsEquiv Y ((oPush f).obj F)
        ((oAdj f).homEquiv _ _ a))) := rfl

lemma freePullEquiv_naturality {F F' : OSh X} (φ : F ⟶ F')
    (a : (oPull f).obj (topFree Y) ⟶ F) :
    freePullEquiv f F' (a ≫ φ) = freePullEquiv f F a ≫ φ := by
  apply (topSectionsEquiv X F').injective
  rw [freePullEquiv_apply, freePullEquiv_apply, AddEquiv.apply_symm_apply,
    topSectionsEquiv_naturality, AddEquiv.apply_symm_apply,
    Adjunction.homEquiv_naturality_right, topSectionsEquiv_naturality]
  exact (NatTrans.naturality_apply φ.hom (topIn f).op _).symm

/-- **`f^* ℤ_Y ≅ ℤ_X`**, by Yoneda from `freePullEquiv`. -/
def freePullIso : (oPull f).obj (topFree Y) ≅ topFree X :=
  (Coyoneda.fullyFaithful.preimageIso
    (NatIso.ofComponents (fun F => (freePullEquiv f F).toIso)
      (fun {F F'} φ => by
        ext a
        exact freePullEquiv_naturality f φ a))).unop.symm

lemma freePullIso_inv_comp (F : OSh X)
    (a : (oPull f).obj (topFree Y) ⟶ F) :
    (freePullIso f).inv ≫ a = freePullEquiv f F a := by
  change freePullEquiv f _ (𝟙 _) ≫ a = _
  rw [← freePullEquiv_naturality, Category.id_comp]

lemma topSectionsEquiv_freePullEquiv (F : OSh X)
    (a : (oPull f).obj (topFree Y) ⟶ F) :
    topSectionsEquiv X F (freePullEquiv f F a) = F.1.map (topIn f).op
      (topSectionsEquiv Y ((oPush f).obj F)
        ((oAdj f).homEquiv _ _ a)) :=
  AddEquiv.apply_symm_apply _ _

section ext

variable [HasExt.{w'} (OSh X)]
  [HasExt.{w'} (OSh Y)] (hf : IsFiniteClosed f)

omit [HasExt.{w'} (OSh X)] [HasExt.{w'} (OSh Y)] in
include hf in
lemma preservesHomology_oPush : (oPush f).PreservesHomology :=
  preservesHomology_pushforward f hf

omit [HasExt.{w'} (OSh X)] [HasExt.{w'} (OSh Y)] in
include hf in
lemma preservesFiniteLimits_pushforward : PreservesFiniteLimits (oPush f) :=
  have := preservesHomology_oPush f hf
  Functor.preservesFiniteLimits_of_preservesHomology _

omit [HasExt.{w'} (OSh X)] [HasExt.{w'} (OSh Y)] in
include hf in
lemma preservesFiniteColimits_pushforward : PreservesFiniteColimits (oPush f) :=
  have := preservesHomology_oPush f hf
  Functor.preservesFiniteColimits_of_preservesHomology _

/-- **Cohomology of a finite-fibre direct image**:
`Ext^n(ℤ_Y, f_* F) ≃+ Ext^n(ℤ_X, F)` for every `n` and every abelian sheaf `F` on `X`. -/
def anExtEquiv (F : OSh X) (n : ℕ) :
    Ext.{w'} (topFree Y) ((oPush f).obj F) n ≃+
      Ext.{w'} (topFree X) F n :=
  have := preservesFiniteLimits_pushforward f hf
  have := preservesFiniteColimits_pushforward f hf
  (extAdjEquiv (oAdj f)
    (topFree Y) F n).symm.trans (extIsoPre (freePullIso f).symm F n)

lemma anExtEquiv_symm_apply (F : OSh X) (n : ℕ)
    (x : Ext.{w'} (topFree X) F n) :
    have := preservesFiniteLimits_pushforward f hf
    have := preservesFiniteColimits_pushforward f hf
    (anExtEquiv f hf F n).symm x =
      extAdjHom (oAdj f) (topFree Y) F n
        ((Ext.mk₀ (freePullIso f).hom).comp x (zero_add n)) := rfl

/-- **Degree `0`**: the comparison is the restriction `(f_* F)(⊤) = F(f⁻¹ ⊤) → F(⊤)`. -/
lemma anExtEquiv_zero (F : OSh X)
    (a : topFree Y ⟶ (oPush f).obj F) :
    anExtEquiv f hf F 0 (Ext.mk₀ a) = Ext.mk₀ ((topSectionsEquiv X F).symm
      (F.1.map (topIn f).op
        (topSectionsEquiv Y ((oPush f).obj F) a))) := by
  have := preservesFiniteLimits_pushforward f hf
  have := preservesFiniteColimits_pushforward f hf
  apply (anExtEquiv f hf F 0).symm.injective
  rw [AddEquiv.symm_apply_apply, anExtEquiv_symm_apply, Ext.mk₀_comp_mk₀]
  have : (freePullIso f).hom ≫ (topSectionsEquiv X F).symm
      (F.1.map (topIn f).op
        (topSectionsEquiv Y ((oPush f).obj F) a)) =
      ((oAdj f).homEquiv _ _).symm a := by
    rw [← cancel_epi (freePullIso f).inv, ← Category.assoc, Iso.inv_hom_id, Category.id_comp,
      freePullIso_inv_comp]
    apply (topSectionsEquiv X F).injective
    rw [topSectionsEquiv_freePullEquiv, Equiv.apply_symm_apply]
    exact AddEquiv.apply_symm_apply (topSectionsEquiv X F) _
  rw [this, extAdjHom_mk₀, Equiv.apply_symm_apply]

/-- Global sections of the degree-`0` comparison. -/
lemma topSectionsEquiv_anExtEquiv_zero (F : OSh X)
    (a : topFree Y ⟶ (oPush f).obj F) :
    topSectionsEquiv X F (Ext.homEquiv₀ (anExtEquiv f hf F 0 (Ext.mk₀ a))) =
      F.1.map (topIn f).op
        (topSectionsEquiv Y ((oPush f).obj F) a) := by
  rw [anExtEquiv_zero]
  exact (congrArg (topSectionsEquiv X F) (Ext.homEquiv₀.apply_symm_apply _)).trans
    (AddEquiv.apply_symm_apply _ _)

/-- **Naturality in `F`.** -/
lemma anExtEquiv_symm_naturality {F F' : OSh X} (φ : F ⟶ F') {n : ℕ}
    (x : Ext.{w'} (topFree X) F n) :
    (anExtEquiv f hf F' n).symm (x.comp (Ext.mk₀ φ) (add_zero n)) =
      ((anExtEquiv f hf F n).symm x).comp
        (Ext.mk₀ ((oPush f).map φ)) (add_zero n) := by
  have := preservesFiniteLimits_pushforward f hf
  have := preservesFiniteColimits_pushforward f hf
  rw [anExtEquiv_symm_apply, anExtEquiv_symm_apply, ← extAdjHom_comp_mk₀,
    Ext.comp_assoc_of_third_deg_zero]

lemma anExtEquiv_naturality {F F' : OSh X} (φ : F ⟶ F') {n : ℕ}
    (y : Ext.{w'} (topFree Y) ((oPush f).obj F) n) :
    anExtEquiv f hf F' n (y.comp (Ext.mk₀ ((oPush f).map φ))
      (add_zero n)) = (anExtEquiv f hf F n y).comp (Ext.mk₀ φ) (add_zero n) := by
  apply (anExtEquiv f hf F' n).symm.injective
  rw [AddEquiv.symm_apply_apply, anExtEquiv_symm_naturality, AddEquiv.symm_apply_apply]

/-- **The unit square** for pulled-back coefficients. -/
theorem anExtEquiv_unit (G : OSh Y) {n : ℕ}
    (x : Ext.{w'} (topFree Y) G n) :
    anExtEquiv f hf ((oPull f).obj G) n
        (x.comp (Ext.mk₀ ((oAdj f).unit.app
          G)) (add_zero n)) =
      (Ext.mk₀ (freePullIso f).inv).comp
        (x.mapExactFunctor (oPull f)) (zero_add n) := by
  have := preservesFiniteLimits_pushforward f hf
  have := preservesFiniteColimits_pushforward f hf
  apply (anExtEquiv f hf _ n).symm.injective
  rw [AddEquiv.symm_apply_apply, anExtEquiv_symm_apply, Ext.mk₀_comp_mk₀_assoc,
    Iso.hom_inv_id, Ext.mk₀_id_comp, extAdjHom_apply, ext_unit_naturality]

end ext

end FiniteAnalytic

end StableAdams.EtaleHomotopyType
