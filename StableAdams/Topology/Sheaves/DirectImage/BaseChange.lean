/-
Copyright (c) 2026 AxiomMath. All rights reserved.
-/
module

public import StableAdams.Topology.Sheaves.DirectImage.InverseImageStalk
import Mathlib.Tactic.Lemma
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Base change for finite-fibre direct images of sheaves on spaces

For a commutative square of spaces `w : f' ≫ g = g' ≫ f`
```
X' --g'--> X
 |f'        |f
Y' --g---> Y
```
* `eSq w : Opens.map f ⋙ Opens.map g' ≅ Opens.map g ⋙ Opens.map f'` and the induced actual
  pushforward isomorphism `pushSq w : g'_* ⋙ f_* ≅ f'_* ⋙ g_*` (`pushSq_hom_app_app`);
* **`bc w : f_* ⋙ g^* ⟶ g'^* ⋙ f'_*`**: the base-change morphism, the mate of `pushSq w` under the
  actual adjunctions `g'^* ⊣ g'_*`, `g^* ⊣ g_*`; `unit_bc` is its defining identity;
* **`bc_stalk`**: the componentwise stalk equation: for `y' : Y'` and `x' ∈ f'⁻¹{y'}`, the stalk
  of `bc` at `y'`, followed by the actual `stalkPushforward` at `x'` and preceded by the actual
  inverse-image stalk map `uStalkTop g`, is `stalkComp f` at the reindexed point `g' x'` followed
  by `uStalkTop g'`;
* `bc_stalkProd`: hence, through the stalk products, the stalk of `bc` is the product of the
  actual inverse-image stalk maps reindexed by `x' ↦ g' x'` (`reindexLift`);
* **`isIso_bc_app`**: `bc` is an isomorphism when `f` and `f'` satisfy `IsFiniteClosed` and every
  reindexing `f'⁻¹{y'} → f⁻¹{g y'}` is bijective (`bcFib`). No separation of `X'` or `Y'` is
  assumed beyond `FibreSeparated f'`.
-/

noncomputable section

universe u

open CategoryTheory Limits TopologicalSpace Opposite Topology AlgebraicGeometry Functor

namespace StableAdams.EtaleHomotopyType

namespace FiniteAnalytic

variable {X Y X' Y' : TopCat.{u}} {f : X ⟶ Y} {g : Y' ⟶ Y} {f' : X' ⟶ Y'} {g' : X' ⟶ X}
  (w : f' ≫ g = g' ≫ f)

include w

lemma sq_apply (z : X') : g (f' z) = f (g' z) := by
  have := congrArg (fun h : X' ⟶ Y => h z) w
  simpa using this

/-- The square of opens. -/
def eSq : Opens.map f ⋙ Opens.map g' ≅ Opens.map g ⋙ Opens.map f' :=
  NatIso.ofComponents (fun V => eqToIso (by
    ext z
    change f (g' z) ∈ V ↔ g (f' z) ∈ V
    rw [sq_apply w z]))
    (fun _ => Subsingleton.elim _ _)

/-- **The actual pushforward square isomorphism** `g'_* ⋙ f_* ≅ f'_* ⋙ g_*`. -/
def pushSq : oPush g' ⋙ oPush f ≅ oPush f' ⋙ oPush g :=
  haveI := Functor.isContinuous_comp (Opens.map f) (Opens.map g') (Opens.grothendieckTopology Y)
    (Opens.grothendieckTopology X) (Opens.grothendieckTopology X')
  haveI := Functor.isContinuous_comp (Opens.map g) (Opens.map f') (Opens.grothendieckTopology Y)
    (Opens.grothendieckTopology Y') (Opens.grothendieckTopology X')
  Functor.sheafPushforwardContinuousIso (eSq w) AddCommGrpCat.{u} (Opens.grothendieckTopology Y)
    (Opens.grothendieckTopology X')

lemma pushSq_hom_app_app (G : OSh X') (V : Opens Y) :
    ((pushSq w).hom.app G).hom.app (op V) = G.obj.map ((eSq w).inv.app V).op := rfl

/-- **The base-change morphism** `f_* ⋙ g^* ⟶ g'^* ⋙ f'_*`. -/
def bc : oPush f ⋙ oPull g ⟶ oPull g' ⋙ oPush f' :=
  (mateEquiv (oAdj g') (oAdj g)).symm (TwoSquare.mk _ _ _ _ (pushSq w).hom)

/-- The defining identity of the mate. -/
lemma unit_bc (F : OSh X) :
    (oPush f).map ((oAdj g').unit.app F) ≫ (pushSq w).hom.app ((oPull g').obj F) =
      (oAdj g).unit.app ((oPush f).obj F) ≫ (oPush g).map ((bc w).app F) :=
  unit_mateEquiv_symm (oAdj g') (oAdj g) (TwoSquare.mk _ _ _ _ (pushSq w).hom) F

/-- The reindexing of fibres `f'⁻¹{y'} → f⁻¹{g y'}`, `x' ↦ g' x'`. -/
def bcFib (y' : Y') (x' : Fib f' y') : Fib f (g y') :=
  ⟨g' x'.1, by rw [← sq_apply w, x'.2]⟩

/-- **The componentwise stalk equation of the base-change morphism.** -/
theorem bc_stalk (F : OSh X) (y' : Y') (x' : Fib f' y') :
    uStalkTop g ((oPush f).obj F) y' ≫
        (TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} y').map ((bc w).app F).hom ≫
          stalkComp f' ((oPull g').obj F) y' x' =
      stalkComp f F (g y') (bcFib w y' x') ≫ uStalkTop g' F x'.1 := by
  refine TopCat.Presheaf.stalk_hom_ext _ fun V hV => ?_
  have hx : g' x'.1 ∈ (Opens.map f).obj V := fib_mem f (g y') hV (bcFib w y' x')
  have h1 := germ_uStalkTop_assoc g ((oPush f).obj F) y' V hV
    ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} y').map ((bc w).app F).hom ≫
      stalkComp f' ((oPull g').obj F) y' x')
  have h2 := TopCat.Presheaf.stalkFunctor_map_germ_assoc ((Opens.map g).obj V) y' hV
    ((bc w).app F).hom (stalkComp f' ((oPull g').obj F) y' x')
  have h3 := germ_stalkComp f' ((oPull g').obj F) y' ((Opens.map g).obj V) hV x'
  have h4 := germ_stalkComp_assoc f F (g y') V hV (bcFib w y' x') (uStalkTop g' F x'.1)
  have h5 := germ_uStalkTop g' F x'.1 ((Opens.map f).obj V) hx
  have h6 : ((oAdj g').unit.app F).hom.app (op ((Opens.map f).obj V)) ≫
      ((oPull g').obj F).obj.map ((eSq w).inv.app V).op =
        ((oAdj g).unit.app ((oPush f).obj F)).hom.app (op V) ≫
          ((bc w).app F).hom.app (op ((Opens.map g).obj V)) :=
    congrArg (fun t => t.hom.app (op V)) (unit_bc w F)
  have h7 := TopCat.Presheaf.germ_res ((oPull g').obj F).obj ((eSq w).inv.app V)
    x'.1 (fib_mem f' y' hV x')
  refine h1.trans ((congrArg (_ ≫ ·) (h2.trans (congrArg (_ ≫ ·) h3))).trans ?_)
  refine ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) h6.symm)).trans ?_
  refine ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) h7)).trans ?_
  exact (h4.trans h5).symm

/-- The reindexed product of the inverse-image stalk maps. -/
def reindexLift (F : OSh X) (y' : Y') :
    ∏ᶜ (fun x : Fib f (g y') => TopCat.Presheaf.stalk F.obj x.1) ⟶
      ∏ᶜ (fun x' : Fib f' y' => TopCat.Presheaf.stalk ((oPull g').obj F).obj x'.1) :=
  Pi.lift fun x' => Pi.π (fun x : Fib f (g y') => TopCat.Presheaf.stalk F.obj x.1)
    (bcFib w y' x') ≫ uStalkTop g' F x'.1

/-- **The stalk of the base-change morphism through the stalk products.** -/
theorem bc_stalkProd (F : OSh X) (y' : Y') :
    uStalkTop g ((oPush f).obj F) y' ≫
        (TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} y').map ((bc w).app F).hom ≫
          stalkProd f' ((oPull g').obj F) y' =
      stalkProd f F (g y') ≫ reindexLift w F y' := by
  refine Pi.hom_ext _ _ fun x' => ?_
  have e1 := stalkProd_π f' ((oPull g').obj F) y' x'
  have e2 := Pi.lift_comp_π (fun x' : Fib f' y' =>
    Pi.π (fun x : Fib f (g y') => TopCat.Presheaf.stalk F.obj x.1) (bcFib w y' x') ≫
      uStalkTop g' F x'.1) x'
  have e3 := stalkProd_π_assoc f F (g y') (bcFib w y' x') (uStalkTop g' F x'.1)
  refine ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) ((Category.assoc _ _ _).trans
    (congrArg (_ ≫ ·) e1))))).trans ?_
  refine (bc_stalk w F y' x').trans ?_
  exact e3.symm.trans ((Category.assoc _ _ _).symm.trans
    ((congrArg (_ ≫ ·) e2.symm).trans (Category.assoc _ _ _).symm)) |>.trans
      (Category.assoc _ _ _)

omit w in
/-- A reindexed product of isomorphisms along a bijection is an isomorphism. -/
theorem isIso_piLift_reindex {I J : Type u} (e : J → I) (he : Function.Bijective e)
    (A : I → AddCommGrpCat.{u}) (B : J → AddCommGrpCat.{u}) (φ : ∀ j, A (e j) ⟶ B j)
    [∀ j, IsIso (φ j)] : IsIso (Pi.lift fun j => Pi.π A (e j) ≫ φ j) := by
  rw [ConcreteCategory.isIso_iff_bijective]
  have key : ∀ t : ToType (∏ᶜ A), Concrete.productEquiv B (Pi.lift (fun j => Pi.π A (e j) ≫ φ j) t)
      = fun j => φ j (Concrete.productEquiv A t (e j)) := by
    intro t
    funext j
    rw [Concrete.productEquiv_apply_apply, Concrete.productEquiv_apply_apply,
      ← ConcreteCategory.comp_apply, Pi.lift_comp_π, ConcreteCategory.comp_apply]
  have hφ : ∀ j, Function.Bijective (φ j) := fun j =>
    (ConcreteCategory.isIso_iff_bijective (φ j)).1 inferInstance
  constructor
  · intro t₁ t₂ h
    apply (Concrete.productEquiv A).injective
    funext i
    obtain ⟨j, rfl⟩ := he.2 i
    have := congrArg (fun s => s j) ((key t₁).symm.trans ((congrArg _ h).trans (key t₂)))
    exact (hφ j).1 this
  · intro u
    let E := Equiv.ofBijective e he
    let s : ∀ j, ToType (A (e j)) := fun j => (hφ j).2 (Concrete.productEquiv B u j) |>.choose
    let t : ∀ i, ToType (A i) := (Equiv.piCongrLeft (fun i => ToType (A i)) E) s
    refine ⟨(Concrete.productEquiv A).symm t, ?_⟩
    apply (Concrete.productEquiv B).injective
    rw [key, Equiv.apply_symm_apply]
    funext j
    have ht : t (e j) = s j := Equiv.piCongrLeft_apply_apply (fun i => ToType (A i)) E s j
    rw [ht]
    exact ((hφ j).2 (Concrete.productEquiv B u j)).choose_spec

/-- **Invertibility of base change** on stalks. -/
theorem isIso_stalk_bc (hf : IsFiniteClosed f) (hf' : IsFiniteClosed f')
    (hbij : ∀ y', Function.Bijective (bcFib w y')) (F : OSh X) (y' : Y') :
    IsIso ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} y').map ((bc w).app F).hom) := by
  have := hf.finite_fib (g y')
  have := hf'.finite_fib y'
  have hP := isIso_stalkProd f F (g y') hf.isClosedMap hf.fibreSeparated
  have hP' := isIso_stalkProd f' ((oPull g').obj F) y' hf'.isClosedMap hf'.fibreSeparated
  have hR : IsIso (reindexLift w F y') :=
    @isIso_piLift_reindex _ _ (bcFib w y') (hbij y')
      (fun x : Fib f (g y') => TopCat.Presheaf.stalk F.obj x.1)
      (fun x' : Fib f' y' => TopCat.Presheaf.stalk ((oPull g').obj F).obj x'.1)
      (fun x' => uStalkTop g' F x'.1) (fun x' => isIso_uStalkTop g' F x'.1)
  have h1 := (IsIso.eq_inv_comp (uStalkTop g ((oPush f).obj F) y')).2 (bc_stalkProd w F y')
  have h2 := (IsIso.eq_comp_inv (stalkProd f' ((oPull g').obj F) y')).2 h1
  have i1 : IsIso (inv (uStalkTop g ((oPush f).obj F) y')) :=
    @IsIso.inv_isIso _ _ _ _ _ (isIso_uStalkTop g _ y')
  have i3 : IsIso (inv (stalkProd f' ((oPull g').obj F) y')) := @IsIso.inv_isIso _ _ _ _ _ hP'
  rw [h2]
  exact IsIso.comp_isIso' (IsIso.comp_isIso' i1 (IsIso.comp_isIso' hP hR)) i3

/-- **Invertibility of base change.** -/
theorem isIso_bc_app (hf : IsFiniteClosed f) (hf' : IsFiniteClosed f')
    (hbij : ∀ y', Function.Bijective (bcFib w y')) (F : OSh X) : IsIso ((bc w).app F) := by
  have := fun y' => isIso_stalk_bc w hf hf' hbij F y'
  exact TopCat.Presheaf.isIso_of_stalkFunctor_map_iso (F := ((oPush f ⋙ oPull g).obj F : TopCat.Sheaf _ Y'))
    (G := ((oPull g' ⋙ oPush f').obj F : TopCat.Sheaf _ Y')) ((bc w).app F)

end FiniteAnalytic

end StableAdams.EtaleHomotopyType
