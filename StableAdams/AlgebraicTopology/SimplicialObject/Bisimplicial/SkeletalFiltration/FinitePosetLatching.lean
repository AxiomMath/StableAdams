module

public import StableAdams.AlgebraicTopology.SimplicialSet.WeakHomotopyEquivalence.MonoGluing
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Finite posets as direct categories in `Type u`

The finite direct gluing and base
comparison theorems (`DegreewiseHammockInvariance.simplicial_sharp_finite_direct_gluing`,
`MappingComplexComponents.simplicial_finite_cofibrant_base_comparison`) are stated for index categories in
`Type u`; the proper-subset cubes and face posets live in `Type`. Hence `AsSmall.{u} P` is used.

* `pdeg d`, `pdeg_lt`: a strictly monotone rank `d : P → ℕ` makes `AsSmall P` direct;
* `mono_latchMap_of_final`: a latching map is mono as soon as the colimit map over a final
  reindexing of the latching category is mono;
* `belowFun`: for `x`, the strictly smaller elements of `(ULift.down x)` map finally to the latching
  category of `x` in `AsSmall P`.
-/

open CategoryTheory Limits MorphismProperty

universe u

namespace StableAdams.GammaSpaceHomotopyTheory.StrongCotensorPrefixRefinement

open StableAdams.GammaSpaceHomotopyTheory.ReedyFunctorialFactorization StableAdams.GammaSpaceHomotopyTheory.ReedyFunctorialFactorization.Reedy

section Bridge

variable {C : Type u} [SmallCategory C] (deg : C → ℕ)
  (hdeg : ∀ ⦃X Y : C⦄ (g : X ⟶ Y), ¬ identities C g → deg X < deg Y)

/-- The latching diagram of `F` at `x` (direct Reedy structure of `deg`). -/
noncomputable abbrev latchD (F : C ⥤ SSet.{u}) (x : C) :
    LatchObj (⊤ : MorphismProperty C) x ⥤ SSet.{u} :=
  latchDiag (SimplicialModelFunctionComplex.directReedy deg hdeg) (le_refl ((SimplicialModelFunctionComplex.directReedy deg hdeg).deg x)) ⋙
    restr (SimplicialModelFunctionComplex.directReedy deg hdeg) F ((SimplicialModelFunctionComplex.directReedy deg hdeg).deg x)

/-- **Mono latching maps from a final reindexing.** -/
theorem mono_latchMap_of_final (F : C ⥤ SSet.{u}) (x : C) {Q : Type} [SmallCategory Q]
    (ψ : Q ⥤ LatchObj (⊤ : MorphismProperty C) x) [ψ.Final]
    (h : Mono (colimit.desc (ψ ⋙ latchD deg hdeg F x)
      ((latchCoconeAt (SimplicialModelFunctionComplex.directReedy deg hdeg) F le_rfl).whisker ψ))) :
    Mono (latchMap (SimplicialModelFunctionComplex.directReedy deg hdeg) F x) := by
  have e : colimit.pre (latchD deg hdeg F x) ψ ≫ latchMap (SimplicialModelFunctionComplex.directReedy deg hdeg) F x =
      colimit.desc (ψ ⋙ latchD deg hdeg F x)
        ((latchCoconeAt (SimplicialModelFunctionComplex.directReedy deg hdeg) F le_rfl).whisker ψ) := by
    refine colimit.hom_ext fun q => ?_
    rw [colimit.ι_pre_assoc]
    erw [colimit.ι_desc, colimit.ι_desc]
    rfl
  have hm : Mono (colimit.pre (latchD deg hdeg F x) ψ ≫ latchMap (SimplicialModelFunctionComplex.directReedy deg hdeg) F x) := by
    convert h using 1 <;> first | rfl | exact heq_of_eq e
  have : IsIso (colimit.pre (latchD deg hdeg F x) ψ) := inferInstance
  refine ⟨fun g g' hgg => ?_⟩
  have := hm.right_cancellation (g ≫ inv (colimit.pre (latchD deg hdeg F x) ψ))
    (g' ≫ inv (colimit.pre (latchD deg hdeg F x) ψ)) (by simp [hgg])
  simpa using this

end Bridge

lemma eq_of_identities {D : Type*} [Category D] {X Y : D} (f : X ⟶ Y) (h : identities D f) :
    X = Y := by
  cases h; rfl

section Poset

/-- A poset `P : Type` as a small category in `Type u`. -/
structure PL (P : Type) : Type u where
  /-- The underlying element. -/
  down : P

variable {P : Type} [PartialOrder P] (d : P → ℕ) (hd : StrictMono d)

instance : SmallCategory (PL.{u} P) where
  Hom x y := ULift.{u} (PLift (x.down ≤ y.down))
  id _ := ⟨⟨le_rfl⟩⟩
  comp f g := ⟨⟨f.down.down.trans g.down.down⟩⟩

/-- The arrow `x ⟶ y` of a relation `x.down ≤ y.down`. -/
def PL.hom {x y : PL.{u} P} (h : x.down ≤ y.down) : x ⟶ y := ⟨⟨h⟩⟩

lemma PL.le {x y : PL.{u} P} (g : x ⟶ y) : x.down ≤ y.down :=
  (show ULift.{u} (PLift (x.down ≤ y.down)) from g).down.down

lemma PL.hom_eq {x y : PL.{u} P} (g g' : x ⟶ y) : g = g' := by
  change ULift.{u} (PLift (x.down ≤ y.down)) at g g'
  obtain ⟨⟨_⟩⟩ := g; obtain ⟨⟨_⟩⟩ := g'; rfl

instance {x y : PL.{u} P} : Subsingleton (x ⟶ y) := ⟨PL.hom_eq⟩

omit [PartialOrder P] in
lemma PL.ext' {x y : PL.{u} P} (h : x.down = y.down) : x = y := by
  cases x; cases y; cases h; rfl

/-- The rank degree on `PL P`. -/
def pdeg : PL.{u} P → ℕ := fun x => d x.down

lemma identities_of_eq {x y : PL.{u} P} (g : x ⟶ y) (h : x = y) : identities _ g := by
  subst h
  rw [PL.hom_eq g (𝟙 x)]
  exact MorphismProperty.ofHoms.mk _

include hd in
lemma pdeg_lt : ∀ ⦃x y : PL.{u} P⦄ (g : x ⟶ y), ¬ identities _ g → pdeg d x < pdeg d y := by
  intro x y g hg
  have hne : x.down ≠ y.down := fun h => hg (identities_of_eq g (PL.ext' h))
  exact hd (lt_of_le_of_ne (PL.le g) hne)

lemma lt_of_latch {x : PL.{u} P} (a : LatchObj (⊤ : MorphismProperty (PL.{u} P)) x) :
    a.src.down < x.down :=
  lt_of_le_of_ne (PL.le a.hom) fun h => a.ne (identities_of_eq a.hom (PL.ext' h))

/-- The elements strictly below `x.down`, mapped to the latching category of `x`. -/
def belowFun (x : PL.{u} P) :
    {y : P // y < x.down} ⥤ LatchObj (⊤ : MorphismProperty (PL.{u} P)) x where
  obj y := ⟨⟨y.1⟩, PL.hom y.2.le, trivial, fun h => by
    have : (⟨y.1⟩ : PL.{u} P) = x := eq_of_identities _ h
    exact (ne_of_lt y.2) (congrArg PL.down this)⟩
  map f := ⟨PL.hom (leOfHom f), trivial, PL.hom_eq _ _⟩

instance (x : PL.{u} P) : (belowFun x).Faithful where
  map_injective _ := Subsingleton.elim _ _

instance (x : PL.{u} P) : (belowFun x).Full where
  map_surjective {_ _} f := ⟨homOfLE (PL.le f.hom), LatchObj.hom_ext (PL.hom_eq _ _)⟩

instance (x : PL.{u} P) : (belowFun x).EssSurj where
  mem_essImage a := by
    refine ⟨⟨a.src.down, lt_of_latch a⟩, ⟨?_⟩⟩
    exact { hom := ⟨𝟙 _, trivial, PL.hom_eq _ _⟩
            inv := ⟨𝟙 _, trivial, PL.hom_eq _ _⟩
            hom_inv_id := LatchObj.hom_ext (PL.hom_eq _ _)
            inv_hom_id := LatchObj.hom_ext (PL.hom_eq _ _) }

instance (x : PL.{u} P) : (belowFun x).IsEquivalence where

instance (x : PL.{u} P) : (belowFun x).Final := inferInstance

/-- Reindexing of `belowFun` along an order isomorphism. -/
def belowFunOf (x : PL.{u} P) {Q : Type} [Preorder Q] (e : Q ≃o {y : P // y < x.down}) :
    Q ⥤ LatchObj (⊤ : MorphismProperty (PL.{u} P)) x :=
  e.equivalence.functor ⋙ belowFun x

instance (x : PL.{u} P) {Q : Type} [Preorder Q] (e : Q ≃o {y : P // y < x.down}) :
    (belowFunOf x e).IsEquivalence := by
  unfold belowFunOf; infer_instance

instance (x : PL.{u} P) {Q : Type} [Preorder Q] (e : Q ≃o {y : P // y < x.down}) :
    (belowFunOf x e).Final := inferInstance

/-- The forgetful functor `PL P ⥤ P`. -/
def downF : PL.{u} P ⥤ P where
  obj x := x.down
  map g := homOfLE (PL.le g)

instance : (downF.{u} (P := P)).Faithful where
  map_injective _ := PL.hom_eq _ _

instance : (downF.{u} (P := P)).Full where
  map_surjective {_ _} f := ⟨PL.hom (leOfHom f), rfl⟩

instance : (downF.{u} (P := P)).EssSurj where
  mem_essImage y := ⟨⟨y⟩, ⟨Iso.refl _⟩⟩

instance : (downF.{u} (P := P)).IsEquivalence where

instance : (downF.{u} (P := P)).Final := inferInstance

noncomputable instance [Fintype P] : Fintype (PL.{u} P) :=
  Fintype.ofEquiv P ⟨PL.mk, PL.down, fun _ => rfl, fun _ => rfl⟩

noncomputable instance (x y : PL.{u} P) : Fintype (x ⟶ y) := Fintype.ofFinite _

noncomputable instance [Fintype P] : FinCategory (PL.{u} P) where

end Poset

end StableAdams.GammaSpaceHomotopyTheory.StrongCotensorPrefixRefinement
