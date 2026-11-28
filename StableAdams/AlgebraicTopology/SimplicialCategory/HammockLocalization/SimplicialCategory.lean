module

public import StableAdams.AlgebraicTopology.SimplicialCategory.HammockLocalization.Normalization
public import Mathlib.AlgebraicTopology.SimplicialCategory.Basic
public import Mathlib.Algebra.Group.End
import Mathlib.Algebra.Order.Algebra
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Algebra.Order.Field.Power
import Mathlib.Analysis.Normed.Group.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.EReal.Inv
import Mathlib.Data.Nat.Totient
import Mathlib.Data.Sym.Sym2.Init
import Mathlib.Geometry.Convex.ConvexSpace.Defs
import Mathlib.Tactic.ContinuousFunctionalCalculus
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.NormNum.GCD

@[expose] public section

/-!
# The hammock simplicial category `H(C, W)`


* `RWord W q X Y`: reduced width-`q` hammock words;
* `hom W X Y : SSet`: the simplicial set `H(C,W)(X,Y)` of reduced words, with normalized row
  restriction `w ↦ R(θ^* w)` (functorial by `R θ^* R = R θ^*`);
* `HCat W`: the objects of `C`; `SimplicialCategory (HCat W)`: normalized concatenation
  `(u, v) ↦ R(u v)`, with the empty word as unit: a strictly associative unital simplicial
  category, whose underlying ordinary category `H(C,W)_0` has the reduced width-`0` words
  (the vertices) as arrows; `toH0 : C ⥤ HCat W`
  sending an arrow to the normal form of its single forward column (`toH0_map`).
-/

open CategoryTheory Quiver MonoidalCategory Simplicial

universe v u

namespace StableAdams.GammaSpaceHomotopyTheory.HammockColumnNormalization.Hammock

open StableAdams.GammaSpaceHomotopyTheory.RelativeCategoryHammocks.Hammock StableAdams.GammaSpaceHomotopyTheory.RelativeCategoryHammocks.Hammock.Column

variable {C : Type u} [Category.{v} C] (W : MorphismProperty C) [W.IsMultiplicative]

/-- Reduced width-`q` hammock words from `X` to `Y`. -/
abbrev RWord (q : ℕ) (X Y : C) : Type (max u v) :=
  {w : HammockWord (W := W) q X Y // IsReduced w}

variable {W}

@[ext]
lemma RWord.ext {q : ℕ} {X Y : C} {w w' : RWord W q X Y} (h : w.1 = w'.1) : w = w' :=
  Subtype.ext h

/-- Normalized row restriction. -/
noncomputable def RWord.restrict {p q : ℕ} (θ : SimplexCategory.mk p ⟶ SimplexCategory.mk q)
    {X Y : C} (w : RWord W q X Y) : RWord W p X Y :=
  ⟨norm (w.1.restrict θ), norm_isReduced _⟩

lemma RWord.restrict_id {q : ℕ} {X Y : C} (w : RWord W q X Y) :
    w.restrict (𝟙 (SimplexCategory.mk q)) = w := by
  ext1
  change norm (w.1.restrict _) = w.1
  rw [HammockWord.restrict_id, norm_of_isReduced w.2]

lemma RWord.restrict_comp {p q r : ℕ} (θ : SimplexCategory.mk p ⟶ SimplexCategory.mk q)
    (θ' : SimplexCategory.mk q ⟶ SimplexCategory.mk r) {X Y : C} (w : RWord W r X Y) :
    w.restrict (θ ≫ θ') = (w.restrict θ').restrict θ := by
  ext1
  change norm (w.1.restrict (θ ≫ θ')) = norm (HammockWord.restrict θ (norm (w.1.restrict θ')))
  rw [HammockWord.restrict_comp]
  exact (norm_restrict_norm θ _).symm

/-- Normalized concatenation. -/
noncomputable def RWord.comp {q : ℕ} {X Y Z : C} (w : RWord W q X Y) (w' : RWord W q Y Z) :
    RWord W q X Z :=
  ⟨norm (w.1.concat w'.1), norm_isReduced _⟩

/-- The empty word. -/
def RWord.nil (q : ℕ) (X : C) : RWord W q X X := ⟨Path.nil, isReduced_nil⟩

lemma RWord.restrict_nil {p q : ℕ} (θ : SimplexCategory.mk p ⟶ SimplexCategory.mk q) (X : C) :
    (RWord.nil (W := W) q X).restrict θ = RWord.nil p X := rfl

lemma RWord.restrict_comp_word {p q : ℕ} (θ : SimplexCategory.mk p ⟶ SimplexCategory.mk q)
    {X Y Z : C} (w : RWord W q X Y) (w' : RWord W q Y Z) :
    (w.comp w').restrict θ = (w.restrict θ).comp (w'.restrict θ) := by
  ext1
  change norm (HammockWord.restrict θ (norm (w.1.concat w'.1))) =
    norm (HammockWord.concat (norm (w.1.restrict θ)) (norm (w'.1.restrict θ)))
  refine (norm_restrict_norm θ (w.1.concat w'.1)).trans ?_
  refine Eq.trans ?_ (norm_comp_norm_left _ _).symm
  refine Eq.trans ?_ (norm_comp_norm_right _ _).symm
  exact congrArg norm (HammockWord.restrict_concat θ w.1 w'.1)

lemma RWord.nil_comp {q : ℕ} {X Y : C} (w : RWord W q X Y) : (RWord.nil q X).comp w = w := by
  ext1
  change norm (Path.nil.comp w.1) = w.1
  rw [Path.nil_comp, norm_of_isReduced w.2]

lemma RWord.comp_nil {q : ℕ} {X Y : C} (w : RWord W q X Y) : w.comp (RWord.nil q Y) = w := by
  ext1
  exact norm_of_isReduced w.2

lemma RWord.comp_assoc {q : ℕ} {X Y Z T : C} (w : RWord W q X Y) (w' : RWord W q Y Z)
    (w'' : RWord W q Z T) : (w.comp w').comp w'' = w.comp (w'.comp w'') := by
  ext1
  change norm ((norm (w.1.comp w'.1)).comp w''.1) = norm (w.1.comp (norm (w'.1.comp w''.1)))
  rw [norm_comp_norm_left, norm_comp_norm_right, Path.comp_assoc]

variable (W)

/-- **The simplicial set `H(C,W)(X,Y)`** of reduced hammock words with normalized row
restriction. -/
noncomputable def hom (X Y : C) : SSet.{max u v} where
  obj n := RWord W n.unop.len X Y
  map {n m} f := TypeCat.ofHom fun w => RWord.restrict (p := m.unop.len) (q := n.unop.len) f.unop w
  map_id n := by
    ext w
    exact congrArg Subtype.val (RWord.restrict_id (q := n.unop.len) w)
  map_comp f g := by
    ext w
    exact congrArg Subtype.val (RWord.restrict_comp (W := W) g.unop f.unop w)

/-- The objects of the hammock simplicial category `H(C, W)`: the objects of `C`. -/
def HCat (_W : MorphismProperty C) : Type u := C

/-- Normalized concatenation as a map of simplicial sets. -/
noncomputable def compMap (X Y Z : C) : hom W X Y ⊗ hom W Y Z ⟶ hom W X Z where
  app n := TypeCat.ofHom fun w => RWord.comp w.1 w.2
  naturality n m f := by
    ext w
    exact (RWord.restrict_comp_word f.unop w.1 w.2).symm

/-- The identity: the empty word. -/
noncomputable def idMap (X : C) : 𝟙_ SSet.{max u v} ⟶ hom W X X where
  app n := TypeCat.ofHom fun _ => RWord.nil _ X
  naturality n m f := by
    ext w
    rfl

/-- The underlying ordinary category `H(C,W)_0`: vertices of the hom simplicial sets, i.e. reduced
width-`0` words, composed by normalized concatenation. -/
noncomputable instance : Category.{max u v} (HCat W) where
  Hom X Y := @RWord C _ W _ 0 X Y
  id X := @RWord.nil C _ W _ 0 X
  comp {X Y Z} w w' := @RWord.comp C _ W _ 0 X Y Z w w'
  id_comp {X Y} w := @RWord.nil_comp C _ W _ 0 X Y w
  comp_id {X Y} w := @RWord.comp_nil C _ W _ 0 X Y w
  assoc {X Y Z T} w w' w'' := @RWord.comp_assoc C _ W _ 0 X Y Z T w w' w''

/-- **The hammock simplicial category `H(C, W)`**: hom simplicial sets of reduced words,
normalized concatenation (strictly associative, with the empty word as strict unit), and
underlying ordinary category `H(C,W)_0` given by the vertices. -/
noncomputable instance : SimplicialCategory (HCat W) where
  Hom X Y := hom W X Y
  id X := idMap W X
  comp X Y Z := compMap W X Y Z
  id_comp X Y := by
    ext n w
    exact RWord.nil_comp _
  comp_id X Y := by
    ext n w
    exact RWord.comp_nil _
  assoc X Y Z T := by
    ext n w
    exact RWord.comp_assoc _ _ _
  homEquiv {X Y} := (SSet.unitHomEquiv (hom W X Y)).symm
  homEquiv_id X := by
    ext n w
    rfl
  homEquiv_comp {X Y Z} f g := by
    ext n w
    exact RWord.restrict_comp_word (W := W) _ f g

/-- The enriched hom of `H(C, W)` is `hom W X Y`. -/
lemma sHom_hCat (X Y : HCat W) : SimplicialCategory.sHom X Y = hom W X Y := rfl

/-- The `q`-simplices of `H(C,W)(X,Y)` are the reduced width-`q` words. -/
lemma sHom_hCat_obj (X Y : HCat W) (q : ℕ) :
    (SimplicialCategory.sHom X Y).obj (Opposite.op (SimplexCategory.mk q)) = RWord W q X Y := rfl

variable {W}

/-- The single forward column of an arrow, as a width-`0` word. -/
def singleFwd {X Y : C} (f : X ⟶ Y) : HammockWord (W := W) 0 X Y :=
  Path.nil.cons (Column.fwd ((Functor.const _).map f) :
    VChain.const (W := W) 0 X ⟶ VChain.const 0 Y)

variable (W)

/-- **The ordinary functor `C ⥤ H(C,W)_0`**: an arrow goes to the normal form of its single
forward column. -/
noncomputable def toH0 : Functor.{v, max u v} C (HCat W) where
  obj X := X
  map {X Y} f := (⟨norm (singleFwd f), norm_isReduced _⟩ : RWord W 0 X Y)
  map_id X := by
    apply Subtype.ext
    change norm (singleFwd (𝟙 X)) = Path.nil
    rw [singleFwd, norm_cons, norm_nil, CategoryTheory.Functor.map_id]
    exact push_id _ (IsId.fwd _)
  map_comp {X Y Z} f g := by
    apply Subtype.ext
    change norm (singleFwd (f ≫ g)) = norm ((norm (singleFwd f)).comp (norm (singleFwd g)))
    rw [norm_comp_norm_left, norm_comp_norm_right]
    refine (norm_eq_of_step ?_).symm
    unfold singleFwd
    rw [CategoryTheory.Functor.map_comp]
    exact Step.compFwd Path.nil _ _ Path.nil

/-- `toH0` sends every arrow to the normal form of its single forward column. -/
lemma toH0_map {X Y : C} (f : X ⟶ Y) :
    ((toH0 W).map f : RWord W 0 X Y).1 = norm (singleFwd f) := rfl

end StableAdams.GammaSpaceHomotopyTheory.HammockColumnNormalization.Hammock
