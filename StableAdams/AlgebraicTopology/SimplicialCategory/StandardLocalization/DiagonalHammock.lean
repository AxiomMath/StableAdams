module

public import StableAdams.AlgebraicTopology.SimplicialCategory.HammockLocalization.SignedWord.HammockDiagram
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
# The diagonal hammock simplicial category of a simplicial relative category

For a simplicial category `C` (`C : Type u`, `[Category.{v} C]`) with degreewise marked wide
subcategories `M : SignedWordHammockDiagram.SignedWord.DegMarking C` (`U_q ⊆ C_q`, preserved by every simplex
operator):

* `dHomM M x y = diag_q H(C_q, U_q)(x, y)`: its `q`-simplices are the reduced width-`q` words of
  `(C_q, U_q)` from `x` to `y`, and `θ` acts by row restriction followed by the relative functor
  `θ^*` (`dMapM`); and the simplicial category
  `DCatM M` (degreewise normalized concatenation, the empty word as unit); its ordinary category
  has as arrows the reduced width-zero words of `(C_0, U_0)`, with `homEquiv` the vertex bijection;
* `jApp`: the width-`q` constant forward-column hammock of an arrow of `C_q`, simplicial
  (`jApp_natural`) and compatible with composition and units (`jApp_comp`, `jApp_id`); when
  `v = u` this is the simplicial functor `jFun M : C ⥤ DCatM M`.

This generalizes `DegreewiseHammockComparison.Hammock.dHom` (the special marking by iterated degeneracies) to an
arbitrary degreewise marking.
-/

open CategoryTheory Opposite Simplicial MonoidalCategory EnrichedCategory

universe v u

noncomputable section

namespace StableAdams.GammaSpaceHomotopyTheory.DegreewiseStandardLocalization.StdLoc

open StableAdams.GammaSpaceHomotopyTheory.RelativeCategoryHammocks.Hammock StableAdams.GammaSpaceHomotopyTheory.HammockColumnNormalization.Hammock StableAdams.GammaSpaceHomotopyTheory.DegreewiseHammockComparison.Hammock
  StableAdams.GammaSpaceHomotopyTheory.SignedWordHammockDiagram.SignedWord

variable {C : Type u} [Category.{v} C] [SimplicialCategory C] (M : DegMarking C)

/-! ### The diagonal of the degreewise hammocks -/

/-- The face map of `D(C, U)` along `θ : [p] → [q]`: row restriction followed by `θ^*`. -/
def dMapM {p q : ℕ} (θ : SimplexCategory.mk p ⟶ SimplexCategory.mk q) {X Y : C}
    (w : RWord (M.U q) q (toDeg q X) (toDeg q Y)) : RWord (M.U p) p (toDeg p X) (toDeg p Y) :=
  (w.restrict θ).map (opF θ) (M.compat θ)

lemma dMapM_id {q : ℕ} {X Y : C} (w : RWord (M.U q) q (toDeg q X) (toDeg q Y)) :
    dMapM M (𝟙 _) w = w := by
  unfold dMapM
  rw [RWord.restrict_id]
  exact eq_of_heq ((map_heq_of_eq w (V'' := M.U q) (G := 𝟭 _) _ (fun _ _ _ h => h)
    (opF_id q)).trans (heq_of_eq (RWord.map_id w)))

lemma dMapM_comp {p q r : ℕ} (θ : SimplexCategory.mk p ⟶ SimplexCategory.mk q)
    (θ' : SimplexCategory.mk q ⟶ SimplexCategory.mk r) {X Y : C}
    (w : RWord (M.U r) r (toDeg r X) (toDeg r Y)) :
    dMapM M (θ ≫ θ') w = dMapM M θ (dMapM M θ' w) := by
  unfold dMapM
  have h1 := RWord.map_restrict (opF θ') (M.compat θ') θ (w.restrict θ')
  have h2 := RWord.map_map (opF θ') (M.compat θ') (opF θ) (M.compat θ)
    ((w.restrict θ').restrict θ)
  have h3 := RWord.restrict_comp θ θ' w
  apply eq_of_heq
  refine HEq.trans (b := ((w.restrict θ').restrict θ).map (opF (θ ≫ θ')) (M.compat _))
    (heq_of_eq (congrArg (fun x => x.map (opF (θ ≫ θ')) (M.compat _)) h3)) ?_
  refine HEq.trans (map_heq_of_eq _ (V'' := M.U p) (G := opF θ' ⋙ opF θ) _
    (fun _ _ _ h => M.compat θ _ (M.compat θ' _ h)) (opF_comp θ θ')) ?_
  exact heq_of_eq (h2.trans (congrArg (fun x => x.map (opF θ) (M.compat θ)) h1.symm))

lemma dMapM_comp_word {p q : ℕ} (θ : SimplexCategory.mk p ⟶ SimplexCategory.mk q) {X Y Z : C}
    (w : RWord (M.U q) q (toDeg q X) (toDeg q Y))
    (w' : RWord (M.U q) q (toDeg q Y) (toDeg q Z)) :
    dMapM M θ (w.comp w') = (dMapM M θ w).comp (dMapM M θ w') := by
  unfold dMapM
  rw [RWord.restrict_comp_word, RWord.map_comp]
  rfl

lemma dMapM_nil {p q : ℕ} (θ : SimplexCategory.mk p ⟶ SimplexCategory.mk q) (X : C) :
    dMapM M θ (RWord.nil q (toDeg q X)) = RWord.nil p (toDeg p X) := by
  unfold dMapM
  rw [RWord.restrict_nil, RWord.map_nil]
  rfl

/-- **The hom simplicial set** `D(C,U)(X,Y) = diag_q H(C_q, U_q)(X,Y)`. -/
def dHomM (X Y : C) : SSet.{max u v} where
  obj n := RWord (M.U n.unop.len) n.unop.len (toDeg n.unop.len X) (toDeg n.unop.len Y)
  map {n m} θ := TypeCat.ofHom fun w => dMapM M θ.unop w
  map_id n := by
    ext w
    exact congrArg Subtype.val (dMapM_id M w)
  map_comp f g := by
    ext w
    exact congrArg Subtype.val (dMapM_comp M g.unop f.unop w)

/-- The objects of `D(C, U)`: those of `C`. -/
def DCatM (_M : DegMarking C) : Type u := C

/-- An object of `C` as an object of `D(C, U)`. -/
def toD (X : C) : DCatM M := X

/-- Composition in `D(C,U)`: degreewise normalized concatenation. -/
def dCompM (X Y Z : C) : dHomM M X Y ⊗ dHomM M Y Z ⟶ dHomM M X Z where
  app n := TypeCat.ofHom fun p => RWord.comp p.1 p.2
  naturality n m θ := by
    ext p
    exact (dMapM_comp_word M θ.unop p.1 p.2).symm

/-- The unit of `D(C,U)`: the empty word. -/
def dIdM (X : C) : 𝟙_ SSet.{max u v} ⟶ dHomM M X X where
  app n := TypeCat.ofHom fun _ => RWord.nil n.unop.len (toDeg _ X)
  naturality n m θ := by
    ext p
    exact (dMapM_nil M θ.unop X).symm

/-- The ordinary category of `D(C, U)`: reduced width-zero words of `(C_0, U_0)`. -/
instance : Category.{max u v} (DCatM M) where
  Hom X Y := RWord (M.U 0) 0 (toDeg 0 (show C from X)) (toDeg 0 (show C from Y))
  id X := RWord.nil 0 _
  comp f g := RWord.comp f g
  id_comp := RWord.nil_comp
  comp_id := RWord.comp_nil
  assoc := RWord.comp_assoc

/-- **`D(C, U)` is a simplicial category.** -/
instance : SimplicialCategory (DCatM M) where
  Hom X Y := dHomM M X Y
  id X := dIdM M X
  comp X Y Z := dCompM M X Y Z
  id_comp X Y := by
    ext n w
    exact RWord.nil_comp _
  comp_id X Y := by
    ext n w
    exact RWord.comp_nil _
  assoc W' X Y Z := by
    ext n ⟨f, g, h⟩
    exact RWord.comp_assoc f g h
  homEquiv {X Y} := (SSet.unitHomEquiv (dHomM M X Y)).symm
  homEquiv_id X := by
    ext K w
    exact dMapM_nil M (SimplexCategory.const K.unop ⦋0⦌ 0) X
  homEquiv_comp f g := by
    ext K w
    exact dMapM_comp_word M (SimplexCategory.const K.unop ⦋0⦌ 0) f g

lemma sHom_dCatM (X Y : DCatM M) : SimplicialCategory.sHom X Y = dHomM M X Y := rfl

lemma eComp_dCatM_app (X Y Z : DCatM M) (n : SimplexCategoryᵒᵖ)
    (p : (dHomM M X Y ⊗ dHomM M Y Z).obj n) :
    (eComp SSet.{max u v} X Y Z).app n p = RWord.comp p.1 p.2 := rfl

lemma eId_dCatM_app (X : DCatM M) (n : SimplexCategoryᵒᵖ) (t : (𝟙_ SSet.{max u v}).obj n) :
    (eId SSet.{max u v} X).app n t = RWord.nil n.unop.len (toDeg _ (show C from X)) := rfl

/-! ### The constant forward-column hammock -/

/-- `j` in degree `q`: the width-`q` word with `q + 1` equal rows, the single forward column
`f ∈ C(X,Y)_q` with identity vertical arrows, normalized. -/
def jApp (q : ℕ) {X Y : C} (f : toDeg q X ⟶ toDeg q Y) :
    RWord (M.U q) q (toDeg q X) (toDeg q Y) :=
  ⟨norm (colWord (M.U q) q f), norm_isReduced _⟩

/-- **`j` is simplicial.** -/
theorem jApp_natural {p q : ℕ} (θ : SimplexCategory.mk p ⟶ SimplexCategory.mk q) {X Y : C}
    (f : toDeg q X ⟶ toDeg q Y) :
    jApp M p ((opF θ).map f) = dMapM M θ (jApp M q f) := by
  apply Subtype.ext
  change norm (colWord (M.U p) p ((opF θ).map f)) =
    norm (wordMap (opF θ) (M.compat θ) (norm ((restrictQ θ).mapPath (norm (colWord _ q f)))))
  erw [norm_restrict_norm, norm_map_norm]
  have hr : (restrictQ θ).mapPath (colWord (M.U q) q f) = colWord (M.U q) p f := rfl
  erw [hr, wordMap_colWord]
  rfl

/-- **`j` preserves composition.** -/
theorem jApp_comp (q : ℕ) {X Y Z : C} (f : toDeg q X ⟶ toDeg q Y)
    (g : toDeg q Y ⟶ toDeg q Z) : jApp M q (f ≫ g) = (jApp M q f).comp (jApp M q g) := by
  apply Subtype.ext
  change norm (colWord (M.U q) q (f ≫ g)) =
    norm ((norm (colWord _ q f)).comp (norm (colWord _ q g)))
  rw [norm_comp_norm_left, norm_comp_norm_right]
  refine (norm_eq_of_step ?_).symm
  unfold colWord
  rw [CategoryTheory.Functor.map_comp]
  exact Step.compFwd Quiver.Path.nil _ _ Quiver.Path.nil

/-- **`j` preserves units.** -/
theorem jApp_id (q : ℕ) (X : C) : jApp M q (𝟙 (toDeg q X)) = RWord.nil q (toDeg q X) := by
  apply Subtype.ext
  change norm (colWord (M.U q) q (𝟙 (toDeg q X))) = _
  rw [colWord, norm_cons, norm_nil, CategoryTheory.Functor.map_id]
  exact push_id _ (Column.IsId.fwd _)

end StableAdams.GammaSpaceHomotopyTheory.DegreewiseStandardLocalization.StdLoc

namespace StableAdams.GammaSpaceHomotopyTheory.DegreewiseStandardLocalization.StdLoc

open StableAdams.GammaSpaceHomotopyTheory.RelativeCategoryHammocks.Hammock StableAdams.GammaSpaceHomotopyTheory.HammockColumnNormalization.Hammock StableAdams.GammaSpaceHomotopyTheory.DegreewiseHammockComparison.Hammock
  StableAdams.GammaSpaceHomotopyTheory.SignedWordHammockDiagram.SignedWord

variable {C : Type u} [Category.{u} C] [SimplicialCategory C] (M : DegMarking C)

/-- **The simplicial functor `j : C ⥤ D(C, U)`**: constant forward-column hammocks. -/
def jFun : EnrichedFunctor SSet.{u} C (DCatM M) where
  obj X := toD M X
  map X Y :=
    { app n := TypeCat.ofHom fun f => jApp M n.unop.len f
      naturality n m θ := by
        ext f
        exact jApp_natural M θ.unop f }
  map_id X := by
    ext n t
    exact jApp_id M n.unop.len X
  map_comp X Y Z := by
    ext n p
    exact jApp_comp M n.unop.len p.1 p.2

lemma jFun_map_app (X Y : C) (n : SimplexCategoryᵒᵖ) (f : (SimplicialCategory.sHom X Y).obj n) :
    ((jFun M).map X Y).app n f = jApp M n.unop.len f := rfl

end StableAdams.GammaSpaceHomotopyTheory.DegreewiseStandardLocalization.StdLoc
