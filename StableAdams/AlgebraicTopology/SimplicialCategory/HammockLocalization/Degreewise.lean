module

public import StableAdams.AlgebraicTopology.SimplicialCategory.HammockLocalization.RelativeFunctor
public import Aesop.BuiltinRules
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
# Degreewise hammocks of a simplicial category and the comparison maps

Let `C` be a simplicial category (`SimplicialCategory C`, `C : Type u`, `[Category.{v} C]`) and
`W ⊆ C₀` a wide subcategory (`W : MorphismProperty C`, multiplicative), where `C₀ = C` is the
underlying ordinary category (arrows = vertices of the hom simplicial sets).

* `Deg C q` (`C_q`): the same objects, hom sets `C(X,Y)_q`, degreewise composition.
* `degF q : C ⥤ Deg C q`: the constant `q`-simplex degeneracy; `Wq q` (`W_q`) consists exactly of
  the iterated degeneracies of the arrows of `W`, a wide subcategory.
* `opF θ : Deg C q ⥤ Deg C p` for `θ : [p] → [q]`: the simplicial operator, a relative functor
  (`opF_rel`), functorial in `θ` (`opF_id`, `opF_comp`); `degF q ⋙ opF θ = degF p`.
* `dHom X Y` (`D(C,W)(X,Y) = diag_q H(C_q, W_q)(X,Y)`): the diagonal of the bisimplicial set of
  degreewise hammocks; `D(C,W)` is a simplicial category (`instEnrichedCategory`) with degreewise
  normalized concatenation.
* `aHom`: `a : H(C₀, W) → D(C,W)`, applying the constant-simplex degeneracy to every entry of a
  width-`q` hammock; an enriched functor, identity on objects (`aFunctor`).
* `eHom`: `e : C → D(C,W)`, sending `f ∈ C(X,Y)_q` to the width-`q` word with `q+1` equal rows
  consisting of the single forward column `f` with identity vertical arrows; it is simplicial
  (`eApp_natural`) and preserves composition and units (`eApp_comp`, `eApp_id`).
* `a_e_agree`: on the ordinary category `C₀` the two constructions agree strictly, in every
  degree.

Universe note: `D(C,W)` is enriched over `SSet.{max u v}` (hammock words involve objects), while
`C` is enriched over `SSet.{v}`; `e` is therefore given by its components
`C(X,Y)_q → D(C,W)(X,Y)_q`, natural in `q` and compatible with composition and units (an enriched
functor after the change of universe). No weak-equivalence claim is made.
-/

open CategoryTheory MonoidalCategory Simplicial SimplicialCategory Opposite

universe v u

namespace StableAdams.GammaSpaceHomotopyTheory.DegreewiseHammockComparison.Hammock

open StableAdams.GammaSpaceHomotopyTheory.RelativeCategoryHammocks.Hammock StableAdams.GammaSpaceHomotopyTheory.HammockColumnNormalization.Hammock

variable {C : Type u} [Category.{v} C] [SimplicialCategory C]

/-! ### Elementwise enriched laws -/

lemma eComp_id_left (X Y : C) (n : SimplexCategoryᵒᵖ) (f : (sHom X Y).obj n) :
    (eComp SSet.{v} X X Y).app n ((eId SSet.{v} X).app n PUnit.unit, f) = f := by
  have := ConcreteCategory.congr_hom (NatTrans.congr_app (e_id_comp SSet.{v} X Y) n) f
  exact this

lemma eComp_id_right (X Y : C) (n : SimplexCategoryᵒᵖ) (f : (sHom X Y).obj n) :
    (eComp SSet.{v} X Y Y).app n (f, (eId SSet.{v} Y).app n PUnit.unit) = f := by
  have := ConcreteCategory.congr_hom (NatTrans.congr_app (e_comp_id SSet.{v} X Y) n) f
  exact this

lemma eComp_assoc (W X Y Z : C) (n : SimplexCategoryᵒᵖ) (f : (sHom W X).obj n)
    (g : (sHom X Y).obj n) (h : (sHom Y Z).obj n) :
    (eComp SSet.{v} W Y Z).app n ((eComp SSet.{v} W X Y).app n (f, g), h) =
      (eComp SSet.{v} W X Z).app n (f, (eComp SSet.{v} X Y Z).app n (g, h)) := by
  have := ConcreteCategory.congr_hom (NatTrans.congr_app (e_assoc SSet.{v} W X Y Z) n)
    (show ((sHom W X) ⊗ ((sHom X Y) ⊗ (sHom Y Z))).obj n from (f, (g, h)))
  exact this

lemma eComp_natural (X Y Z : C) {n m : SimplexCategoryᵒᵖ} (θ : n ⟶ m) (f : (sHom X Y).obj n)
    (g : (sHom Y Z).obj n) :
    (sHom X Z).map θ ((eComp SSet.{v} X Y Z).app n (f, g)) =
      (eComp SSet.{v} X Y Z).app m ((sHom X Y).map θ f, (sHom Y Z).map θ g) := by
  have h := ConcreteCategory.congr_hom ((eComp SSet.{v} X Y Z).naturality θ)
    (show ((sHom X Y) ⊗ (sHom Y Z)).obj n from (f, g))
  exact h.symm

lemma eId_natural (X : C) {n m : SimplexCategoryᵒᵖ} (θ : n ⟶ m) :
    (sHom X X).map θ ((eId SSet.{v} X).app n PUnit.unit) = (eId SSet.{v} X).app m PUnit.unit :=
  (ConcreteCategory.congr_hom ((eId SSet.{v} X).naturality θ) PUnit.unit).symm

lemma homEquiv'_id (X : C) :
    homEquiv' X X (𝟙 X) = (eId SSet.{v} X).app (op ⦋0⦌) PUnit.unit := by
  change (eHomEquiv SSet.{v} (𝟙 X)).app _ PUnit.unit = _
  rw [eHomEquiv_id]

lemma homEquiv'_comp {X Y Z : C} (f : X ⟶ Y) (g : Y ⟶ Z) :
    homEquiv' X Z (f ≫ g) =
      (eComp SSet.{v} X Y Z).app (op ⦋0⦌) (homEquiv' X Y f, homEquiv' Y Z g) := by
  change (eHomEquiv SSet.{v} (f ≫ g)).app _ PUnit.unit = _
  rw [eHomEquiv_comp]
  rfl

/-! ### The degreewise categories -/

variable (C) in
/-- `C_q`: the objects of `C`, with hom sets the `q`-simplices of the hom simplicial sets. -/
def Deg (_q : ℕ) : Type u := C

/-- An object of `C`, as an object of `C_q`. -/
def toDeg (q : ℕ) (X : C) : Deg C q := X

instance (q : ℕ) : Category.{v} (Deg C q) where
  Hom X Y := (sHom (C := C) X Y).obj (op ⦋q⦌)
  id X := (eId SSet.{v} (C := C) X).app (op ⦋q⦌) PUnit.unit
  comp {X Y Z} f g := (eComp SSet.{v} (C := C) X Y Z).app (op ⦋q⦌) (f, g)
  id_comp f := eComp_id_left (C := C) _ _ _ f
  comp_id f := eComp_id_right (C := C) _ _ _ f
  assoc f g h := eComp_assoc (C := C) _ _ _ _ _ f g h

lemma degCat_comp {q : ℕ} {X Y Z : Deg C q} (f : X ⟶ Y) (g : Y ⟶ Z) :
    f ≫ g = (eComp SSet.{v} (C := C) X Y Z).app (op ⦋q⦌) (f, g) := rfl

/-- The unique ordinal map `[q] → [0]`. -/
abbrev toZeroD (q : ℕ) : SimplexCategory.mk q ⟶ SimplexCategory.mk 0 :=
  SimplexCategory.const _ _ 0

lemma comp_toZeroD {p q : ℕ} (θ : SimplexCategory.mk p ⟶ SimplexCategory.mk q) :
    θ ≫ toZeroD q = toZeroD p := by
  ext : 3
  exact Subsingleton.elim (α := Fin 1) _ _

lemma toZeroD_zero : toZeroD 0 = 𝟙 (SimplexCategory.mk 0) := by
  ext : 3
  exact Subsingleton.elim (α := Fin 1) _ _

/-- **The simplicial operator** `θ^* : C_q ⥤ C_p` for `θ : [p] → [q]`. -/
def opF {p q : ℕ} (θ : SimplexCategory.mk p ⟶ SimplexCategory.mk q) : Deg C q ⥤ Deg C p where
  obj X := X
  map {X Y} f := (sHom (C := C) X Y).map θ.op f
  map_id X := eId_natural (C := C) X θ.op
  map_comp {X Y Z} f g := eComp_natural (C := C) X Y Z θ.op f g

@[simp] lemma opF_obj {p q : ℕ} (θ : SimplexCategory.mk p ⟶ SimplexCategory.mk q) (X : Deg C q) :
    (opF θ).obj X = X := rfl

lemma opF_map {p q : ℕ} (θ : SimplexCategory.mk p ⟶ SimplexCategory.mk q) {X Y : Deg C q}
    (f : X ⟶ Y) : (opF θ).map f = (sHom (C := C) X Y).map θ.op f := rfl

lemma opF_id (q : ℕ) : opF (C := C) (𝟙 (SimplexCategory.mk q)) = 𝟭 _ := by
  refine CategoryTheory.Functor.hext (fun _ => rfl) fun X Y f => heq_of_eq ?_
  change (sHom (C := C) X Y).map (𝟙 _) f = f
  exact Functor.map_id_apply _ _ _

lemma opF_comp {p q r : ℕ} (θ : SimplexCategory.mk p ⟶ SimplexCategory.mk q)
    (θ' : SimplexCategory.mk q ⟶ SimplexCategory.mk r) :
    opF (C := C) (θ ≫ θ') = opF θ' ⋙ opF θ := by
  refine CategoryTheory.Functor.hext (fun _ => rfl) fun X Y f => heq_of_eq ?_
  change (sHom (C := C) X Y).map (θ ≫ θ').op f = (sHom (C := C) X Y).map θ.op
    ((sHom (C := C) X Y).map θ'.op f)
  rw [op_comp, Functor.map_comp_apply]

/-- **The constant `q`-simplex degeneracy** `C₀ ⥤ C_q`. -/
def degF (q : ℕ) : C ⥤ Deg C q where
  obj X := X
  map {X Y} f := (sHom (C := C) X Y).map (toZeroD q).op (homEquiv' X Y f)
  map_id X := by
    change (sHom X X).map _ (homEquiv' X X (𝟙 X)) = _
    rw [homEquiv'_id, eId_natural]
    rfl
  map_comp {X Y Z} f g := by
    change (sHom X Z).map _ (homEquiv' X Z (f ≫ g)) = _
    rw [homEquiv'_comp, eComp_natural]
    rfl

@[simp] lemma degF_obj (q : ℕ) (X : C) : (degF q).obj X = (X : Deg C q) := rfl

lemma degF_map (q : ℕ) {X Y : C} (f : X ⟶ Y) :
    (degF q).map f = (sHom (C := C) X Y).map (toZeroD q).op (homEquiv' X Y f) := rfl

/-- `θ^* ∘ deg_q = deg_p`: every operator carries a constant simplex to the same constant
simplex. -/
lemma degF_opF {p q : ℕ} (θ : SimplexCategory.mk p ⟶ SimplexCategory.mk q) :
    degF (C := C) q ⋙ opF θ = degF p := by
  refine CategoryTheory.Functor.hext (fun _ => rfl) fun X Y f => heq_of_eq ?_
  change (sHom (C := C) X Y).map θ.op ((sHom (C := C) X Y).map (toZeroD q).op (homEquiv' X Y f)) =
    (sHom (C := C) X Y).map (toZeroD p).op (homEquiv' X Y f)
  rw [← Functor.map_comp_apply, ← op_comp, comp_toZeroD]

lemma opF_degF_map {p q : ℕ} (θ : SimplexCategory.mk p ⟶ SimplexCategory.mk q) {X Y : C}
    (f : X ⟶ Y) : (opF θ).map ((degF q).map f) = (degF (C := C) p).map f := by
  change (sHom (C := C) X Y).map θ.op ((sHom (C := C) X Y).map (toZeroD q).op (homEquiv' X Y f)) =
    (sHom (C := C) X Y).map (toZeroD p).op (homEquiv' X Y f)
  rw [← Functor.map_comp_apply, ← op_comp, comp_toZeroD]

/-! ### The degreewise marked arrows -/

/-- An object of `C_q`, as an object of `C`. -/
def unDeg {q : ℕ} (X : Deg C q) : C := X

variable (W : MorphismProperty C) [W.IsMultiplicative]

/-- **`W_q`**: exactly the iterated degeneracies of the arrows of `W`. -/
def Wq (q : ℕ) : MorphismProperty (Deg C q) :=
  fun X Y g => ∃ f : unDeg X ⟶ unDeg Y, W f ∧ (degF q).map f = g

instance (q : ℕ) : (Wq W q).IsMultiplicative where
  id_mem X := ⟨𝟙 (unDeg X), W.id_mem _, (degF q).map_id _⟩
  comp_mem {X Y Z} f g := by
    rintro ⟨f', hf', rfl⟩ ⟨g', hg', rfl⟩
    exact ⟨f' ≫ g', W.comp_mem _ _ hf' hg', (degF q).map_comp _ _⟩

lemma degF_rel (q : ℕ) : W ≤ (Wq W q).inverseImage (degF q) := fun _ _ f hf => ⟨f, hf, rfl⟩

/-- The simplicial operators are relative functors. -/
lemma opF_rel {p q : ℕ} (θ : SimplexCategory.mk p ⟶ SimplexCategory.mk q) :
    Wq W q ≤ (Wq W p).inverseImage (opF θ) := by
  rintro X Y _ ⟨f, hf, rfl⟩
  exact ⟨f, hf, (opF_degF_map θ f).symm⟩

/-! ### The diagonal simplicial category `D(C, W)` -/

omit [SimplicialCategory C] in
lemma map_heq_of_eq {D' E' : Type u} [Category.{v} D'] [Category.{v} E'] {V' : MorphismProperty D'}
    {V'' : MorphismProperty E'} [V'.IsMultiplicative] [V''.IsMultiplicative] {q : ℕ} {X Y : D'}
    (w : RWord V' q X Y) {F G : D' ⥤ E'} (hF : V' ≤ V''.inverseImage F)
    (hG : V' ≤ V''.inverseImage G) (h : F = G) : HEq (w.map F hF) (w.map G hG) := by
  subst h
  rfl

/-- The face map of `D(C,W)` along `θ : [p] → [q]`: row restriction followed by `θ^*`. -/
noncomputable def dMap {p q : ℕ} (θ : SimplexCategory.mk p ⟶ SimplexCategory.mk q) {X Y : C}
    (w : RWord (Wq W q) q (toDeg q X) (toDeg q Y)) : RWord (Wq W p) p (toDeg p X) (toDeg p Y) :=
  (w.restrict θ).map (opF θ) (opF_rel W θ)

lemma dMap_id {q : ℕ} {X Y : C} (w : RWord (Wq W q) q (toDeg q X) (toDeg q Y)) :
    dMap W (𝟙 _) w = w := by
  unfold dMap
  rw [RWord.restrict_id]
  exact eq_of_heq ((map_heq_of_eq w (V'' := Wq W q) (G := 𝟭 _) _ (fun _ _ _ h => h)
    (opF_id q)).trans
    (heq_of_eq (RWord.map_id w)))

lemma dMap_comp {p q r : ℕ} (θ : SimplexCategory.mk p ⟶ SimplexCategory.mk q)
    (θ' : SimplexCategory.mk q ⟶ SimplexCategory.mk r) {X Y : C}
    (w : RWord (Wq W r) r (toDeg r X) (toDeg r Y)) :
    dMap W (θ ≫ θ') w = dMap W θ (dMap W θ' w) := by
  unfold dMap
  have h1 := RWord.map_restrict (opF θ') (opF_rel W θ') θ (w.restrict θ')
  have h2 := RWord.map_map (opF θ') (opF_rel W θ') (opF θ) (opF_rel W θ)
    ((w.restrict θ').restrict θ)
  have h3 := RWord.restrict_comp θ θ' w
  apply eq_of_heq
  refine HEq.trans (b := ((w.restrict θ').restrict θ).map (opF (θ ≫ θ')) (opF_rel W _))
    (heq_of_eq (congrArg (fun x => x.map (opF (θ ≫ θ')) (opF_rel W _)) h3)) ?_
  refine HEq.trans (map_heq_of_eq _ (V'' := Wq W p) (G := opF θ' ⋙ opF θ) _
    (fun _ _ _ h => opF_rel W θ _ (opF_rel W θ' _ h)) (opF_comp θ θ')) ?_
  exact heq_of_eq (h2.trans (congrArg (fun x => x.map (opF θ) (opF_rel W θ)) h1.symm))

lemma dMap_comp_word {p q : ℕ} (θ : SimplexCategory.mk p ⟶ SimplexCategory.mk q) {X Y Z : C}
    (w : RWord (Wq W q) q (toDeg q X) (toDeg q Y)) (w' : RWord (Wq W q) q (toDeg q Y) (toDeg q Z)) :
    dMap W θ (w.comp w') = (dMap W θ w).comp (dMap W θ w') := by
  unfold dMap
  rw [RWord.restrict_comp_word, RWord.map_comp]
  rfl

lemma dMap_nil {p q : ℕ} (θ : SimplexCategory.mk p ⟶ SimplexCategory.mk q) (X : C) :
    dMap W θ (RWord.nil q (toDeg q X)) = RWord.nil p (toDeg p X) := by
  unfold dMap
  rw [RWord.restrict_nil, RWord.map_nil]
  rfl

/-- **The bisimplicial set** `(q, p) ↦ H(C_q, W_q)(X, Y)_p`: the degreewise hammock construction,
with the degree operators acting through the relative functors `θ^*`. -/
noncomputable def bisimp (X Y : C) : SimplexCategoryᵒᵖ ⥤ SSet.{max u v} where
  obj n := hom (Wq W n.unop.len) (toDeg n.unop.len X) (toDeg n.unop.len Y)
  map {n m} θ := homMap (opF θ.unop) (opF_rel W θ.unop) _ _
  map_id n := by
    ext k w
    exact eq_of_heq ((map_heq_of_eq w (V'' := Wq W _) (G := 𝟭 _) (opF_rel W _)
      (fun _ _ _ h => h) (opF_id _)).trans (heq_of_eq (RWord.map_id w)))
  map_comp {n m k} f g := by
    ext j w
    exact eq_of_heq ((map_heq_of_eq w (V'' := Wq W _)
      (G := opF f.unop ⋙ opF g.unop) (opF_rel W _)
      (fun _ _ _ h => opF_rel W g.unop _ (opF_rel W f.unop _ h))
      (opF_comp g.unop f.unop)).trans (heq_of_eq (RWord.map_map _ _ _ _ w)))

/-- The width and degree operators commute (`RWord.map_restrict`). -/
lemma bisimp_commute {p q p' q' : ℕ} (θ : SimplexCategory.mk p ⟶ SimplexCategory.mk q)
    (θ' : SimplexCategory.mk p' ⟶ SimplexCategory.mk q') {X Y : C}
    (w : RWord (Wq W q) q' (toDeg q X) (toDeg q Y)) :
    (w.restrict θ').map (opF θ) (opF_rel W θ) = (w.map (opF θ) (opF_rel W θ)).restrict θ' :=
  (RWord.map_restrict _ _ θ' w).symm

/-- **The hom simplicial set** `D(C,W)(X,Y) = diag_q H(C_q, W_q)(X,Y)`. -/
noncomputable def dHom (X Y : C) : SSet.{max u v} where
  obj n := RWord (Wq W n.unop.len) n.unop.len (toDeg n.unop.len X) (toDeg n.unop.len Y)
  map {n m} θ := TypeCat.ofHom fun w => dMap W θ.unop w
  map_id n := by
    ext w
    exact congrArg Subtype.val (dMap_id W w)
  map_comp f g := by
    ext w
    exact congrArg Subtype.val (dMap_comp W g.unop f.unop w)

/-- `D(C,W)(X,Y)` is the diagonal of `bisimp`: its `n`-simplices are the `n`-simplices of
`H(C_n, W_n)(X,Y)`, and its operators are the diagonal operators. -/
lemma dHom_obj (X Y : C) (n : SimplexCategoryᵒᵖ) :
    (dHom W X Y).obj n = ((bisimp W X Y).obj n).obj n := rfl

lemma dHom_map (X Y : C) {n m : SimplexCategoryᵒᵖ} (θ : n ⟶ m) (w : (dHom W X Y).obj n) :
    (dHom W X Y).map θ w = ((bisimp W X Y).map θ).app m (((bisimp W X Y).obj n).map θ w) := rfl

/-- The objects of `D(C,W)`: those of `C`. -/
def DCat (_W : MorphismProperty C) : Type u := C

/-- Composition in `D(C,W)`: degreewise normalized concatenation. -/
noncomputable def dComp (X Y Z : C) : dHom W X Y ⊗ dHom W Y Z ⟶ dHom W X Z where
  app n := TypeCat.ofHom fun p => RWord.comp p.1 p.2
  naturality n m θ := by
    ext p
    exact (dMap_comp_word W θ.unop p.1 p.2).symm

/-- The unit of `D(C,W)`: the empty word. -/
noncomputable def dId (X : C) : 𝟙_ SSet.{max u v} ⟶ dHom W X X where
  app n := TypeCat.ofHom fun _ => RWord.nil n.unop.len (toDeg _ X)
  naturality n m θ := by
    ext p
    exact (dMap_nil W θ.unop X).symm

/-- **`D(C,W)` is a simplicial category** with degreewise composition. -/
noncomputable instance instEnrichedCategory : EnrichedCategory SSet.{max u v} (DCat W) where
  Hom X Y := dHom W X Y
  id X := dId W X
  comp X Y Z := dComp W X Y Z
  id_comp X Y := by
    ext n w
    exact RWord.nil_comp _
  comp_id X Y := by
    ext n w
    exact RWord.comp_nil _
  assoc W' X Y Z := by
    ext n ⟨f, g, h⟩
    exact RWord.comp_assoc f g h

/-! ### The comparison map `a : H(C₀, W) → D(C, W)` -/

/-- `a` in degree `q`: the constant-simplex degeneracy applied to every entry. -/
noncomputable def aApp (q : ℕ) {X Y : C} (w : RWord W q X Y) :
    RWord (Wq W q) q (toDeg q X) (toDeg q Y) :=
  w.map (degF q) (degF_rel W q)

lemma aApp_natural {p q : ℕ} (θ : SimplexCategory.mk p ⟶ SimplexCategory.mk q) {X Y : C}
    (w : RWord W q X Y) : aApp W p (w.restrict θ) = dMap W θ (aApp W q w) := by
  unfold aApp dMap
  have h1 := RWord.map_restrict (degF q) (degF_rel W q) θ w
  have h2 := RWord.map_map (degF q) (degF_rel W q) (opF θ) (opF_rel W θ) (w.restrict θ)
  apply eq_of_heq
  refine HEq.trans (map_heq_of_eq (w.restrict θ) (V'' := Wq W p) (F := degF p)
    (G := degF q ⋙ opF θ) (degF_rel W p) (fun _ _ _ h => opF_rel W θ _ (degF_rel W q _ h))
    (degF_opF θ).symm) ?_
  exact heq_of_eq (h2.trans (congrArg (fun x => x.map (opF θ) (opF_rel W θ)) h1.symm))

/-- **`a : H(C₀, W) → D(C, W)`** on hom simplicial sets. -/
noncomputable def aHom (X Y : C) : hom W X Y ⟶ dHom W X Y where
  app n := TypeCat.ofHom fun w => aApp W n.unop.len w
  naturality n m θ := by
    ext w
    exact aApp_natural W θ.unop w

/-- **The enriched functor `a : H(C₀, W) ⥤ D(C, W)`**, the identity on objects. -/
noncomputable def aFunctor : EnrichedFunctor SSet.{max u v} (HCat W) (DCat W) where
  obj X := X
  map X Y := aHom W X Y
  map_id X := by
    ext n w
    exact RWord.map_nil (degF n.unop.len) (degF_rel W _) X
  map_comp X Y Z := by
    ext n w
    exact RWord.map_comp (degF n.unop.len) (degF_rel W _) w.1 w.2

/-! ### Single forward columns -/

section Single

variable {D' : Type u} [Category.{v} D'] {V' : MorphismProperty D'} [V'.IsMultiplicative]
  {E' : Type u} [Category.{v} E'] {V'' : MorphismProperty E'} [V''.IsMultiplicative]

omit [SimplicialCategory C] [W.IsMultiplicative] in
/-- The width-`q` word with `q+1` equal rows: the single forward column `f` with identity vertical
arrows. -/
def colWord (V : MorphismProperty D') [V.IsMultiplicative] (q : ℕ) {X Y : D'} (f : X ⟶ Y) :
    HammockWord (W := V) q X Y :=
  Quiver.Path.nil.cons (Column.fwd ((Functor.const _).map f) :
    VChain.const (W := V) q X ⟶ VChain.const q Y)

omit [SimplicialCategory C] [W.IsMultiplicative] in
lemma fwd_cast2 {q : ℕ} {a a' b b' : VChain V'' q} (ha : a = a') (hb : b = b') (α : a.F ⟶ b.F) :
    Quiver.Hom.cast ha hb (Column.fwd α : a ⟶ b) =
      Column.fwd (eqToHom (congrArg VChain.F ha).symm ≫ α ≫ eqToHom (congrArg VChain.F hb)) := by
  subst ha hb
  rw [Quiver.Hom.cast_rfl_rfl]
  simp

omit [SimplicialCategory C] [W.IsMultiplicative] in
lemma cast_single {q : ℕ} {a b a' b' : VChain V'' q} (ha : a = a') (hb : b = b') (e : a ⟶ b) :
    (Quiver.Path.nil.cons e : Quiver.Path a b).cast ha hb =
      Quiver.Path.nil.cons (Quiver.Hom.cast ha hb e) := by
  subst ha hb
  rfl

omit [SimplicialCategory C] [W.IsMultiplicative] in
/-- A relative functor sends a single forward column to the single forward column of the image. -/
lemma wordMap_colWord (F : D' ⥤ E') (hF : V' ≤ V''.inverseImage F) (q : ℕ) {X Y : D'}
    (f : X ⟶ Y) : wordMap F hF (colWord V' q f) = colWord V'' q (F.map f) := by
  unfold wordMap colWord
  refine (cast_single _ _ _).trans ?_
  erw [fwd_cast2]
  congr 2
  refine NatTrans.ext (funext fun i => ?_)
  erw [NatTrans.comp_app, NatTrans.comp_app, eqToHom_app, eqToHom_app, eqToHom_refl, eqToHom_refl,
    Category.id_comp, Category.comp_id]
  rfl

omit [SimplicialCategory C] [W.IsMultiplicative] in
/-- Row restriction of a repeated-row word is the repeated-row word. -/
lemma restrict_colWord {p q : ℕ} (θ : SimplexCategory.mk p ⟶ SimplexCategory.mk q) {X Y : D'}
    (f : X ⟶ Y) : (colWord V' q f).restrict θ = colWord V' p f := rfl

end Single

/-! ### The comparison map `e : C → D(C, W)` -/

/-- `e` in degree `q`: the repeated-row forward column of `f ∈ C(X,Y)_q` (an arrow of `C_q`;
`(toDeg q X ⟶ toDeg q Y) = C(X,Y)_q` by definition). -/
noncomputable def eApp (q : ℕ) {X Y : C} (f : toDeg q X ⟶ toDeg q Y) :
    RWord (Wq W q) q (toDeg q X) (toDeg q Y) :=
  ⟨norm (colWord (Wq W q) q f), norm_isReduced _⟩

lemma eApp_type (q : ℕ) (X Y : C) :
    (toDeg q X ⟶ toDeg q Y) = (sHom X Y).obj (op ⦋q⦌) := rfl

/-- **`e` is simplicial**: the degree operator takes the column `f` to the corresponding
simplex operator applied to `f`. -/
theorem eApp_natural {p q : ℕ} (θ : SimplexCategory.mk p ⟶ SimplexCategory.mk q) {X Y : C}
    (f : toDeg q X ⟶ toDeg q Y) :
    eApp W p ((opF θ).map f) = dMap W θ (eApp W q f) := by
  apply Subtype.ext
  change norm (colWord (Wq W p) p ((opF θ).map f)) =
    norm (wordMap (opF θ) (opF_rel W θ) (norm ((restrictQ θ).mapPath (norm (colWord _ q f)))))
  erw [norm_restrict_norm, norm_map_norm]
  have hr : (restrictQ θ).mapPath (colWord (Wq W q) q f) = colWord (Wq W q) p f := rfl
  erw [hr, wordMap_colWord]
  rfl

/-- **`e` preserves composition.** -/
theorem eApp_comp (q : ℕ) {X Y Z : C} (f : toDeg q X ⟶ toDeg q Y)
    (g : toDeg q Y ⟶ toDeg q Z) : eApp W q (f ≫ g) = (eApp W q f).comp (eApp W q g) := by
  apply Subtype.ext
  change norm (colWord (Wq W q) q (f ≫ g)) =
    norm ((norm (colWord _ q f)).comp (norm (colWord _ q g)))
  rw [norm_comp_norm_left, norm_comp_norm_right]
  refine (norm_eq_of_step ?_).symm
  unfold colWord
  rw [CategoryTheory.Functor.map_comp]
  exact Step.compFwd Quiver.Path.nil _ _ Quiver.Path.nil

/-- **`e` preserves units.** -/
theorem eApp_id (q : ℕ) (X : C) : eApp W q (𝟙 (toDeg q X)) = RWord.nil q (toDeg q X) := by
  apply Subtype.ext
  change norm (colWord (Wq W q) q (𝟙 (toDeg q X))) = _
  rw [colWord, norm_cons, norm_nil, CategoryTheory.Functor.map_id]
  exact push_id _ (Column.IsId.fwd _)

/-- **`e : C → D(C,W)`** on hom simplicial sets (after lifting `C(X,Y)` to the universe of
`D(C,W)`). -/
noncomputable def eHom (X Y : C) : (sHom X Y ⋙ uliftFunctor.{u, v}) ⟶ dHom W X Y where
  app n := TypeCat.ofHom fun x => eApp W n.unop.len x.down
  naturality n m θ := by
    ext x
    exact eApp_natural W θ.unop x.down

/-- `e` is compatible with the enriched compositions. -/
theorem eHom_comp (q : ℕ) {X Y Z : C} (f : (sHom X Y).obj (op ⦋q⦌))
    (g : (sHom Y Z).obj (op ⦋q⦌)) :
    eApp W q ((eComp SSet.{v} X Y Z).app (op ⦋q⦌) (f, g)) = (eApp W q f).comp (eApp W q g) :=
  eApp_comp W q f g

/-- `e` is compatible with the enriched units. -/
theorem eHom_id (q : ℕ) (X : C) :
    eApp W q ((eId SSet.{v} X).app (op ⦋q⦌) PUnit.unit) = RWord.nil q (toDeg q X) :=
  eApp_id W q X

/-- **`a` and `e` agree strictly on the ordinary category `C₀`**: for an ordinary arrow `f`, the
`q`-fold degeneracy of the vertex `toH0 f` is sent by `a` to the repeated-row forward column of
the constant `q`-simplex of `f`, which is `e` of that constant simplex; in every degree,
including degree zero and identity arrows. -/
theorem a_e_agree (q : ℕ) {X Y : C} (f : X ⟶ Y) :
    aApp W q (((toH0 W).map f : RWord W 0 X Y).restrict (toZeroD q)) =
      eApp W q ((degF q).map f) := by
  apply Subtype.ext
  change norm (wordMap (degF q) (degF_rel W q)
      (norm ((restrictQ (toZeroD q)).mapPath (norm (singleFwd f))))) = norm (colWord _ q _)
  erw [norm_restrict_norm, norm_map_norm]
  have : (restrictQ (toZeroD q)).mapPath (singleFwd (W := W) f) = colWord W q f := rfl
  erw [this, wordMap_colWord]

end StableAdams.GammaSpaceHomotopyTheory.DegreewiseHammockComparison.Hammock
