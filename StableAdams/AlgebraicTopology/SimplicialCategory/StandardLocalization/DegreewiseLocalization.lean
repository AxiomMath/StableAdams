module

public import StableAdams.AlgebraicTopology.SimplicialCategory.StandardLocalization.DiagonalHammock
public import Mathlib.Order.CompletePartialOrder
public import StableAdams.AlgebraicTopology.SimplicialCategory.HammockLocalization.Components
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar
import StableAdams.AlgebraicTopology.SimplicialCategory.HammockLocalization.FreeCategory.RowEvaluation
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Degreewise ordinary localization of a simplicial relative category and row evaluation


For a simplicial category `C` with a degreewise marking `M` (`U_q ⊆ C_q`):

* `Lop θ : C_q[U_q⁻¹] ⥤ C_p[U_p⁻¹]`: the functor induced by the relative functor
  `θ^* : C_q ⥤ C_p` on Mathlib's localization construction (the signed-path quotient), `Q ⋙ Lop θ = θ^* ⋙ Q` (`Lop_fac`),
  strictly functorial (`Lop_id`, `Lop_comp`), the identity on objects (`Lop_obj`, by `rfl`);
* `sHomL M x y`: `n ↦ C_n[U_n⁻¹](Q x, Q y)`, with the actual object identification `Q.obj`;
  `SCatM M` is the simplicial category `S(C, U)` with degreewise composition in the localizations
  (ordinary category: `C_0[U_0⁻¹]`);
* `lApp`/`lFun`: the ordinary localization maps `C_n ⥤ C_n[U_n⁻¹]`, a simplicial functor;
* `bApp`/`bFun`: **row evaluation** `D(C, U) ⥤ S(C, U)`: a width-`n` hammock of `(C_n, U_n)` is
  sent to the evaluation of its row `0` in `C_n[U_n⁻¹]`; every row gives the same value
  (`bApp_row`), so this is "any of its rows"; it is simplicial (`bApp_natural`) and preserves
  composition and units;
* `bApp_jApp`: `b ∘ j = ℓ` on every simplex.
-/

open CategoryTheory Opposite Simplicial MonoidalCategory EnrichedCategory

universe v u

noncomputable section

namespace StableAdams.GammaSpaceHomotopyTheory.DegreewiseStandardLocalization.StdLoc

open StableAdams.GammaSpaceHomotopyTheory.RelativeCategoryHammocks.Hammock StableAdams.GammaSpaceHomotopyTheory.HammockColumnNormalization.Hammock StableAdams.GammaSpaceHomotopyTheory.DegreewiseHammockComparison.Hammock
  StableAdams.GammaSpaceHomotopyTheory.SignedWordHammockDiagram.SignedWord StableAdams.GammaSpaceHomotopyTheory.ReducedFreeAlgebraMonad.HammockPi0

/-! ### Row evaluation under relative functors (generic) -/

section Generic

variable {A : Type*} [Category A] {V : MorphismProperty A}
  {B : Type*} [Category B] {V' : MorphismProperty B}

lemma lift_map_Q (G : A ⥤ B) (hG : V.IsInvertedBy G) {x y : A} (f : x ⟶ y) :
    (Localization.Construction.lift G hG).map (V.Q.map f) = G.map f := by
  have := Functor.congr_hom (Localization.Construction.fac G hG) f
  erw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id] at this
  exact this

/-- `F ⋙ Q` inverts `V`. -/
lemma inverts_of_rel (F : A ⥤ B) (hF : V ≤ V'.inverseImage F) : V.IsInvertedBy (F ⋙ V'.Q) :=
  fun _ _ f hf => MorphismProperty.Q_inverts V' _ (hF _ hf)

variable {q : ℕ} [V.IsMultiplicative] [V'.IsMultiplicative] (F : A ⥤ B)
  (hF : V ≤ V'.inverseImage F)

lemma evCol_mapQ (i : Fin (q + 1)) {c d : VChain V q} (e : Column c d) :
    evCol i ((mapQ F hF).map e) =
      (Localization.Construction.lift (F ⋙ V'.Q) (inverts_of_rel F hF)).map (evCol i e) := by
  cases e with
  | fwd α => exact (lift_map_Q (V := V) (F ⋙ V'.Q) (inverts_of_rel F hF) (α.app i)).symm
  | bwd β hβ =>
    have : IsIso (V.Q.map (β.app i)) := MorphismProperty.Q_inverts V _ (hβ i)
    have : IsIso (V'.Q.map (F.map (β.app i))) := MorphismProperty.Q_inverts V' _ (hF _ (hβ i))
    change @inv _ _ _ _ (V'.Q.map (F.map (β.app i))) _ = _
    apply IsIso.inv_eq_of_hom_inv_id
    let L := Localization.Construction.lift (F ⋙ V'.Q) (inverts_of_rel F hF)
    have h2 : L.map (V.Q.map (β.app i)) = V'.Q.map (F.map (β.app i)) :=
      lift_map_Q (V := V) (F ⋙ V'.Q) (inverts_of_rel F hF) (β.app i)
    have h4 : L.map (V.Q.map (β.app i)) ≫ L.map (inv (V.Q.map (β.app i))) = 𝟙 _ := by
      rw [← CategoryTheory.Functor.map_comp, IsIso.hom_inv_id, CategoryTheory.Functor.map_id]
    exact (congrArg (fun k : L.obj (V.Q.obj (d.F.obj i)) ⟶ L.obj (V.Q.obj (c.F.obj i)) =>
      k ≫ L.map (inv (V.Q.map (β.app i)))) h2.symm).trans h4

lemma evRow_mapQ (i : Fin (q + 1)) {c d : VChain V q} (r : Quiver.Path c d) :
    evRow i ((mapQ F hF).mapPath r) =
      (Localization.Construction.lift (F ⋙ V'.Q) (inverts_of_rel F hF)).map (evRow i r) := by
  induction r with
  | nil => exact (CategoryTheory.Functor.map_id
      (Localization.Construction.lift (F ⋙ V'.Q) (inverts_of_rel F hF)) (V.Q.obj (c.F.obj i))).symm
  | cons r e ih =>
    rw [Prefunctor.mapPath_cons]
    change evRow i ((mapQ F hF).mapPath r) ≫ evCol i ((mapQ F hF).map e) = _
    rw [ih, evCol_mapQ]
    exact (CategoryTheory.Functor.map_comp _ _ _).symm

omit [V'.IsMultiplicative] in
lemma evRow_cast_heq (i : Fin (q + 1)) {a b a' b' : VChain V' q} (ha : a = a') (hb : b = b')
    (r : Quiver.Path a b) : HEq (evRow i (r.cast ha hb)) (evRow i r) := by
  subst ha hb
  rfl

/-- **Row evaluation commutes with a relative functor.** -/
lemma evRow_wordMap (i : Fin (q + 1)) {x y : A} (w : HammockWord (W := V) q x y) :
    evRow i (StableAdams.GammaSpaceHomotopyTheory.HammockColumnNormalization.Hammock.wordMap F hF w) =
      (Localization.Construction.lift (F ⋙ V'.Q) (inverts_of_rel F hF)).map (evRow i w) := by
  unfold StableAdams.GammaSpaceHomotopyTheory.HammockColumnNormalization.Hammock.wordMap
  exact eq_of_heq ((evRow_cast_heq i _ _ ((mapQ F hF).mapPath w)).trans
    (heq_of_eq (evRow_mapQ F hF i w)))

lemma evRow_rmap (i : Fin (q + 1)) {x y : A} (w : RWord V q x y) :
    evRow i (w.map F hF).1 =
      (Localization.Construction.lift (F ⋙ V'.Q) (inverts_of_rel F hF)).map (evRow i w.1) := by
  change evRow i (norm (wordMap F hF w.1)) = _
  rw [evRow_norm, evRow_wordMap]

end Generic

variable {C : Type u} [Category.{v} C] [SimplicialCategory C] (M : DegMarking C)

/-! ### The degreewise localizations -/

/-- **`θ^*` on the localizations** `C_q[U_q⁻¹] ⥤ C_p[U_p⁻¹]`. -/
def Lop {p q : ℕ} (θ : SimplexCategory.mk p ⟶ SimplexCategory.mk q) :
    (M.U q).Localization ⥤ (M.U p).Localization :=
  Localization.Construction.lift (opF θ ⋙ (M.U p).Q) (inverts_of_rel _ (M.compat θ))

lemma Lop_fac {p q : ℕ} (θ : SimplexCategory.mk p ⟶ SimplexCategory.mk q) :
    (M.U q).Q ⋙ Lop M θ = opF θ ⋙ (M.U p).Q :=
  Localization.Construction.fac _ _

lemma Lop_obj {p q : ℕ} (θ : SimplexCategory.mk p ⟶ SimplexCategory.mk q) (X : C) :
    (Lop M θ).obj ((M.U q).Q.obj (toDeg q X)) = (M.U p).Q.obj (toDeg p X) := rfl

lemma Lop_map_Q {p q : ℕ} (θ : SimplexCategory.mk p ⟶ SimplexCategory.mk q) {X Y : Deg C q}
    (f : X ⟶ Y) : (Lop M θ).map ((M.U q).Q.map f) = (M.U p).Q.map ((opF θ).map f) :=
  lift_map_Q _ _ f

lemma Lop_id (q : ℕ) : Lop M (𝟙 (SimplexCategory.mk q)) = 𝟭 _ := by
  apply Localization.Construction.uniq
  rw [Lop_fac, opF_id, Functor.id_comp, Functor.comp_id]

lemma Lop_comp {p q r : ℕ} (θ : SimplexCategory.mk p ⟶ SimplexCategory.mk q)
    (θ' : SimplexCategory.mk q ⟶ SimplexCategory.mk r) :
    Lop M (θ ≫ θ') = Lop M θ' ⋙ Lop M θ := by
  apply Localization.Construction.uniq
  rw [Lop_fac, opF_comp, ← Functor.assoc, Lop_fac]
  simp only [Functor.assoc, Lop_fac]

lemma Lop_id_map (q : ℕ) {X Y : C} (f : (M.U q).Q.obj (toDeg q X) ⟶ (M.U q).Q.obj (toDeg q Y)) :
    (Lop M (𝟙 (SimplexCategory.mk q))).map f = f := by
  have := Functor.congr_hom (Lop_id M q) f
  erw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id] at this
  exact this

lemma Lop_comp_map {p q r : ℕ} (θ : SimplexCategory.mk p ⟶ SimplexCategory.mk q)
    (θ' : SimplexCategory.mk q ⟶ SimplexCategory.mk r) {X Y : C}
    (f : (M.U r).Q.obj (toDeg r X) ⟶ (M.U r).Q.obj (toDeg r Y)) :
    (Lop M (θ ≫ θ')).map f = (Lop M θ).map ((Lop M θ').map f) := by
  have := Functor.congr_hom (Lop_comp M θ θ') f
  erw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id] at this
  exact this

/-- **The hom simplicial set** `S(C,U)(X,Y)`: `n ↦ C_n[U_n⁻¹](Q X, Q Y)`. -/
def sHomL (X Y : C) : SSet.{max u v} where
  obj n := (M.U n.unop.len).Q.obj (toDeg _ X) ⟶ (M.U n.unop.len).Q.obj (toDeg _ Y)
  map {n m} θ := TypeCat.ofHom fun f => (Lop M θ.unop).map f
  map_id n := by
    ext f
    exact Lop_id_map M _ f
  map_comp f g := by
    ext w
    exact Lop_comp_map M g.unop f.unop w

lemma sHomL_map_apply (X Y : C) {n m : SimplexCategoryᵒᵖ} (θ : n ⟶ m) (f : (sHomL M X Y).obj n) :
    (sHomL M X Y).map θ f = (Lop M θ.unop).map f := rfl

/-- The objects of `S(C, U)`: those of `C` (identified with those of every `C_n[U_n⁻¹]` by
`Q.obj`). -/
def SCatM (_M : DegMarking C) : Type u := C

/-- An object of `C` as an object of `S(C, U)`. -/
def toS (X : C) : SCatM M := X

/-- The ordinary category of `S(C,U)`: `C_0[U_0⁻¹]` on the objects of `C`. -/
instance : Category.{max u v} (SCatM M) where
  Hom X Y := (M.U 0).Q.obj (toDeg 0 (show C from X)) ⟶ (M.U 0).Q.obj (toDeg 0 (show C from Y))
  id X := 𝟙 _
  comp f g := f ≫ g
  id_comp := Category.id_comp
  comp_id := Category.comp_id
  assoc := Category.assoc

/-- Composition of `S(C,U)`: degreewise composition in the localizations. -/
def sCompL (X Y Z : C) : sHomL M X Y ⊗ sHomL M Y Z ⟶ sHomL M X Z where
  app n := TypeCat.ofHom fun p => p.1 ≫ p.2
  naturality n m θ := by
    ext p
    exact ((Lop M θ.unop).map_comp (X := (M.U _).Q.obj (toDeg _ X))
      (Y := (M.U _).Q.obj (toDeg _ Y)) (Z := (M.U _).Q.obj (toDeg _ Z)) p.1 p.2).symm

/-- Units of `S(C,U)`. -/
def sIdL (X : C) : 𝟙_ SSet.{max u v} ⟶ sHomL M X X where
  app n := TypeCat.ofHom fun _ => 𝟙 _
  naturality n m θ := by
    ext p
    exact ((Lop M θ.unop).map_id ((M.U _).Q.obj (toDeg _ X))).symm

/-- **`S(C, U)` is a simplicial category.** -/
instance : SimplicialCategory (SCatM M) where
  Hom X Y := sHomL M X Y
  id X := sIdL M X
  comp X Y Z := sCompL M X Y Z
  id_comp X Y := by
    ext n w
    exact Category.id_comp _
  comp_id X Y := by
    ext n w
    exact Category.comp_id _
  assoc W' X Y Z := by
    ext n ⟨f, g, h⟩
    exact Category.assoc f g h
  homEquiv {X Y} := (SSet.unitHomEquiv (sHomL M X Y)).symm
  homEquiv_id X := by
    ext K w
    exact (Lop M (SimplexCategory.const K.unop ⦋0⦌ 0)).map_id _
  homEquiv_comp f g := by
    ext K w
    exact (Lop M (SimplexCategory.const K.unop ⦋0⦌ 0)).map_comp f g

lemma sHom_sCatM (X Y : SCatM M) : SimplicialCategory.sHom X Y = sHomL M X Y := rfl

/-! ### The ordinary localization maps `ℓ` -/

/-- `ℓ` in degree `q`: the localization functor `C_q ⥤ C_q[U_q⁻¹]` on `C(X,Y)_q`. -/
def lApp (q : ℕ) {X Y : C} (f : toDeg q X ⟶ toDeg q Y) :
    (M.U q).Q.obj (toDeg q X) ⟶ (M.U q).Q.obj (toDeg q Y) :=
  (M.U q).Q.map f

lemma lApp_natural {p q : ℕ} (θ : SimplexCategory.mk p ⟶ SimplexCategory.mk q) {X Y : C}
    (f : toDeg q X ⟶ toDeg q Y) : lApp M p ((opF θ).map f) = (Lop M θ).map (lApp M q f) :=
  (Lop_map_Q M θ f).symm

/-! ### Row evaluation `b` -/

/-- `b` in degree `n`: evaluate row `0` of the width-`n` hammock in `C_n[U_n⁻¹]`. -/
def bApp (n : ℕ) {X Y : C} (w : RWord (M.U n) n (toDeg n X) (toDeg n Y)) :
    (M.U n).Q.obj (toDeg n X) ⟶ (M.U n).Q.obj (toDeg n Y) :=
  evRow 0 w.1

/-- **Every row evaluates alike**, so `b` evaluates "any of the rows". -/
theorem bApp_row (n : ℕ) {X Y : C} (w : RWord (M.U n) n (toDeg n X) (toDeg n Y))
    (i : Fin (n + 1)) : evRow i w.1 = bApp M n w :=
  StableAdams.GammaSpaceHomotopyTheory.FreeFactorHammockSplitting.RE.evRow_eq_zero w.1 i

/-- **`b` is simplicial.** -/
theorem bApp_natural {p q : ℕ} (θ : SimplexCategory.mk p ⟶ SimplexCategory.mk q) {X Y : C}
    (w : RWord (M.U q) q (toDeg q X) (toDeg q Y)) :
    bApp M p (dMapM M θ w) = (Lop M θ).map (bApp M q w) := by
  unfold bApp dMapM
  refine (evRow_rmap (F := opF θ) (hF := M.compat θ) 0 (w.restrict θ)).trans ?_
  change (Lop M θ).map _ = (Lop M θ).map _
  congr 1
  change evRow 0 (norm (HammockWord.restrict θ w.1)) = _
  rw [evRow_norm]
  exact (evRow_restrict θ 0 w.1).trans (bApp_row M q w _)

theorem bApp_comp (n : ℕ) {X Y Z : C} (w : RWord (M.U n) n (toDeg n X) (toDeg n Y))
    (w' : RWord (M.U n) n (toDeg n Y) (toDeg n Z)) :
    bApp M n (w.comp w') = bApp M n w ≫ bApp M n w' := by
  unfold bApp
  change evRow 0 (norm (w.1.comp w'.1)) = _
  rw [evRow_norm, evRow_comp]
  rfl

theorem bApp_nil (n : ℕ) (X : C) : bApp M n (RWord.nil n (toDeg n X)) = 𝟙 _ := rfl

/-- **`b ∘ j = ℓ`**: the constant forward column evaluates to the localization of its arrow. -/
theorem bApp_jApp (n : ℕ) {X Y : C} (f : toDeg n X ⟶ toDeg n Y) :
    bApp M n (jApp M n f) = lApp M n f := by
  unfold bApp jApp lApp
  change evRow 0 (norm (colWord (M.U n) n f)) = _
  rw [evRow_norm]
  change 𝟙 _ ≫ (M.U n).Q.map (((Functor.const _).map f).app 0) = _
  rw [Category.id_comp]
  rfl

/-- **The simplicial functor `b : D(C,U) ⥤ S(C,U)`** (row evaluation). -/
def bFun : EnrichedFunctor SSet.{max u v} (DCatM M) (SCatM M) where
  obj X := toS M (show C from X)
  map X Y :=
    { app n := TypeCat.ofHom fun w => bApp M n.unop.len w
      naturality n m θ := by
        ext w
        exact bApp_natural M θ.unop w }
  map_id X := by
    ext n t
    exact bApp_nil M n.unop.len X
  map_comp X Y Z := by
    ext n p
    exact bApp_comp M n.unop.len p.1 p.2

lemma bFun_map_app (X Y : DCatM M) (n : SimplexCategoryᵒᵖ) (w : (dHomM M X Y).obj n) :
    ((bFun M).map X Y).app n w = evRow 0 w.1 := rfl

end StableAdams.GammaSpaceHomotopyTheory.DegreewiseStandardLocalization.StdLoc

namespace StableAdams.GammaSpaceHomotopyTheory.DegreewiseStandardLocalization.StdLoc

open StableAdams.GammaSpaceHomotopyTheory.DegreewiseHammockComparison.Hammock StableAdams.GammaSpaceHomotopyTheory.SignedWordHammockDiagram.SignedWord

variable {C : Type u} [Category.{u} C] [SimplicialCategory C] (M : DegMarking C)

/-- **The simplicial functor `ℓ : C ⥤ S(C, U)`**: the ordinary localization map in every
degree. -/
def lFun : EnrichedFunctor SSet.{u} C (SCatM M) where
  obj X := toS M X
  map X Y :=
    { app n := TypeCat.ofHom fun f => lApp M n.unop.len f
      naturality n m θ := by
        ext f
        exact lApp_natural M θ.unop f }
  map_id X := by
    ext n t
    exact (M.U _).Q.map_id _
  map_comp X Y Z := by
    ext n p
    exact (M.U _).Q.map_comp p.1 p.2

lemma lFun_map_app (X Y : C) (n : SimplexCategoryᵒᵖ) (f : (SimplicialCategory.sHom X Y).obj n) :
    ((lFun M).map X Y).app n f = (M.U n.unop.len).Q.map f := rfl

/-- **`b ∘ j = ℓ`** as simplicial functors. -/
theorem jFun_comp_bFun : (jFun M).comp SSet (bFun M) = lFun M :=
  EnrichedFunctor.ext _ (fun _ => rfl) fun X Y =>
    (Category.comp_id _).trans (by ext n f; exact bApp_jApp M n.unop.len f)

end StableAdams.GammaSpaceHomotopyTheory.DegreewiseStandardLocalization.StdLoc
