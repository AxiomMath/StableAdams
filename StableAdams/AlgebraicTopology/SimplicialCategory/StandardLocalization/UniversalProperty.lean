module

public import StableAdams.AlgebraicTopology.SimplicialCategory.StandardLocalization.DegreewiseLocalization
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The strict degreewise universal property of `S(C, U)`

For a
simplicial category `C` (`C : Type u`, `Category.{u} C`) with a degreewise marking `M`
(`U_n ⊆ C_n`) and `S = SCatM M` (`S_n = C_n[U_n⁻¹]`, `ℓ = lFun M`):

* `degFun G n : C_n ⥤ A_n`: the degree-`n` functor of a simplicial functor `G : C ⥤ A`;
* `lFun_inverts`: every degree of `ℓ` strictly inverts `U_n`;
* `liftS G hG : S ⥤ A`: the strict lift of a simplicial functor inverting every `U_n` in the degree
  categories `A_n`, assembled from the ordinary universal lifts (`Localization.Construction.lift`);
* `restrictS F = ℓ ⋙ F`, and `restrict_liftS`, `liftS_restrict`: restriction along `ℓ` and lifting
  are mutually inverse.

These are strict statements (strict inverses in `A_n`); no derived or higher universal property is
asserted.
-/

open CategoryTheory Opposite Simplicial MonoidalCategory EnrichedCategory

universe w u

noncomputable section

namespace StableAdams.GammaSpaceHomotopyTheory.StandardLocalizationComparison.SLocU

open StableAdams.GammaSpaceHomotopyTheory.DegreewiseHammockComparison.Hammock StableAdams.GammaSpaceHomotopyTheory.SignedWordHammockDiagram.SignedWord StableAdams.GammaSpaceHomotopyTheory.DegreewiseStandardLocalization.StdLoc

variable {C : Type u} [Category.{u} C] [SimplicialCategory C] (M : DegMarking C)
  {A : Type w} [Category.{u} A] [SimplicialCategory A]

/-! ### Degree functors -/

/-- **The degree-`n` functor** `G_n : C_n ⥤ A_n` of a simplicial functor `G : C ⥤ A`. -/
def degFun {B : Type*} [Category.{u} B] [SimplicialCategory B] (G : EnrichedFunctor SSet.{u} B A)
    (n : ℕ) : Deg B n ⥤ Deg A n where
  obj x := G.obj (show B from x)
  map {x y} f := (G.map (show B from x) (show B from y)).app (op ⦋n⦌) f
  map_id x := by
    have := ConcreteCategory.congr_hom (NatTrans.congr_app (G.map_id (show B from x)) (op ⦋n⦌))
      PUnit.unit
    exact this
  map_comp {x y z} f g := by
    have := ConcreteCategory.congr_hom
      (NatTrans.congr_app (G.map_comp (show B from x) (show B from y) (show B from z)) (op ⦋n⦌))
      (show ((SimplicialCategory.sHom (show B from x) (show B from y)) ⊗
        (SimplicialCategory.sHom (show B from y) (show B from z))).obj (op ⦋n⦌) from (f, g))
    exact this

lemma degFun_map {B : Type*} [Category.{u} B] [SimplicialCategory B]
    (G : EnrichedFunctor SSet.{u} B A) (n : ℕ) {x y : Deg B n} (f : x ⟶ y) :
    (degFun G n).map f = (G.map (show B from x) (show B from y)).app (op ⦋n⦌) f := rfl

/-- `θ^* ⋙ G_p = G_q ⋙ θ^*` (simpliciality of `G`). -/
lemma opF_degFun {B : Type*} [Category.{u} B] [SimplicialCategory B]
    (G : EnrichedFunctor SSet.{u} B A) {p q : ℕ}
    (θ : SimplexCategory.mk p ⟶ SimplexCategory.mk q) :
    opF (C := B) θ ⋙ degFun G p = degFun G q ⋙ opF (C := A) θ := by
  refine CategoryTheory.Functor.ext (fun _ => rfl) fun x y f => ?_
  erw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id]
  exact ConcreteCategory.congr_hom ((G.map (show B from x) (show B from y)).naturality θ.op) f

/-- A simplicial functor **strictly inverts the marking in every degree category**. -/
def InvertsDeg (G : EnrichedFunctor SSet.{u} C A) : Prop :=
  ∀ n : ℕ, (M.U n).IsInvertedBy (degFun G n)

/-! ### `ℓ` inverts the marking -/

/-- An isomorphism of `C_n[U_n⁻¹]` is an isomorphism of the degree category `S_n`. -/
lemma isIso_degS {n : ℕ} {x y : C} (g : (M.U n).Q.obj (toDeg n x) ⟶ (M.U n).Q.obj (toDeg n y))
    [IsIso g] : IsIso (show (toDeg n (toS M x) : Deg (SCatM M) n) ⟶ toDeg n (toS M y) from g) :=
  ⟨⟨show (M.U n).Q.obj (toDeg n y) ⟶ (M.U n).Q.obj (toDeg n x) from inv g,
    IsIso.hom_inv_id g, IsIso.inv_hom_id g⟩⟩

/-- **Every degree of `ℓ` strictly inverts `U_n`.** -/
theorem lFun_inverts : InvertsDeg (A := SCatM M) M (lFun M) := fun n x y f hf => by
  have : IsIso ((M.U n).Q.map f) := MorphismProperty.Q_inverts (M.U n) f hf
  exact @isIso_degS _ _ _ M n x y ((M.U n).Q.map f) this

/-! ### The strict lift -/

variable {M}

variable (G : EnrichedFunctor SSet.{u} C A) (hG : InvertsDeg M G)

/-- The degree-`n` lift `C_n[U_n⁻¹] ⥤ A_n`. -/
abbrev Ln (n : ℕ) : (M.U n).Localization ⥤ Deg A n :=
  Localization.Construction.lift (degFun G n) (hG n)

lemma Ln_map_Q (n : ℕ) {x y : Deg C n} (f : x ⟶ y) :
    (Ln G hG n).map ((M.U n).Q.map f) = (degFun G n).map f :=
  lift_map_Q _ _ f

lemma Ln_natural {p q : ℕ} (θ : SimplexCategory.mk p ⟶ SimplexCategory.mk q) :
    Ln G hG q ⋙ opF (C := A) θ = Lop M θ ⋙ Ln G hG p := by
  apply Localization.Construction.uniq
  rw [← Functor.assoc, Localization.Construction.fac, ← Functor.assoc, Lop_fac, Functor.assoc,
    Localization.Construction.fac, opF_degFun]

lemma Ln_natural_map {p q : ℕ} (θ : SimplexCategory.mk p ⟶ SimplexCategory.mk q) {x y : C}
    (f : (M.U q).Q.obj (toDeg q x) ⟶ (M.U q).Q.obj (toDeg q y)) :
    (opF (C := A) θ).map ((Ln G hG q).map f) = (Ln G hG p).map ((Lop M θ).map f) := by
  have := Functor.congr_hom (Ln_natural G hG θ) f
  erw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id] at this
  exact this

/-- **The strict lift `S(C, U) ⥤ A`** of a simplicial functor inverting every `U_n`. -/
def liftS : EnrichedFunctor SSet.{u} (SCatM M) A where
  obj x := G.obj (show C from x)
  map x y :=
    { app n := TypeCat.ofHom fun f => (Ln G hG n.unop.len).map f
      naturality n m θ := by
        ext f
        exact (Ln_natural_map G hG θ.unop f).symm }
  map_id x := by
    ext n t
    exact (Ln G hG n.unop.len).map_id ((M.U _).Q.obj (toDeg _ (show C from x)))
  map_comp x y z := by
    ext n p
    exact (Ln G hG n.unop.len).map_comp (X := (M.U _).Q.obj (toDeg _ (show C from x)))
      (Y := (M.U _).Q.obj (toDeg _ (show C from y)))
      (Z := (M.U _).Q.obj (toDeg _ (show C from z))) p.1 p.2

lemma liftS_map_app (x y : SCatM M) (n : SimplexCategoryᵒᵖ)
    (f : (SimplicialCategory.sHom x y).obj n) :
    ((liftS G hG).map x y).app n f = (Ln G hG n.unop.len).map f := rfl

variable (M) in
/-- **Restriction along `ℓ`.** -/
def restrictS (F : EnrichedFunctor SSet.{u} (SCatM M) A) : EnrichedFunctor SSet.{u} C A :=
  (lFun M).comp SSet F

lemma restrictS_inverts (F : EnrichedFunctor SSet.{u} (SCatM M) A) :
    InvertsDeg M (restrictS M F) := by
  intro n x y f hf
  have h := lFun_inverts M n f hf
  exact Functor.map_isIso (degFun F n) ((degFun (lFun M) n).map f)

/-- **Restriction of the lift is the original functor.** -/
theorem restrict_liftS : restrictS M (liftS G hG) = G :=
  EnrichedFunctor.ext _ (fun _ => rfl) fun x y =>
    (Category.comp_id _).trans (by ext n f; exact Ln_map_Q G hG n.unop.len f)

/-- The functor of a simplicial functor out of `S(C,U)` on the degree-`n` localization. -/
def locFun (F : EnrichedFunctor SSet.{u} (SCatM M) A) (n : ℕ) :
    (M.U n).Localization ⥤ Deg A n where
  obj X := F.obj (show C from X.as.obj)
  map {X Y} f := (F.map (show C from X.as.obj) (show C from Y.as.obj)).app (op ⦋n⦌) f
  map_id X := degFun_map F n (𝟙 (show Deg (SCatM M) n from X.as.obj)) ▸
    (degFun F n).map_id (show Deg (SCatM M) n from X.as.obj)
  map_comp {X Y Z} f g := (degFun F n).map_comp
    (X := (show Deg (SCatM M) n from X.as.obj)) (Y := (show Deg (SCatM M) n from Y.as.obj))
    (Z := (show Deg (SCatM M) n from Z.as.obj)) f g

/-- **Lifting the restriction recovers the functor.** -/
theorem liftS_restrict (F : EnrichedFunctor SSet.{u} (SCatM M) A) :
    liftS (restrictS M F) (restrictS_inverts F) = F := by
  have key : ∀ n, Ln (restrictS M F) (restrictS_inverts F) n = locFun F n := fun n =>
    Localization.Construction.uniq _ _ ((Localization.Construction.fac _ _).trans
      (CategoryTheory.Functor.ext (fun _ => rfl) fun x y f => by
        erw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id]
        rfl))
  refine EnrichedFunctor.ext _ (fun _ => rfl) fun x y => ?_
  refine (Category.comp_id _).trans ?_
  ext n f
  have := Functor.congr_hom (key n.unop.len) f
  erw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id] at this
  exact this

end StableAdams.GammaSpaceHomotopyTheory.StandardLocalizationComparison.SLocU
