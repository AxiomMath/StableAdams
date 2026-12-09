module

public import StableAdams.AlgebraicTopology.GammaSpace.Basic
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.Linter.Style

@[expose] public section

/-!
# Zero-summand normalization of an unbased Γ-diagram

For any functor `A : FinPt ⥤ SSet.{v}` (unbased; any universe `v`):

* `incZ A X = A(0₊ → X) : A(0₊) ⟶ A(X)` is split by `retZ A X = A(X → 0₊)` (`incZ_retZ`), hence a
  monomorphism (`incZ_mono`); it is natural in all pointed maps (`incZ_map`);
* `normObj A z X`: the degreewise quotient `A(X)/im(incZ)`, pointed by the class of the image (any
  family `z` of elements of `A(0₊)` names it; the class does not depend on `z`, `point_indep`);
* `normGamma A z : GammaSpace.{v}`: the normalized diagram, strictly reduced (`A(0₊)/A(0₊)` is a point);
* `quotNat A z : A ⟶ normGamma ⋙ toSSet`: the quotient maps, natural in all pointed maps and
  simplicial operators; they are injective off the image (`quot_eq_iff`);
* `normMap`: functoriality in transformations `A ⟶ A'` (`normMap_id`, `normMap_comp`, compatible with
  the quotient maps).

No contractibility, singleton or weak-equivalence statement is used or asserted here.
-/

universe v

open CategoryTheory Opposite StableAdams.GammaSpaceHomotopyTheory

namespace StableAdams.AlgebraicPermutativeCategories

namespace EtGamma

variable (A : FinPt ⥤ SSet.{v})

/-- `A(0₊) ⟶ A(X)`. -/
abbrev incZ (X : FinPt) : A.obj (FinPt.of 0) ⟶ A.obj X := A.map (FinPt.fromZero X)

/-- `A(X) ⟶ A(0₊)`. -/
abbrev retZ (X : FinPt) : A.obj X ⟶ A.obj (FinPt.of 0) := A.map (FinPt.toZero X)

/-- **The zero inclusion is split by the unique map to `𝟎`.** -/
lemma incZ_retZ (X : FinPt) : incZ A X ≫ retZ A X = 𝟙 _ := by
  rw [← A.map_comp, FinPt.hom_zero_ext (FinPt.fromZero X ≫ FinPt.toZero X) (𝟙 _), A.map_id]

/-- **The zero inclusion is a (split) monomorphism of simplicial sets.** -/
instance incZ_mono (X : FinPt) : Mono (incZ A X) := (SplitMono.mk _ (incZ_retZ A X)).mono

/-- Naturality of the zero inclusion in all pointed maps. -/
lemma incZ_map {X Y : FinPt} (f : X ⟶ Y) : incZ A X ≫ A.map f = incZ A Y := by
  rw [← A.map_comp, FinPt.hom_zero_ext (FinPt.fromZero X ≫ f) (FinPt.fromZero Y)]

/-- Being in the image of the zero value. -/
def InIm (X : FinPt) (k : SimplexCategoryᵒᵖ) (p : (A.obj X).obj k) : Prop :=
  ∃ y, (incZ A X).app k y = p

lemma inIm_incZ (X : FinPt) (k : SimplexCategoryᵒᵖ) (y : (A.obj (FinPt.of 0)).obj k) :
    InIm A X k ((incZ A X).app k y) := ⟨y, rfl⟩

lemma inIm_obj_map (X : FinPt) {k k' : SimplexCategoryᵒᵖ} (θ : k ⟶ k') {p : (A.obj X).obj k}
    (h : InIm A X k p) : InIm A X k' ((A.obj X).map θ p) := by
  obtain ⟨y, rfl⟩ := h
  exact ⟨(A.obj _).map θ y, (NatTrans.naturality_apply (incZ A X) θ y)⟩

lemma inIm_map {X Y : FinPt} (f : X ⟶ Y) (k : SimplexCategoryᵒᵖ) {p : (A.obj X).obj k}
    (h : InIm A X k p) : InIm A Y k ((A.map f).app k p) := by
  obtain ⟨y, rfl⟩ := h
  refine ⟨y, ?_⟩
  rw [← NatTrans.comp_app_apply, incZ_map]

/-- The relation collapsing the image of the zero value. -/
def ZRel (X : FinPt) (k : SimplexCategoryᵒᵖ) (p q : (A.obj X).obj k) : Prop := InIm A X k p ∧ InIm A X k q

/-- `A(X)_k / im(A(0₊)_k)`. -/
abbrev NLevel (X : FinPt) (k : SimplexCategoryᵒᵖ) : Type v := Quot (ZRel A X k)

lemma eqvGen_zrel {X : FinPt} {k : SimplexCategoryᵒᵖ} {p q : (A.obj X).obj k}
    (h : Relation.EqvGen (ZRel A X k) p q) : p = q ∨ (InIm A X k p ∧ InIm A X k q) := by
  induction h with
  | rel _ _ h => exact Or.inr h
  | refl => exact Or.inl rfl
  | symm _ _ _ ih => rcases ih with rfl | ⟨h1, h2⟩; exacts [Or.inl rfl, Or.inr ⟨h2, h1⟩]
  | trans _ _ _ _ _ ih ih' =>
    rcases ih with rfl | ⟨h1, h2⟩
    · exact ih'
    · rcases ih' with rfl | ⟨_, h3⟩
      exacts [Or.inr ⟨h1, h2⟩, Or.inr ⟨h1, h3⟩]

/-- **The quotient is injective off the image.** -/
theorem quot_eq_iff {X : FinPt} {k : SimplexCategoryᵒᵖ} (p q : (A.obj X).obj k) :
    (Quot.mk (ZRel A X k) p = Quot.mk _ q) ↔ p = q ∨ (InIm A X k p ∧ InIm A X k q) := by
  refine ⟨fun h => eqvGen_zrel A (Quot.eqvGen_exact h), ?_⟩
  rintro (rfl | h)
  · rfl
  · exact Quot.sound h

variable (z : ∀ k, (A.obj (FinPt.of 0)).obj k)

/-- The point: the class of the image of the zero value. -/
def nPoint (X : FinPt) (k : SimplexCategoryᵒᵖ) : NLevel A X k := Quot.mk _ ((incZ A X).app k (z k))

/-- The point does not depend on the chosen zero element. -/
lemma point_indep (X : FinPt) (k : SimplexCategoryᵒᵖ) (y : (A.obj (FinPt.of 0)).obj k) :
    Quot.mk (ZRel A X k) ((incZ A X).app k y) = nPoint A z X k :=
  Quot.sound ⟨inIm_incZ A X k y, inIm_incZ A X k (z k)⟩

lemma mk_inIm_eq_point {X : FinPt} {k : SimplexCategoryᵒᵖ} {p : (A.obj X).obj k} (h : InIm A X k p) :
    Quot.mk (ZRel A X k) p = nPoint A z X k := by
  obtain ⟨y, rfl⟩ := h
  exact point_indep A z X k y

/-- The pointed level. -/
def nPointed (X : FinPt) (k : SimplexCategoryᵒᵖ) : Pointed.{v} := ⟨NLevel A X k, nPoint A z X k⟩

/-- The simplicial operators on the quotient. -/
def nLevelMap (X : FinPt) {k k' : SimplexCategoryᵒᵖ} (θ : k ⟶ k') : NLevel A X k → NLevel A X k' :=
  Quot.lift (fun p => Quot.mk _ ((A.obj X).map θ p)) fun _ _ h =>
    Quot.sound ⟨inIm_obj_map A X θ h.1, inIm_obj_map A X θ h.2⟩

lemma nLevelMap_mk (X : FinPt) {k k' : SimplexCategoryᵒᵖ} (θ : k ⟶ k') (p : (A.obj X).obj k) :
    nLevelMap A X θ (Quot.mk _ p) = Quot.mk _ ((A.obj X).map θ p) := rfl

lemma nLevelMap_point (X : FinPt) {k k' : SimplexCategoryᵒᵖ} (θ : k ⟶ k') :
    nLevelMap A X θ (nPoint A z X k) = nPoint A z X k' :=
  mk_inIm_eq_point A z (inIm_obj_map A X θ (inIm_incZ A X k (z k)))

/-- **The normalized value** `A(X)/im(A(0₊))`, a pointed simplicial set. -/
def normObj (X : FinPt) : PtSSet.{v} where
  obj k := nPointed A z X k
  map θ := ⟨nLevelMap A X θ, nLevelMap_point A z X θ⟩
  map_id k := Pointed.Hom.ext (funext fun q => by
    induction q using Quot.ind with
    | mk p => exact congrArg (Quot.mk _) (Functor.map_id_apply (A.obj X) k p))
  map_comp θ θ' := Pointed.Hom.ext (funext fun q => by
    induction q using Quot.ind with
    | mk p => exact congrArg (Quot.mk _) (Functor.map_comp_apply (A.obj X) θ θ' p))

/-- The structure map of a based map on the quotient. -/
def nMap {X Y : FinPt} (f : X ⟶ Y) (k : SimplexCategoryᵒᵖ) : NLevel A X k → NLevel A Y k :=
  Quot.lift (fun p => Quot.mk _ ((A.map f).app k p)) fun _ _ h =>
    Quot.sound ⟨inIm_map A f k h.1, inIm_map A f k h.2⟩

lemma nMap_mk {X Y : FinPt} (f : X ⟶ Y) (k : SimplexCategoryᵒᵖ) (p : (A.obj X).obj k) :
    nMap A f k (Quot.mk _ p) = Quot.mk _ ((A.map f).app k p) := rfl

lemma nMap_point {X Y : FinPt} (f : X ⟶ Y) (k : SimplexCategoryᵒᵖ) :
    nMap A f k (nPoint A z X k) = nPoint A z Y k :=
  mk_inIm_eq_point A z (inIm_map A f k (inIm_incZ A X k (z k)))

/-- **The normalized diagram** `𝐧 ↦ A(𝐧)/im(A(0₊))` on all based maps. -/
def normFunctor : FinPt ⥤ PtSSet.{v} where
  obj X := normObj A z X
  map {X Y} f :=
    { app := fun k => ⟨nMap A f k, nMap_point A z f k⟩
      naturality := fun k k' θ => Pointed.Hom.ext (funext fun q => by
        induction q using Quot.ind with
        | mk p => exact congrArg (Quot.mk _) (NatTrans.naturality_apply (A.map f) θ p)) }
  map_id X := by
    ext k : 1
    exact Pointed.Hom.ext (funext fun q => by
      induction q using Quot.ind with
      | mk p => exact congrArg (Quot.mk _) (by rw [A.map_id]; rfl))
  map_comp f g := by
    ext k : 1
    exact Pointed.Hom.ext (funext fun q => by
      induction q using Quot.ind with
      | mk p => exact congrArg (Quot.mk _) (by rw [A.map_comp]; rfl))

/-- **Strict reducedness**: the normalized value on `𝟎` is the point. -/
theorem normFunctor_reduced : IsReduced (normFunctor A z) := fun k => ⟨fun q q' => by
  induction q using Quot.ind with
  | mk p =>
    induction q' using Quot.ind with
    | mk p' =>
      have hi : ∀ r : (A.obj (FinPt.of 0)).obj k, InIm A (FinPt.of 0) k r := fun r =>
        ⟨r, by
          show (A.map (FinPt.fromZero (FinPt.of 0))).app k r = r
          rw [FinPt.hom_zero_ext (FinPt.fromZero (FinPt.of 0)) (𝟙 _), A.map_id]; rfl⟩
      exact Quot.sound ⟨hi p, hi p'⟩⟩

/-- **The normalized Γ-space** `Ā`. -/
def normGamma : GammaSpace.{v} := ⟨normFunctor A z, normFunctor_reduced A z⟩

/-- **The quotient maps** `A(X) ⟶ Ā(X)`, natural in all pointed maps. -/
def quotNat : A ⟶ normFunctor A z ⋙ PtSSet.toSSet where
  app X :=
    { app := fun k => TypeCat.ofHom (Quot.mk (ZRel A X k))
      naturality := fun _ _ _ => rfl }
  naturality _ _ _ := rfl

lemma quotNat_app (X : FinPt) (k : SimplexCategoryᵒᵖ) (p : (A.obj X).obj k) :
    ((quotNat A z).app X).app k p = Quot.mk _ p := rfl

/-! ### Functoriality in transformations -/

variable {A} {A' A'' : FinPt ⥤ SSet.{v}} (z' : ∀ k, (A'.obj (FinPt.of 0)).obj k)
  (z'' : ∀ k, (A''.obj (FinPt.of 0)).obj k)

lemma inIm_app (φ : A ⟶ A') {X : FinPt} {k : SimplexCategoryᵒᵖ} {p : (A.obj X).obj k}
    (h : InIm A X k p) : InIm A' X k ((φ.app X).app k p) := by
  obtain ⟨y, rfl⟩ := h
  refine ⟨(φ.app _).app k y, ?_⟩
  rw [← NatTrans.comp_app_apply]
  rw [show φ.app (FinPt.of 0) ≫ incZ A' X = incZ A X ≫ φ.app X from (φ.naturality _).symm]
  rfl

/-- The induced map of normalized diagrams. -/
def normMapLevel (φ : A ⟶ A') (X : FinPt) (k : SimplexCategoryᵒᵖ) : NLevel A X k → NLevel A' X k :=
  Quot.lift (fun p => Quot.mk _ ((φ.app X).app k p)) fun _ _ h => Quot.sound ⟨inIm_app φ h.1, inIm_app φ h.2⟩

/-- **Functoriality**: a transformation `A ⟶ A'` induces a map of normalized Γ-spaces. -/
def normMap (φ : A ⟶ A') : normFunctor A z ⟶ normFunctor A' z' where
  app X :=
    { app := fun k => ⟨normMapLevel φ X k, mk_inIm_eq_point A' z' (inIm_app φ (inIm_incZ A X k (z k)))⟩
      naturality := fun k k' θ => Pointed.Hom.ext (funext fun q => by
        induction q using Quot.ind with
        | mk p => exact congrArg (Quot.mk _) (NatTrans.naturality_apply (φ.app X) θ p)) }
  naturality X Y f := by
    ext k : 1
    exact Pointed.Hom.ext (funext fun q => by
      induction q using Quot.ind with
      | mk p => exact congrArg (Quot.mk _) (by
          rw [← NatTrans.comp_app_apply, ← NatTrans.comp_app_apply, φ.naturality]))

lemma normMap_mk (φ : A ⟶ A') (X : FinPt) (k : SimplexCategoryᵒᵖ) (p : (A.obj X).obj k) :
    (((normMap z z' φ).app X).app k).toFun (Quot.mk _ p) = Quot.mk _ ((φ.app X).app k p) := rfl

lemma normMap_id : normMap z z (𝟙 A) = 𝟙 _ :=
  NatTrans.ext (funext fun _ => NatTrans.ext (funext fun _ => Pointed.Hom.ext (funext fun q => by
    induction q using Quot.ind with | mk p => rfl)))

lemma normMap_comp (φ : A ⟶ A') (ψ : A' ⟶ A'') :
    normMap z z'' (φ ≫ ψ) = normMap z z' φ ≫ normMap z' z'' ψ :=
  NatTrans.ext (funext fun _ => NatTrans.ext (funext fun _ => Pointed.Hom.ext (funext fun q => by
    induction q using Quot.ind with | mk p => rfl)))

end EtGamma

end StableAdams.AlgebraicPermutativeCategories
