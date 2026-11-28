module

public import StableAdams.AlgebraicTopology.BarConstruction.OperatorCategory.TerminalContraction
public import StableAdams.AlgebraicTopology.SimplicialObject.Bisimplicial.Diagonal
import Mathlib.Tactic.Lemma
import StableAdams.AlgebraicTopology.SimplicialObject.Bisimplicial.DiagonalHomotopyInvariance
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The representable bar over a base simplex and its terminal comparison on diagonals

The degreewise rows `RObj X τ m` assemble along restriction `resR θ` into the bisimplicial
representable bar `hBar X τ : m ↦ N(RObj X τ m)`; the last-fibre values assemble into `dBar X τ :
m ↦ N(Discrete X(τ r)_m)`, whose diagonal is `X(τ r)` (`toDisc_iso`). The actual augmentation `augR` is natural
(`augBis`), weak in every degree (`augR_weak`), hence weak on diagonals (Gamma
`Diagonal.diag_weakEquivalence_of_levelwise`): `augDiag_weak`. The section by the length-zero identity
`secDiag : X(τ r) → diag H_τ` satisfies `secDiag ≫ augDiag = toDisc` and is therefore weak (`secDiag_weak`).
-/

open CategoryTheory Opposite Simplicial

universe u

namespace StableAdams.SectionedFibrationClassification.OpRec

variable {B : Type u} [Category.{u} B] {D : DegCat B} (X : DMod D) {r : ℕ} (τ : ComposableArrows B r)

/-! ### Restriction of rows -/

variable {X τ}

lemma RObj.ext_same {m : ℕ} {a b : RObj X τ m} (hi : a.i = b.i) (hx : HEq a.x b.x) (hg : HEq a.g b.g) :
    a = b := by
  obtain ⟨i, x, g, _⟩ := a
  obtain ⟨i', x', g', _⟩ := b
  obtain rfl : i = i' := hi
  obtain rfl := eq_of_heq hx
  obtain rfl := eq_of_heq hg
  rfl

lemma RHom.eq_eqToHom {m : ℕ} {a a' b b' : RObj X τ m} (h : a = a') (h' : b = b') (φ : a ⟶ b) (ψ : a' ⟶ b')
    (hf : HEq φ.f ψ.f) : φ = eqToHom h ≫ ψ ≫ eqToHom h'.symm := by
  subst h; subst h'
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
  exact RHom.ext (eq_of_heq hf)

variable (X τ)

/-- Restriction of a row object along `θ : ⦋p⦌ ⟶ ⦋m⦌`. -/
abbrev resRObj {p m : ℕ} (θ : ⦋p⦌ ⟶ ⦋m⦌) (a : RObj X τ m) : RObj X τ p :=
  ⟨a.i, (X.X _).map θ.op a.x, D.res θ a.g, by rw [D.tag_res]; exact a.hg⟩

/-- **Restriction of rows.** -/
def resR {p m : ℕ} (θ : ⦋p⦌ ⟶ ⦋m⦌) : RObj X τ m ⥤ RObj X τ p where
  obj a := resRObj X τ θ a
  map {a b} φ := (⟨RHom.le (a := a) (b := b) φ, D.res θ φ.f, by rw [D.tag_res, φ.hf], by
      change X.act (D.res θ φ.f) ((X.X _).map θ.op a.x) = (X.X _).map θ.op b.x
      rw [X.act_natural, φ.hx], by
      change D.comp (D.res θ φ.f) (D.res θ b.g) = D.res θ a.g
      rw [← D.res_comp_hom, φ.hgf]⟩ : RHom (resRObj X τ θ a) (resRObj X τ θ b))
  map_id a := RHom.ext (D.res_ident θ _)
  map_comp φ ψ := RHom.ext (D.res_comp_hom θ φ.f ψ.f)

lemma resR_id (m : ℕ) : resR X τ (𝟙 ⦋m⦌) = 𝟭 _ := by
  have hobj : ∀ a : RObj X τ m, (resR X τ (𝟙 ⦋m⦌)).obj a = (𝟭 _).obj a := fun a =>
    RObj.ext_same rfl (heq_of_eq (by
        change (X.X _).map (𝟙 ⦋m⦌).op a.x = a.x
        simp only [op_id, CategoryTheory.Functor.map_id]; rfl)) (heq_of_eq (D.res_id a.g))
  exact CategoryTheory.Functor.ext hobj fun a b φ =>
    RHom.eq_eqToHom (hobj a) (hobj b) _ _ (heq_of_eq (D.res_id _))

lemma resR_comp {p q m : ℕ} (θ : ⦋p⦌ ⟶ ⦋q⦌) (θ' : ⦋q⦌ ⟶ ⦋m⦌) :
    resR X τ (θ ≫ θ') = resR X τ θ' ⋙ resR X τ θ := by
  have hobj : ∀ a : RObj X τ m, (resR X τ (θ ≫ θ')).obj a = (resR X τ θ' ⋙ resR X τ θ).obj a := fun a =>
    RObj.ext_same rfl (heq_of_eq (by
        change (X.X _).map (θ ≫ θ').op a.x = (X.X _).map θ.op ((X.X _).map θ'.op a.x)
        simp only [op_comp, CategoryTheory.Functor.map_comp]; rfl)) (heq_of_eq (D.res_comp θ θ' a.g))
  exact CategoryTheory.Functor.ext hobj fun a b φ =>
    RHom.eq_eqToHom (hobj a) (hobj b) _ _ (heq_of_eq (D.res_comp θ θ' _))

/-- **The bisimplicial representable bar** `H_τ : m ↦ N(RObj X τ m)`. -/
def hBar : SimplexCategoryᵒᵖ ⥤ SSet.{u} where
  obj m := nerve (RObj X τ m.unop.len)
  map θ := nerveMap (resR X τ θ.unop)
  map_id m := by
    change nerveMap (resR X τ (𝟙 ⦋m.unop.len⦌)) = _
    rw [resR_id]; rfl
  map_comp θ θ' := by
    change nerveMap (resR X τ (θ'.unop ≫ θ.unop)) = _
    rw [resR_comp]; rfl

/-! ### The last-fibre bisimplicial set -/

/-- Restriction of last-fibre values. -/
def discMap {p m : ℕ} (θ : ⦋p⦌ ⟶ ⦋m⦌) : LastD X τ m ⥤ LastD X τ p :=
  Discrete.functor fun y => ⟨(X.X _).map θ.op y⟩

lemma discMap_id (m : ℕ) : discMap X τ (𝟙 ⦋m⦌) = 𝟭 _ :=
  CategoryTheory.Functor.ext (fun y => Discrete.ext (by
      change (X.X _).map (𝟙 ⦋m⦌).op y.as = y.as
      simp only [op_id, CategoryTheory.Functor.map_id]; rfl)) fun _ _ _ => Subsingleton.elim _ _

lemma discMap_comp {p q m : ℕ} (θ : ⦋p⦌ ⟶ ⦋q⦌) (θ' : ⦋q⦌ ⟶ ⦋m⦌) :
    discMap X τ (θ ≫ θ') = discMap X τ θ' ⋙ discMap X τ θ :=
  CategoryTheory.Functor.ext (fun y => Discrete.ext (by
      change (X.X _).map (θ ≫ θ').op y.as = (X.X _).map θ.op ((X.X _).map θ'.op y.as)
      simp only [op_comp, CategoryTheory.Functor.map_comp]; rfl)) fun _ _ _ => Subsingleton.elim _ _

/-- The bisimplicial set `m ↦ N(Discrete X(τ r)_m)`. -/
def dBar : SimplexCategoryᵒᵖ ⥤ SSet.{u} where
  obj m := nerve (LastD X τ m.unop.len)
  map θ := nerveMap (discMap X τ θ.unop)
  map_id m := by
    change nerveMap (discMap X τ (𝟙 ⦋m.unop.len⦌)) = _
    rw [discMap_id]; rfl
  map_comp θ θ' := by
    change nerveMap (discMap X τ (θ'.unop ≫ θ.unop)) = _
    rw [discMap_comp]; rfl

/-! ### The augmentation, natural in the inner degree -/

lemma augR_natural {p m : ℕ} (θ : ⦋p⦌ ⟶ ⦋m⦌) :
    resR X τ θ ⋙ augR X τ p = augR X τ m ⋙ discMap X τ θ :=
  CategoryTheory.Functor.ext (fun a => Discrete.ext (X.act_natural θ a.g a.x)) fun _ _ _ => Subsingleton.elim _ _

/-- **The augmentation of bisimplicial sets** `H_τ → D_τ`. -/
def augBis : hBar X τ ⟶ dBar X τ where
  app m := nerveMap (augR X τ m.unop.len)
  naturality m m' θ := by
    change nerveMap (resR X τ θ.unop ⋙ augR X τ _) = nerveMap (augR X τ _ ⋙ discMap X τ θ.unop)
    rw [augR_natural]

/-- **The augmentation is weak on diagonals.** -/
theorem augDiag_weak : StableAdams.GammaSpaceHomotopyTheory.SSetW.IsWeakEquivalence (StableAdams.GammaSpaceHomotopyTheory.Bisimplicial.diag.map (augBis X τ)) :=
  StableAdams.GammaSpaceHomotopyTheory.Diagonal.diag_weakEquivalence_of_levelwise _ fun m => (augR_weak X τ m.unop.len).1

/-! ### The diagonal of `D_τ` is `X(τ r)`, and the section -/

/-- `X(τ r) → diag D_τ`, `y ↦` the constant string at `y`. -/
def toDisc : X.X (τ.obj (Fin.last r)) ⟶ StableAdams.GammaSpaceHomotopyTheory.Bisimplicial.diag.obj (dBar X τ) where
  app U := TypeCat.ofHom fun y =>
    ((Functor.const (Fin (U.unop.len + 1))).obj (⟨y⟩ : LastD X τ U.unop.len) :
      (StableAdams.GammaSpaceHomotopyTheory.Bisimplicial.diag.obj (dBar X τ)).obj U)
  naturality U U' θ := by
    ext y
    exact ComposableArrows.ext (fun _ => rfl) fun _ _ => Subsingleton.elim _ _

/-- Every string in a discrete category is constant. -/
lemma disc_string_const {S : Type u} {q : ℕ} (σ : ComposableArrows (Discrete S) q) (i : Fin (q + 1)) :
    σ.obj i = σ.obj 0 :=
  (Discrete.ext (Discrete.eq_of_hom (σ.map (homOfLE (Fin.zero_le i))))).symm

/-- **`toDisc` is an isomorphism**: the diagonal of `D_τ` is `X(τ r)`. -/
instance toDisc_iso : IsIso (toDisc X τ) := by
  refine (NatTrans.isIso_iff_isIso_app _).2 fun U => (isIso_iff_bijective _).2 ⟨fun y y' h => ?_, fun σ => ?_⟩
  · have := congrArg (fun F : ComposableArrows (LastD X τ U.unop.len) U.unop.len => (F.obj 0).as) h
    exact this
  · refine ⟨(σ.obj 0).as, ComposableArrows.ext (fun i => (disc_string_const σ i).symm) fun _ _ =>
      Subsingleton.elim _ _⟩

/-- **The section** `X(τ r) → diag H_τ` by the length-zero identity `y ↦ (r, y, 1)`. -/
def secDiag : X.X (τ.obj (Fin.last r)) ⟶ StableAdams.GammaSpaceHomotopyTheory.Bisimplicial.diag.obj (hBar X τ) where
  app U := TypeCat.ofHom fun y =>
    ((Functor.const (Fin (U.unop.len + 1))).obj (secObj X τ U.unop.len y) :
      (StableAdams.GammaSpaceHomotopyTheory.Bisimplicial.diag.obj (hBar X τ)).obj U)
  naturality U U' θ := by
    ext y
    have hobj : (secObj X τ U'.unop.len ((X.X _).map θ y)) =
        resRObj X τ θ.unop (secObj X τ U.unop.len y) :=
      RObj.ext_same rfl (heq_of_eq rfl) (heq_of_eq (D.res_ident θ.unop _).symm)
    refine ComposableArrows.ext (fun _ => hobj) fun i hi => ?_
    exact RHom.eq_eqToHom hobj hobj _ _ (heq_of_eq (D.res_ident θ.unop _).symm)

lemma secDiag_aug : secDiag X τ ≫ StableAdams.GammaSpaceHomotopyTheory.Bisimplicial.diag.map (augBis X τ) = toDisc X τ := by
  ext U y
  exact ComposableArrows.ext (fun _ => Discrete.ext (X.act_ident (q := U.unop.len) y)) fun _ _ =>
    Subsingleton.elim _ _

/-- **The last-fibre section into the representable bar is weak.** -/
theorem secDiag_weak : StableAdams.GammaSpaceHomotopyTheory.SSetW.IsWeakEquivalence (secDiag X τ) := by
  have h : StableAdams.GammaSpaceHomotopyTheory.SSetW.IsWeakEquivalence (secDiag X τ ≫ StableAdams.GammaSpaceHomotopyTheory.Bisimplicial.diag.map (augBis X τ)) := by
    rw [secDiag_aug]; exact StableAdams.GammaSpaceHomotopyTheory.SSetW.isWeakEquivalence_of_isIso _
  exact StableAdams.GammaSpaceHomotopyTheory.SSetW.IsWeakEquivalence.of_comp_left (augDiag_weak X τ) h

end StableAdams.SectionedFibrationClassification.OpRec
