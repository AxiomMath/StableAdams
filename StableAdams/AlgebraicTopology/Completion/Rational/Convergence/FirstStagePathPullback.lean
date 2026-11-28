module

public import StableAdams.AlgebraicTopology.SimplicialModule.Fibration.PathModule
public import StableAdams.AlgebraicTopology.Completion.Rational.UniqueDivisibility
import Mathlib.Tactic.Lemma
import StableAdams.AlgebraicTopology.ModelCategory.KanQuillen.Coproduct
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# `Tot_1 ⟶ Tot_0` is the pullback of the based path fibration of `N¹`

Let `Z` be a cosimplicial simplicial set with a linear structure `L`, `N = N¹ = ker s⁰ ⊆ M¹` its
normalized piece and `π = normProj L 0 : M¹ ⟶ N` the projection `w ↦ w - d¹ s⁰ w`.

* `mkTot1`: a family on `Δ_{≤ 1}` is determined by its component `ω : Δ[r] ⊗ Δ[1] ⟶ Z¹` when `ω`
  is natural for the endomorphisms of `[1]`;
* `totPhi : Tot_1 Z ⟶ U (P0 N)`, `z ↦ π ∘ z₁` (the path `π ∘ z₁` starts at `π (d¹ z₀) = 0`);
* `totDelta : Tot_0 Z ⟶ U N`, `x ↦ π (d⁰ x)`;
* **`tot_isPullback`**: the square
  ```
  Tot_1 Z ──totPhi──→ U (P0 N)
     │                  │ U (pq N)   (evaluation at the end point)
     ↓                  ↓
  Tot_0 Z ──totDelta──→ U N
  ```
  is a pullback (the inverse sends `(x, λ)` to the family with `z₁ = λ + d¹ x`).
-/

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory Simplicial Opposite
  HomotopicalAlgebra

universe u

noncomputable section

namespace StableAdams.ArithmeticFractureSquare.BKCompleteness.ProConvergence

open SSet StableAdams.ArithmeticFractureSquare.Totalization StableAdams.ArithmeticFractureSquare.SimplicialModel StableAdams.ArithmeticFractureSquare.BKCompleteness.Normalized
  StableAdams.GammaSpaceHomotopyTheory.ReedyFunctorialFactorization StableAdams.GammaSpaceHomotopyTheory.ReedyFunctorialFactorization.SimplexReedy

local notation "UM" => StableAdams.ArithmeticFractureSquare.SimplicialModel.U

/-! ### Families on `Δ_{≤ 1}` from their top component -/

section MkTot1

variable (Z : CosimplicialObject SSet.{u})

/-- The object `[0]` of `Δ_{≤ 1}`. -/
abbrev o0 : (BKCompleteness.degLE 1).FullSubcategory := ⟨⦋0⦌, Nat.zero_le 1⟩

/-- The object `[1]` of `Δ_{≤ 1}`. -/
abbrev o1 : (BKCompleteness.degLE 1).FullSubcategory := ⟨⦋1⦌, le_refl 1⟩

/-- `X ⟶ [1]`, `i ↦ i`, for `X` in `Δ_{≤ 1}`. -/
def toOne (X : (BKCompleteness.degLE 1).FullSubcategory) : X.obj ⟶ ⦋1⦌ :=
  SimplexCategory.Hom.mk ⟨fun i => ⟨i.val, by
      have h : X.obj.len ≤ 1 := X.property
      have := i.isLt
      change i.val < 2
      omega⟩, fun _ _ h => h⟩

/-- `[1] ⟶ X`, `j ↦ min j len`, for `X` in `Δ_{≤ 1}`. -/
def fromOne (X : (BKCompleteness.degLE 1).FullSubcategory) : ⦋1⦌ ⟶ X.obj :=
  SimplexCategory.Hom.mk ⟨fun j => ⟨min j.val X.obj.len, by omega⟩, fun a b h => by
    change min a.val X.obj.len ≤ min b.val X.obj.len
    exact min_le_min_right _ h⟩

lemma toOne_fromOne (X : (BKCompleteness.degLE 1).FullSubcategory) :
    toOne X ≫ fromOne X = 𝟙 _ := by
  apply SimplexCategory.Hom.ext; apply OrderHom.ext; funext i
  apply Fin.ext
  change min i.val X.obj.len = i.val
  have := i.isLt
  omega

lemma toOne_one : toOne (o1) = 𝟙 _ := by
  apply SimplexCategory.Hom.ext; apply OrderHom.ext; funext i; rfl

lemma fromOne_one : fromOne (o1) = 𝟙 _ := by
  apply SimplexCategory.Hom.ext; apply OrderHom.ext; funext i
  apply Fin.ext
  change min i.val 1 = i.val
  have : (i : ℕ) < 2 := i.isLt
  omega

lemma toOne_zero : toOne (o0) = SimplexCategory.δ 1 := by
  apply SimplexCategory.Hom.ext; apply OrderHom.ext; funext i
  fin_cases i; rfl

lemma fromOne_zero : fromOne (o0) = SimplexCategory.σ 0 := by
  apply SimplexCategory.Hom.ext; apply OrderHom.ext; funext i
  apply Fin.ext
  fin_cases i <;> rfl

variable {Z}

/-- **A family on `Δ_{≤ 1}` from its top component.** -/
def mkTot1 {r : SimplexCategory} (ω : SSet.stdSimplex.obj r ⊗ Δ[1] ⟶ Z.obj ⦋1⦌)
    (hω : ∀ g : ⦋1⦌ ⟶ ⦋1⦌, SSet.stdSimplex.obj r ◁ SSet.stdSimplex.map g ≫ ω = ω ≫ Z.map g) :
    (BKCompleteness.degLE 1).ι ⋙ cyl.{u}.obj r ⟶ (BKCompleteness.degLE 1).ι ⋙ Z where
  app X := SSet.stdSimplex.obj r ◁ SSet.stdSimplex.map (toOne X) ≫ ω ≫ Z.map (fromOne X)
  naturality X Y f := by
    change SSet.stdSimplex.obj r ◁ SSet.stdSimplex.map f.hom ≫
        (SSet.stdSimplex.obj r ◁ SSet.stdSimplex.map (toOne Y) ≫ ω ≫ Z.map (fromOne Y)) =
      (SSet.stdSimplex.obj r ◁ SSet.stdSimplex.map (toOne X) ≫ ω ≫ Z.map (fromOne X)) ≫
        Z.map f.hom
    have key : fromOne X ≫ f.hom = (fromOne X ≫ f.hom ≫ toOne Y) ≫ fromOne Y := by
      rw [Category.assoc, Category.assoc, toOne_fromOne, Category.comp_id]
    have hg : toOne X ≫ (fromOne X ≫ f.hom ≫ toOne Y) = f.hom ≫ toOne Y := by
      rw [← Category.assoc, toOne_fromOne, Category.id_comp]
    calc SSet.stdSimplex.obj r ◁ SSet.stdSimplex.map f.hom ≫
          (SSet.stdSimplex.obj r ◁ SSet.stdSimplex.map (toOne Y) ≫ ω ≫ Z.map (fromOne Y))
        = SSet.stdSimplex.obj r ◁ SSet.stdSimplex.map (toOne X ≫ (fromOne X ≫ f.hom ≫ toOne Y)) ≫
            ω ≫ Z.map (fromOne Y) := by
          rw [hg, Functor.map_comp, MonoidalCategory.whiskerLeft_comp, Category.assoc]
      _ = SSet.stdSimplex.obj r ◁ SSet.stdSimplex.map (toOne X) ≫
            (SSet.stdSimplex.obj r ◁ SSet.stdSimplex.map (fromOne X ≫ f.hom ≫ toOne Y) ≫ ω) ≫
              Z.map (fromOne Y) := by
          rw [Functor.map_comp, MonoidalCategory.whiskerLeft_comp]
          simp only [Category.assoc]
      _ = _ := by
          rw [hω]
          simp only [Category.assoc]
          rw [← Z.map_comp (fromOne X), key]
          simp only [Functor.map_comp, Category.assoc]

lemma mkTot1_app_one {r : SimplexCategory} (ω : SSet.stdSimplex.obj r ⊗ Δ[1] ⟶ Z.obj ⦋1⦌) :
    SSet.stdSimplex.obj r ◁ SSet.stdSimplex.map (toOne o1) ≫ ω ≫ Z.map (fromOne o1) = ω := by
  rw [toOne_one, fromOne_one]
  change SSet.stdSimplex.obj r ◁ SSet.stdSimplex.map (𝟙 ⦋1⦌) ≫ ω ≫ Z.map (𝟙 ⦋1⦌) = ω
  rw [CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id,
    MonoidalCategory.whiskerLeft_id, Category.id_comp, Category.comp_id]

lemma mkTot1_app_zero {r : SimplexCategory} (ω : SSet.stdSimplex.obj r ⊗ Δ[1] ⟶ Z.obj ⦋1⦌) :
    SSet.stdSimplex.obj r ◁ SSet.stdSimplex.map (toOne o0) ≫ ω ≫ Z.map (fromOne o0) =
      SSet.stdSimplex.obj r ◁ SSet.stdSimplex.map (SimplexCategory.δ 1) ≫ ω ≫
        Z.map (SimplexCategory.σ 0) := by
  rw [toOne_zero, fromOne_zero]

/-- The endomorphisms of `[1]`. -/
lemma endo_one_cases (g : ⦋1⦌ ⟶ ⦋1⦌) :
    g = 𝟙 _ ∨ g = SimplexCategory.σ 0 ≫ SimplexCategory.δ 1 ∨
      g = SimplexCategory.σ 0 ≫ SimplexCategory.δ 0 := by
  have hm := g.toOrderHom.monotone
  have h01 : g.toOrderHom 0 ≤ g.toOrderHom 1 := hm (Fin.zero_le _)
  have ext' : ∀ h : ⦋1⦌ ⟶ ⦋1⦌, h.toOrderHom 0 = g.toOrderHom 0 →
      h.toOrderHom 1 = g.toOrderHom 1 → g = h := by
    intro h e0 e1
    apply SimplexCategory.Hom.ext; apply OrderHom.ext; funext i
    fin_cases i
    · exact e0.symm
    · exact e1.symm
  have two : ∀ x : Fin 2, x = 0 ∨ x = 1 := by decide
  rcases two (g.toOrderHom 0) with h0 | h0 <;> rcases two (g.toOrderHom 1) with h1 | h1
  · exact Or.inr (Or.inl (ext' _ (by rw [h0]; rfl) (by rw [h1]; rfl)))
  · exact Or.inl (ext' _ (by rw [h0]; rfl) (by rw [h1]; rfl))
  · rw [h0, h1] at h01; exact absurd h01 (by decide)
  · exact Or.inr (Or.inr (ext' _ (by rw [h0]; rfl) (by rw [h1]; rfl)))

/-- **The endomorphism condition from the vertex and codegeneracy conditions.** -/
lemma endo_natural_of {r : SimplexCategory} (ω : SSet.stdSimplex.obj r ⊗ Δ[1] ⟶ Z.obj ⦋1⦌)
    (x₀ : SSet.stdSimplex.obj r ⊗ Δ[0] ⟶ Z.obj ⦋0⦌)
    (hδ : ∀ i : Fin 2, SSet.stdSimplex.obj r ◁ SSet.stdSimplex.map (SimplexCategory.δ i) ≫ ω =
      x₀ ≫ Z.δ i)
    (hσ : ω ≫ Z.σ 0 = SSet.stdSimplex.obj r ◁ SSet.stdSimplex.map (SimplexCategory.σ 0) ≫ x₀)
    (g : ⦋1⦌ ⟶ ⦋1⦌) :
    SSet.stdSimplex.obj r ◁ SSet.stdSimplex.map g ≫ ω = ω ≫ Z.map g := by
  rcases endo_one_cases g with rfl | rfl | rfl
  · rw [CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id,
      MonoidalCategory.whiskerLeft_id, Category.id_comp, Category.comp_id]
  all_goals
    rw [Functor.map_comp, Functor.map_comp, MonoidalCategory.whiskerLeft_comp, Category.assoc, hδ,
      ← Category.assoc, ← Category.assoc, ← hσ]
    rfl

end MkTot1

/-! ### The linear structure -/

section Linear

variable {R : Type u} [Ring R] {Z : CosimplicialObject SSet.{u}} (L : Reedy.LinearStructure R Z)

/-- `N¹ = ker s⁰ ⊆ M¹`. -/
abbrev NN : SimplicialObject (ModuleCat.{u} R) := normS L 0

/-- `π : M¹ ⟶ N¹`, `w ↦ w - d¹ s⁰ w`. -/
abbrev prj : L.M 1 ⟶ NN L := normProj L 0

lemma prj_val (p : SimplexCategoryᵒᵖ) (w : (L.M 1).obj p) :
    (((prj L).app p).hom w).1 = w - L.dL 0 1 (by omega) (by omega) p (L.sL 0 0 (by omega) p w) := by
  change projAux L 0 p (0 + 1) w = _
  rw [projAux_succ L 0 p 0 (by omega)]
  rfl

lemma sL_dL (p : SimplexCategoryᵒᵖ) (y : (L.M 0).obj p) :
    L.sL 0 0 (by omega) p (L.dL 0 1 (by omega) (by omega) p y) = y :=
  L.sL_dL_self 0 0 (by omega) p y

lemma prj_dL (p : SimplexCategoryᵒᵖ) (y : (L.M 0).obj p) :
    ((prj L).app p).hom (L.dL 0 1 (by omega) (by omega) p y) = 0 := by
  apply Subtype.ext
  rw [prj_val, sL_dL, sub_self]
  rfl

lemma sL_N (p : SimplexCategoryᵒᵖ) (n : (NN L).obj p) : L.sL 0 0 (by omega) p n.1 = 0 :=
  ((mem_ker_matchingMapMod_iff L) 0 p n.1).1 n.2 0 (by omega)

lemma prj_N (p : SimplexCategoryᵒᵖ) (n : (NN L).obj p) : ((prj L).app p).hom n.1 = n := by
  apply Subtype.ext
  rw [prj_val, sL_N, map_zero, sub_zero]

lemma E_einv (n : ℕ) (p : SimplexCategoryᵒᵖ) (a : (Z.obj ⦋n⦌).obj p) :
    L.E n p ((L.e n).inv.app p a) = a :=
  congrArg (fun f => f.app p a) (L.e n).inv_hom_id

lemma einv_E (n : ℕ) (p : SimplexCategoryᵒᵖ) (x : (L.M n).obj p) :
    (L.e n).inv.app p (L.E n p x) = x :=
  congrArg (fun f => f.app p x) (L.e n).hom_inv_id

lemma einv_δ1 (p : SimplexCategoryᵒᵖ) (a : (Z.obj ⦋0⦌).obj p) :
    (L.e 1).inv.app p ((Z.δ 1).app p a) =
      L.dL 0 1 (by omega) (by omega) p ((L.e 0).inv.app p a) := by
  apply L.E_injective 1 p
  rw [L.E_dL, E_einv, E_einv]
  rfl

lemma einv_σ0 (p : SimplexCategoryᵒᵖ) (w : (Z.obj ⦋1⦌).obj p) :
    (L.e 0).inv.app p ((Z.σ 0).app p w) = L.sL 0 0 (by omega) p ((L.e 1).inv.app p w) := by
  apply L.E_injective 0 p
  rw [L.E_sL, E_einv, E_einv]
  rfl

/-! #### The components of a family on `Δ_{≤ 1}` -/

/-- The point of `Δ[0]`. -/
abbrev ptS (r : SimplexCategoryᵒᵖ) : (Δ[0] : SSet.{u}).obj r :=
  SSet.stdSimplex.objEquiv.symm (SimplexCategory.const r.unop ⦋0⦌ 0)

variable {L} in
lemma tot1_δ {r : SimplexCategoryᵒᵖ} (z : ((BKCompleteness.TotS 1).obj Z).obj r) (i : Fin 2) :
    SSet.stdSimplex.obj r.unop ◁ SSet.stdSimplex.map (SimplexCategory.δ i) ≫
        (z.app o1 : SSet.stdSimplex.obj r.unop ⊗ Δ[1] ⟶ Z.obj ⦋1⦌) =
      (z.app o0 : SSet.stdSimplex.obj r.unop ⊗ Δ[0] ⟶ Z.obj ⦋0⦌) ≫ Z.δ i :=
  z.naturality (ObjectProperty.homMk (SimplexCategory.δ i) : o0 ⟶ o1)

variable {L} in
lemma tot1_σ {r : SimplexCategoryᵒᵖ} (z : ((BKCompleteness.TotS 1).obj Z).obj r) :
    SSet.stdSimplex.obj r.unop ◁ SSet.stdSimplex.map (SimplexCategory.σ 0) ≫
        (z.app o0 : SSet.stdSimplex.obj r.unop ⊗ Δ[0] ⟶ Z.obj ⦋0⦌) =
      (z.app o1 : SSet.stdSimplex.obj r.unop ⊗ Δ[1] ⟶ Z.obj ⦋1⦌) ≫ Z.σ 0 :=
  z.naturality (ObjectProperty.homMk (SimplexCategory.σ 0) : o1 ⟶ o0)

lemma δ_ptS (r : SimplexCategoryᵒᵖ) (i : Fin 2) :
    (SSet.stdSimplex.map (SimplexCategory.δ i)).app r (ptS r) = cst r (1 - i) := by
  apply SSet.stdSimplex.objEquiv.injective
  apply SimplexCategory.Hom.ext; apply OrderHom.ext; funext k
  fin_cases i <;> rfl

/-- The path family `π ∘ z₁` of a family `z` on `Δ_{≤ 1}`. -/
def totPhiFam {r : SimplexCategoryᵒᵖ} (z : ((BKCompleteness.TotS 1).obj Z).obj r) :
    (PN (NN L)).obj r :=
  homToHomSub ((z.app o1 : SSet.stdSimplex.obj r.unop ⊗ Δ[1] ⟶ Z.obj ⦋1⦌) ≫ (L.e 1).inv ≫
    Umap (prj L))

lemma totPhiFam_apply {r : SimplexCategoryᵒᵖ} (z : ((BKCompleteness.TotS 1).obj Z).obj r)
    {m : SimplexCategoryᵒᵖ} (y : (SSet.stdSimplex.obj r.unop ⊗ Δ[1]).obj m) :
    (totPhiFam L z).1 m y = ((prj L).app m).hom ((L.e 1).inv.app m
      ((z.app o1 : SSet.stdSimplex.obj r.unop ⊗ Δ[1] ⟶ Z.obj ⦋1⦌).app m y)) := rfl

lemma z1_cst {r : SimplexCategoryᵒᵖ} (z : ((BKCompleteness.TotS 1).obj Z).obj r) (i : Fin 2) :
    (z.app o1 : SSet.stdSimplex.obj r.unop ⊗ Δ[1] ⟶ Z.obj ⦋1⦌).app r (idS r, cst r (1 - i)) =
      (Z.δ i).app r ((z.app o0 : SSet.stdSimplex.obj r.unop ⊗ Δ[0] ⟶ Z.obj ⦋0⦌).app r
        (idS r, ptS r)) := by
  have h := congrArg (fun f => f.app r (idS r, ptS r)) (tot1_δ z i)
  rw [← δ_ptS]
  exact h

variable {L} in
lemma z1_v0 {r : SimplexCategoryᵒᵖ} (z : ((BKCompleteness.TotS 1).obj Z).obj r) :
    (z.app o1 : SSet.stdSimplex.obj r.unop ⊗ Δ[1] ⟶ Z.obj ⦋1⦌).app r (idS r, cst r 0) =
      (Z.δ 1).app r ((z.app o0 : SSet.stdSimplex.obj r.unop ⊗ Δ[0] ⟶ Z.obj ⦋0⦌).app r
        (idS r, ptS r)) := z1_cst z 1

variable {L} in
lemma z1_v1 {r : SimplexCategoryᵒᵖ} (z : ((BKCompleteness.TotS 1).obj Z).obj r) :
    (z.app o1 : SSet.stdSimplex.obj r.unop ⊗ Δ[1] ⟶ Z.obj ⦋1⦌).app r (idS r, cst r 1) =
      (Z.δ 0).app r ((z.app o0 : SSet.stdSimplex.obj r.unop ⊗ Δ[0] ⟶ Z.obj ⦋0⦌).app r
        (idS r, ptS r)) := z1_cst z 0

lemma totPhiFam_ev0 {r : SimplexCategoryᵒᵖ} (z : ((BKCompleteness.TotS 1).obj Z).obj r) :
    (totPhiFam L z).1 r (idS r, cst r 0) = 0 := by
  change ((prj L).app r).hom ((L.e 1).inv.app r
    ((z.app o1 : SSet.stdSimplex.obj r.unop ⊗ Δ[1] ⟶ Z.obj ⦋1⦌).app r (idS r, cst r 0))) = 0
  rw [z1_v0, einv_δ1, prj_dL]

/-- **`Tot_1 Z ⟶ U (P0 N¹)`**, `z ↦ π ∘ z₁`. -/
def totPhi : (BKCompleteness.TotS 1).obj Z ⟶ UM (P0 (NN L)) where
  app r := TypeCat.ofHom fun z => ⟨totPhiFam L z, totPhiFam_ev0 L z⟩
  naturality _ _ _ := rfl

/-- `Tot_0 Z ⟶ Z⁰`, evaluation. -/
abbrev ev0T : (BKCompleteness.TotS 0).obj Z ⟶ Z.obj ⦋0⦌ :=
  BKCompleteness.totStageTop Z 0 ≫ BKCompleteness.mapSEval (Z.obj ⦋0⦌)

/-- **`Tot_0 Z ⟶ U N¹`**, `x ↦ π (d⁰ x)`. -/
def totDelta : (BKCompleteness.TotS 0).obj Z ⟶ UM (NN L) :=
  ev0T ≫ Z.δ 0 ≫ (L.e 1).inv ≫ Umap (prj L)

/-- The object `[0]` of `Δ_{≤ 0}`. -/
abbrev o0' : (BKCompleteness.degLE 0).FullSubcategory := ⟨⦋0⦌, le_refl 0⟩

lemma ev0T_app {r : SimplexCategoryᵒᵖ} (x : ((BKCompleteness.TotS 0).obj Z).obj r) :
    (ev0T (Z := Z)).app r x =
      (x.app o0' : SSet.stdSimplex.obj r.unop ⊗ Δ[0] ⟶ Z.obj ⦋0⦌).app r (idS r, ptS r) := by
  change (x.app o0' : SSet.stdSimplex.obj r.unop ⊗ Δ[0] ⟶ Z.obj ⦋0⦌).app r (_, _) = _
  congr 2

lemma totDelta_app {r : SimplexCategoryᵒᵖ} (x : ((BKCompleteness.TotS 0).obj Z).obj r) :
    (totDelta L).app r x = ((prj L).app r).hom ((L.e 1).inv.app r ((Z.δ 0).app r
      ((x.app o0' : SSet.stdSimplex.obj r.unop ⊗ Δ[0] ⟶ Z.obj ⦋0⦌).app r (idS r, ptS r)))) := by
  change ((prj L).app r).hom ((L.e 1).inv.app r ((Z.δ 0).app r ((ev0T (Z := Z)).app r x))) = _
  rw [ev0T_app]

/-- **The square.** -/
lemma tot_w : totPhi L ≫ Umap (pq (NN L)) =
    (BKCompleteness.totSSucc 0).app Z ≫ totDelta L := by
  ext r z
  change ((prj L).app r).hom ((L.e 1).inv.app r
    ((z.app o1 : SSet.stdSimplex.obj r.unop ⊗ Δ[1] ⟶ Z.obj ⦋1⦌).app r (idS r, cst r 1))) =
      (totDelta L).app r (((BKCompleteness.totSSucc 0).app Z).app r z)
  rw [totDelta_app, z1_v1]
  rfl

/-! #### Uniqueness -/

lemma decomp_M1 (p : SimplexCategoryᵒᵖ) (w : (L.M 1).obj p) :
    w = (((prj L).app p).hom w).1 + L.dL 0 1 (by omega) (by omega) p (L.sL 0 0 (by omega) p w) := by
  rw [prj_val, sub_add_cancel]

lemma eq_of_parts {p : SimplexCategoryᵒᵖ} {w w' : (L.M 1).obj p}
    (h₁ : ((prj L).app p).hom w = ((prj L).app p).hom w')
    (h₂ : L.sL 0 0 (by omega) p w = L.sL 0 0 (by omega) p w') : w = w' := by
  rw [decomp_M1 L p w, decomp_M1 L p w', h₁, h₂]

lemma tot_ext {r : SimplexCategoryᵒᵖ} (z z' : ((BKCompleteness.TotS 1).obj Z).obj r)
    (hΦ : (totPhi L).app r z = (totPhi L).app r z')
    (hp : ((BKCompleteness.totSSucc 0).app Z).app r z =
      ((BKCompleteness.totSSucc 0).app Z).app r z') : z = z' := by
  have h0 : (z.app o0 : SSet.stdSimplex.obj r.unop ⊗ Δ[0] ⟶ Z.obj ⦋0⦌) = z'.app o0 :=
    congrArg (fun t : ((BKCompleteness.TotS 0).obj Z).obj r =>
      (t.app o0' : SSet.stdSimplex.obj r.unop ⊗ Δ[0] ⟶ Z.obj ⦋0⦌)) hp
  have hinj : ∀ m, Function.Injective ((L.e 1).inv.app m) := fun m a b h => by
    rw [← E_einv L 1 m a, ← E_einv L 1 m b]
    exact congrArg (L.E 1 m) h
  have hs : ∀ (t : ((BKCompleteness.TotS 1).obj Z).obj r) (m : SimplexCategoryᵒᵖ)
      (y : (SSet.stdSimplex.obj r.unop ⊗ Δ[1]).obj m),
      L.sL 0 0 (by omega) m ((L.e 1).inv.app m
        ((t.app o1 : SSet.stdSimplex.obj r.unop ⊗ Δ[1] ⟶ Z.obj ⦋1⦌).app m y)) =
      (L.e 0).inv.app m ((t.app o0 : SSet.stdSimplex.obj r.unop ⊗ Δ[0] ⟶ Z.obj ⦋0⦌).app m
        ((SSet.stdSimplex.obj r.unop ◁ SSet.stdSimplex.map (SimplexCategory.σ 0)).app m y)) := by
    intro t m y
    rw [← einv_σ0]
    exact congrArg ((L.e 0).inv.app m)
      (congrArg (fun f => f.app m y) (tot1_σ t)).symm
  have h1 : (z.app o1 : SSet.stdSimplex.obj r.unop ⊗ Δ[1] ⟶ Z.obj ⦋1⦌) = z'.app o1 := by
    ext m y
    apply hinj m
    refine eq_of_parts L ?_ ?_
    · exact (Subtype.ext (congrArg (fun t : (UM (P0 (NN L))).obj r =>
        (t.1.1 m y : (NN L).obj m).1) hΦ) :)
    · exact (hs z m y).trans ((congrArg (fun f : SSet.stdSimplex.obj r.unop ⊗ Δ[0] ⟶ Z.obj ⦋0⦌ =>
        (L.e 0).inv.app m (f.app m _)) h0).trans (hs z' m y).symm)
  refine NatTrans.ext (funext fun X => ?_)
  obtain ⟨⟨n⟩, hn⟩ := X
  have hn' : n ≤ 1 := hn
  interval_cases n
  · exact h0
  · exact h1

/-! #### Existence -/

/-- Pointwise sum of two maps into `U M`. -/
def addU {X : SSet.{u}} {M : SimplicialObject (ModuleCat.{u} R)} (f g : X ⟶ UM M) : X ⟶ UM M where
  app r := TypeCat.ofHom fun x => (f.app r x : M.obj r) + g.app r x
  naturality r r' θ := by
    ext x
    change (f.app r' (X.map θ x) : M.obj r') + g.app r' (X.map θ x) =
      (M.map θ).hom ((f.app r x : M.obj r) + g.app r x)
    rw [map_add]
    congr 1
    · exact congrArg (fun ψ => ψ x) (f.naturality θ)
    · exact congrArg (fun ψ => ψ x) (g.naturality θ)

/-- The top component `ω = λ + d¹ x` of the family attached to `(x, λ)`. -/
def omegaOf {r : SimplexCategoryᵒᵖ} (lam : (UM (P0 (NN L))).obj r)
    (x : ((BKCompleteness.TotS 0).obj Z).obj r) :
    SSet.stdSimplex.obj r.unop ⊗ Δ[1] ⟶ Z.obj ⦋1⦌ :=
  addU (homSubToHom lam.1 ≫ Umap (normι L 0))
    (SSet.stdSimplex.obj r.unop ◁ SSet.stdSimplex.map (SimplexCategory.σ 0) ≫
      (x.app o0' : SSet.stdSimplex.obj r.unop ⊗ Δ[0] ⟶ Z.obj ⦋0⦌) ≫ (L.e 0).inv ≫
        Umap (L.d 0 1 (by decide))) ≫ (L.e 1).hom

lemma omegaOf_apply {r : SimplexCategoryᵒᵖ} (lam : (UM (P0 (NN L))).obj r)
    (x : ((BKCompleteness.TotS 0).obj Z).obj r) {m : SimplexCategoryᵒᵖ}
    (y : (SSet.stdSimplex.obj r.unop ⊗ Δ[1]).obj m) :
    (omegaOf L lam x).app m y = L.E 1 m ((lam.1.1 m y).1 + L.dL 0 1 (by omega) (by omega) m
      ((L.e 0).inv.app m ((x.app o0' : SSet.stdSimplex.obj r.unop ⊗ Δ[0] ⟶ Z.obj ⦋0⦌).app m
        (y.1, (SSet.stdSimplex.map (SimplexCategory.σ 0)).app m y.2)))) := rfl

lemma ptS_eq {m : SimplexCategoryᵒᵖ} (t : (Δ[0] : SSet.{u}).obj m) : t = ptS m :=
  Subsingleton.elim _ _

lemma omega_σ {r : SimplexCategoryᵒᵖ} (lam : (UM (P0 (NN L))).obj r)
    (x : ((BKCompleteness.TotS 0).obj Z).obj r) :
    omegaOf L lam x ≫ Z.σ 0 = SSet.stdSimplex.obj r.unop ◁ SSet.stdSimplex.map
      (SimplexCategory.σ 0) ≫ (x.app o0' : SSet.stdSimplex.obj r.unop ⊗ Δ[0] ⟶ Z.obj ⦋0⦌) := by
  ext m y
  change (Z.σ 0).app m ((omegaOf L lam x).app m y) =
    (x.app o0' : SSet.stdSimplex.obj r.unop ⊗ Δ[0] ⟶ Z.obj ⦋0⦌).app m
      (y.1, (SSet.stdSimplex.map (SimplexCategory.σ 0)).app m y.2)
  rw [omegaOf_apply]
  have h := L.E_sL 0 0 (by omega) m ((lam.1.1 m y).1 + L.dL 0 1 (by omega) (by omega) m
      ((L.e 0).inv.app m ((x.app o0' : SSet.stdSimplex.obj r.unop ⊗ Δ[0] ⟶ Z.obj ⦋0⦌).app m
        (y.1, (SSet.stdSimplex.map (SimplexCategory.σ 0)).app m y.2))))
  refine h.symm.trans ?_
  rw [map_add, sL_N, zero_add, sL_dL, E_einv]

lemma omega_δ1 {r : SimplexCategoryᵒᵖ} (lam : (UM (P0 (NN L))).obj r)
    (x : ((BKCompleteness.TotS 0).obj Z).obj r) :
    SSet.stdSimplex.obj r.unop ◁ SSet.stdSimplex.map (SimplexCategory.δ 1) ≫ omegaOf L lam x =
      (x.app o0' : SSet.stdSimplex.obj r.unop ⊗ Δ[0] ⟶ Z.obj ⦋0⦌) ≫ Z.δ 1 := by
  ext m y
  obtain ⟨α, t⟩ := y
  obtain rfl := ptS_eq t
  change (omegaOf L lam x).app m (α, (SSet.stdSimplex.map (SimplexCategory.δ 1)).app m (ptS m)) =
    (Z.δ 1).app m ((x.app o0' : SSet.stdSimplex.obj r.unop ⊗ Δ[0] ⟶ Z.obj ⦋0⦌).app m (α, ptS m))
  rw [δ_ptS]
  erw [omegaOf_apply]
  have hv : (lam.1.1 m (α, cst m (1 - 1))).1 = 0 := by
    have := family_at_cst (NN L) r lam.1 α 0
    change lam.1.1 m (α, cst m 0) = _ at this
    change (lam.1.1 m (α, cst m 0)).1 = 0
    rw [this, show lam.1.1 r (idS r, cst r 0) = 0 from lam.2, map_zero]
    rfl
  rw [hv, zero_add, L.E_dL]
  rw [ptS_eq ((SSet.stdSimplex.map (SimplexCategory.σ 0)).app m (cst m (1 - 1))), E_einv]
  rfl

lemma omega_δ0 {r : SimplexCategoryᵒᵖ} (lam : (UM (P0 (NN L))).obj r)
    (x : ((BKCompleteness.TotS 0).obj Z).obj r)
    (h : (Umap (pq (NN L))).app r lam = (totDelta L).app r x) :
    SSet.stdSimplex.obj r.unop ◁ SSet.stdSimplex.map (SimplexCategory.δ 0) ≫ omegaOf L lam x =
      (x.app o0' : SSet.stdSimplex.obj r.unop ⊗ Δ[0] ⟶ Z.obj ⦋0⦌) ≫ Z.δ 0 := by
  ext m y
  obtain ⟨α, t⟩ := y
  obtain rfl := ptS_eq t
  change (omegaOf L lam x).app m (α, (SSet.stdSimplex.map (SimplexCategory.δ 0)).app m (ptS m)) =
    (Z.δ 0).app m ((x.app o0' : SSet.stdSimplex.obj r.unop ⊗ Δ[0] ⟶ Z.obj ⦋0⦌).app m (α, ptS m))
  rw [δ_ptS]
  erw [omegaOf_apply]
  set a := (x.app o0' : SSet.stdSimplex.obj r.unop ⊗ Δ[0] ⟶ Z.obj ⦋0⦌).app m (α, ptS m) with ha
  have hv : (lam.1.1 m (α, cst m (1 - 0))).1 =
      ((L.e 1).inv.app m ((Z.δ 0).app m a)) -
        L.dL 0 1 (by omega) (by omega) m ((L.e 0).inv.app m a) := by
    have h1 := family_at_cst (NN L) r lam.1 α 1
    change lam.1.1 m (α, cst m 1) = _ at h1
    change (lam.1.1 m (α, cst m 1)).1 = _
    have h2 : lam.1.1 r (idS r, cst r 1) = (totDelta L).app r x := h
    rw [h1, h2]
    have h6 := sset_naturality_apply (totDelta L) (SSet.stdSimplex.objEquiv α).op x
    erw [← h6, totDelta_app, prj_val, ← einv_σ0]
    have h3 : ∀ b : (Z.obj ⦋0⦌).obj m, (Z.σ 0).app m ((Z.δ 0).app m b) = b := fun b =>
      congrArg (fun f => f.app m b) (CosimplicialObject.δ_comp_σ_self (X := Z) (i := 0))
    rw [h3]
    have h4 : (((BKCompleteness.TotS 0).obj Z).map (SSet.stdSimplex.objEquiv α).op x).app o0' =
        SSet.stdSimplex.map (SSet.stdSimplex.objEquiv α) ▷ Δ[0] ≫
          (x.app o0' : SSet.stdSimplex.obj r.unop ⊗ Δ[0] ⟶ Z.obj ⦋0⦌) := rfl
    have h5 : ((((BKCompleteness.TotS 0).obj Z).map (SSet.stdSimplex.objEquiv α).op x).app o0' :
        SSet.stdSimplex.obj m.unop ⊗ Δ[0] ⟶ Z.obj ⦋0⦌).app m (idS m, ptS m) = a := by
      rw [h4, ha]
      change (x.app o0' : SSet.stdSimplex.obj r.unop ⊗ Δ[0] ⟶ Z.obj ⦋0⦌).app m
        ((SSet.stdSimplex.map (SSet.stdSimplex.objEquiv α)).app m (idS m), ptS m) = _
      congr 2
      exact (map_idS' (SSet.stdSimplex.objEquiv α).op).trans
        (SSet.stdSimplex.objEquiv.symm_apply_apply α)
    rw [h5]
  rw [hv, ptS_eq ((SSet.stdSimplex.map (SimplexCategory.σ 0)).app m (cst m (1 - 0))), ← ha,
    sub_add_cancel, E_einv]

/-- The family on `Δ_{≤ 1}` attached to `(x, λ)` over the same point of `U N¹`. -/
def totOf {r : SimplexCategoryᵒᵖ} (lam : (UM (P0 (NN L))).obj r)
    (x : ((BKCompleteness.TotS 0).obj Z).obj r)
    (h : (Umap (pq (NN L))).app r lam = (totDelta L).app r x) :
    ((BKCompleteness.TotS 1).obj Z).obj r :=
  mkTot1 (omegaOf L lam x) (endo_natural_of (omegaOf L lam x)
    (x.app o0' : SSet.stdSimplex.obj r.unop ⊗ Δ[0] ⟶ Z.obj ⦋0⦌)
    (fun i => by
      fin_cases i
      · exact omega_δ0 L lam x h
      · exact omega_δ1 L lam x)
    (omega_σ L lam x))

lemma totOf_one {r : SimplexCategoryᵒᵖ} (lam : (UM (P0 (NN L))).obj r)
    (x : ((BKCompleteness.TotS 0).obj Z).obj r)
    (h : (Umap (pq (NN L))).app r lam = (totDelta L).app r x) :
    ((totOf L lam x h).app o1 : SSet.stdSimplex.obj r.unop ⊗ Δ[1] ⟶ Z.obj ⦋1⦌) =
      omegaOf L lam x :=
  mkTot1_app_one _

lemma totPhi_totOf {r : SimplexCategoryᵒᵖ} (lam : (UM (P0 (NN L))).obj r)
    (x : ((BKCompleteness.TotS 0).obj Z).obj r)
    (h : (Umap (pq (NN L))).app r lam = (totDelta L).app r x) :
    (totPhi L).app r (totOf L lam x h) = lam := by
  apply Subtype.ext
  apply Subtype.ext
  funext m y
  change ((prj L).app m).hom ((L.e 1).inv.app m
    (((totOf L lam x h).app o1 : SSet.stdSimplex.obj r.unop ⊗ Δ[1] ⟶ Z.obj ⦋1⦌).app m y)) =
      lam.1.1 m y
  rw [totOf_one]
  erw [omegaOf_apply]
  rw [einv_E, map_add, prj_N, prj_dL, add_zero]

lemma totSSucc_totOf {r : SimplexCategoryᵒᵖ} (lam : (UM (P0 (NN L))).obj r)
    (x : ((BKCompleteness.TotS 0).obj Z).obj r)
    (h : (Umap (pq (NN L))).app r lam = (totDelta L).app r x) :
    ((BKCompleteness.totSSucc 0).app Z).app r (totOf L lam x h) = x := by
  refine NatTrans.ext (funext fun X => ?_)
  obtain ⟨⟨n⟩, hn⟩ := X
  have hn' : n ≤ 0 := hn
  obtain rfl : n = 0 := by omega
  change SSet.stdSimplex.obj r.unop ◁ SSet.stdSimplex.map (toOne o0) ≫ omegaOf L lam x ≫
    Z.map (fromOne o0) = (x.app o0' : SSet.stdSimplex.obj r.unop ⊗ Δ[0] ⟶ Z.obj ⦋0⦌)
  rw [mkTot1_app_zero, ← Category.assoc, omega_δ1]
  have e : Z.δ (1 : Fin 2) ≫ Z.map (SimplexCategory.σ (0 : Fin 1)) = 𝟙 (Z.obj ⦋0⦌) :=
    CosimplicialObject.δ_comp_σ_succ (X := Z) (n := 0) (i := 0)
  exact (Category.assoc _ _ _).trans ((congrArg _ e).trans (Category.comp_id _))

/-- **`Tot_1 Z` is the pullback of the based path fibration of `N¹` along `x ↦ π (d⁰ x)`.** -/
theorem tot_isPullback : IsPullback (totPhi L) ((BKCompleteness.totSSucc 0).app Z)
    (Umap (pq (NN L))) (totDelta L) := by
  refine IsPullback.of_forall_isPullback_app fun r => ?_
  rw [Types.isPullback_iff]
  refine ⟨congrArg (fun f => f.app r) (tot_w L), ?_, ?_⟩
  · rintro z z' ⟨hΦ, hp⟩
    exact tot_ext L z z' hΦ hp
  · intro lam x h
    exact ⟨totOf L lam x h, totPhi_totOf L lam x h, totSSucc_totOf L lam x h⟩

end Linear

end StableAdams.ArithmeticFractureSquare.BKCompleteness.ProConvergence
