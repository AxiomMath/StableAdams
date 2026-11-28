module

public import StableAdams.AlgebraicTopology.BarConstruction.OperatorCategory.RepresentableBar
public import Mathlib.AlgebraicTopology.SimplicialSet.Monoidal
import Mathlib.Tactic.Lemma
import StableAdams.AlgebraicTopology.SimplicialObject.Bisimplicial.DiagonalHomotopyInvariance
import StableAdams.AlgebraicTopology.SimplicialSet.Nerve.Contraction
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The pulled-back bar over a base simplex, and the forgetful map from the representable bar

* `PObj X τ m`: the degree-`m` row of the bar of `X` restricted to the base simplex `τ`: objects `(i, x)` with
  `x ∈ X(τ i)_m`, arrows `i ≤ j` with an operator tagged `τ(i → j)` carrying `x` to `y`. Rows assemble along
  restriction into the bisimplicial set `pBar X τ`.
* `forgetF : RObj X τ m ⥤ PObj X τ m` forgets the operator to the last vertex; `forgetBis : hBar X τ ⟶ pBar X τ`.
* `TagContraction D`: a simplicial contraction of every tag fibre `{g ∈ D(a, b) | tag g = t}` onto a chosen
  degenerate point `c t`, compatible with restriction and tags. It is supplied for discrete
  operator categories by `discTagContraction`.
* `liftStr`: the unique lift of a `P`-string to an `R`-string with a prescribed last operator.
* `forgetCol_weak`: given a tag contraction, the forgetful map is weak in every inner (operator-string) degree,
  by an explicit deformation (`colHomotopy`); hence `forgetDiag_weak` on diagonals (Gamma
  `diag_weakEquivalence_of_levelwise_inner`), and the last-fibre inclusion
  `secDiag ≫ diag(forget) : X(τ r) → diag P_τ` is weak (`lastIncl_weak`).
-/

open CategoryTheory Opposite Simplicial MonoidalCategory

universe u

namespace StableAdams.SectionedFibrationClassification.OpRec

variable {B : Type u} [Category.{u} B] {D : DegCat B} (X : DMod D) {r : ℕ} (τ : ComposableArrows B r) (m : ℕ)

/-- An object of the degree-`m` row of the bar of `X` over `τ`. -/
structure PObj where
  /-- the base vertex -/
  i : Fin (r + 1)
  /-- the value -/
  x : (X.X (τ.obj i)).obj (op ⦋m⦌)

variable {X τ m}

/-- An arrow of the degree-`m` row of the bar of `X` over `τ`. -/
@[ext]
structure PHom (a b : PObj X τ m) where
  le : a.i ≤ b.i
  /-- the operator -/
  f : D.H m (τ.obj a.i) (τ.obj b.i)
  hf : D.tag f = τ.map (homOfLE le)
  hx : X.act f a.x = b.x

instance : Category.{u} (PObj X τ m) where
  Hom a b := PHom a b
  id a := ⟨le_refl _, D.ident m _, by rw [D.tag_ident, ← τ.map_id]; rfl, X.act_ident _⟩
  comp {a b c} φ ψ := ⟨φ.le.trans ψ.le, D.comp φ.f ψ.f, by rw [D.tag_comp, φ.hf, ψ.hf, τ_map_le_comp],
    by rw [X.act_comp, φ.hx, ψ.hx]⟩
  id_comp φ := PHom.ext (D.id_comp _)
  comp_id φ := PHom.ext (D.comp_id _)
  assoc φ ψ χ := PHom.ext (D.assoc _ _ _)

lemma PObj.ext_same {a b : PObj X τ m} (hi : a.i = b.i) (hx : HEq a.x b.x) : a = b := by
  obtain ⟨i, x⟩ := a
  obtain ⟨i', x'⟩ := b
  obtain rfl : i = i' := hi
  obtain rfl := eq_of_heq hx
  rfl

lemma PHom.eq_eqToHom {a a' b b' : PObj X τ m} (h : a = a') (h' : b = b') (φ : a ⟶ b) (ψ : a' ⟶ b')
    (hf : HEq φ.f ψ.f) : φ = eqToHom h ≫ ψ ≫ eqToHom h'.symm := by
  subst h; subst h'
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
  exact PHom.ext (eq_of_heq hf)

variable (X τ)

/-- Restriction of a `P`-row object along `θ : ⦋p⦌ ⟶ ⦋m⦌`. -/
abbrev resPObj {p m : ℕ} (θ : ⦋p⦌ ⟶ ⦋m⦌) (a : PObj X τ m) : PObj X τ p := ⟨a.i, (X.X _).map θ.op a.x⟩

/-- **Restriction of `P`-rows.** -/
def resP {p m : ℕ} (θ : ⦋p⦌ ⟶ ⦋m⦌) : PObj X τ m ⥤ PObj X τ p where
  obj a := resPObj X τ θ a
  map {a b} φ := (⟨PHom.le (a := a) (b := b) φ, D.res θ φ.f, by rw [D.tag_res, φ.hf], by
      change X.act (D.res θ φ.f) ((X.X _).map θ.op a.x) = (X.X _).map θ.op b.x
      rw [X.act_natural, φ.hx]⟩ : PHom (resPObj X τ θ a) (resPObj X τ θ b))
  map_id a := PHom.ext (D.res_ident θ _)
  map_comp φ ψ := PHom.ext (D.res_comp_hom θ φ.f ψ.f)

lemma resP_id (m : ℕ) : resP X τ (𝟙 ⦋m⦌) = 𝟭 _ := by
  have hobj : ∀ a : PObj X τ m, (resP X τ (𝟙 ⦋m⦌)).obj a = (𝟭 _).obj a := fun a =>
    PObj.ext_same rfl (heq_of_eq (by
        change (X.X _).map (𝟙 ⦋m⦌).op a.x = a.x
        simp only [op_id, CategoryTheory.Functor.map_id]; rfl))
  exact CategoryTheory.Functor.ext hobj fun a b φ =>
    PHom.eq_eqToHom (hobj a) (hobj b) _ _ (heq_of_eq (D.res_id _))

lemma resP_comp {p q m : ℕ} (θ : ⦋p⦌ ⟶ ⦋q⦌) (θ' : ⦋q⦌ ⟶ ⦋m⦌) :
    resP X τ (θ ≫ θ') = resP X τ θ' ⋙ resP X τ θ := by
  have hobj : ∀ a : PObj X τ m, (resP X τ (θ ≫ θ')).obj a = (resP X τ θ' ⋙ resP X τ θ).obj a := fun a =>
    PObj.ext_same rfl (heq_of_eq (by
        change (X.X _).map (θ ≫ θ').op a.x = (X.X _).map θ.op ((X.X _).map θ'.op a.x)
        simp only [op_comp, CategoryTheory.Functor.map_comp]; rfl))
  exact CategoryTheory.Functor.ext hobj fun a b φ =>
    PHom.eq_eqToHom (hobj a) (hobj b) _ _ (heq_of_eq (D.res_comp θ θ' _))

/-- **The bisimplicial bar over `τ`**, `P_τ : m ↦ N(PObj X τ m)`. -/
def pBar : SimplexCategoryᵒᵖ ⥤ SSet.{u} where
  obj m := nerve (PObj X τ m.unop.len)
  map θ := nerveMap (resP X τ θ.unop)
  map_id m := by
    change nerveMap (resP X τ (𝟙 ⦋m.unop.len⦌)) = _
    rw [resP_id]; rfl
  map_comp θ θ' := by
    change nerveMap (resP X τ (θ'.unop ≫ θ.unop)) = _
    rw [resP_comp]; rfl

variable (m) in
/-- **Forgetting the operator to the last vertex.** -/
def forgetF : RObj X τ m ⥤ PObj X τ m where
  obj a := ⟨a.i, a.x⟩
  map {a b} φ := ⟨RHom.le (a := a) (b := b) φ, φ.f, φ.hf, φ.hx⟩
  map_id _ := rfl
  map_comp _ _ := rfl

lemma forgetF_natural {p m : ℕ} (θ : ⦋p⦌ ⟶ ⦋m⦌) : resR X τ θ ⋙ forgetF X τ p = forgetF X τ m ⋙ resP X τ θ :=
  rfl

/-- **The forgetful map of bisimplicial sets** `H_τ → P_τ`. -/
def forgetBis : hBar X τ ⟶ pBar X τ where
  app m := nerveMap (forgetF X τ m.unop.len)
  naturality _ _ θ := by
    change nerveMap (resR X τ θ.unop ⋙ forgetF X τ _) = nerveMap (forgetF X τ _ ⋙ resP X τ θ.unop)
    rw [forgetF_natural]

/-! ### Lifting strings with a prescribed last operator -/

variable {X τ}

/-- The `R`-string over a `P`-string with prescribed operator `g` at the last object. -/
def liftStr {q : ℕ} (σ : ComposableArrows (PObj X τ m) q)
    (g : D.H m (τ.obj (σ.obj (Fin.last q)).i) (τ.obj (Fin.last r)))
    (hg : D.tag g = τ.map (homOfLE (Fin.le_last _))) : ComposableArrows (RObj X τ m) q where
  obj k := ⟨(σ.obj k).i, (σ.obj k).x, D.comp (σ.map (homOfLE (Fin.le_last k))).f g, by
    rw [D.tag_comp, (σ.map _).hf, hg, τ_map_le_comp]⟩
  map {k l} φ := ⟨PHom.le (a := σ.obj k) (b := σ.obj l) (σ.map φ), (σ.map φ).f, (σ.map φ).hf, (σ.map φ).hx, by
    have e : (σ.map (homOfLE (Fin.le_last k))).f =
        D.comp (σ.map φ).f (σ.map (homOfLE (Fin.le_last l))).f := by
      rw [show homOfLE (Fin.le_last k) = φ ≫ homOfLE (Fin.le_last l) from Subsingleton.elim _ _,
        σ.map_comp]
      rfl
    change D.comp (σ.map φ).f (D.comp _ g) = D.comp _ g
    rw [e, D.assoc]⟩
  map_id k := RHom.ext (congrArg PHom.f (σ.map_id k))
  map_comp φ ψ := RHom.ext (congrArg PHom.f (σ.map_comp φ ψ))

lemma liftStr_forget {q : ℕ} (σ : ComposableArrows (PObj X τ m) q)
    (g : D.H m (τ.obj (σ.obj (Fin.last q)).i) (τ.obj (Fin.last r)))
    (hg : D.tag g = τ.map (homOfLE (Fin.le_last _))) : liftStr σ g hg ⋙ forgetF X τ m = σ :=
  rfl

lemma liftStr_congr {q : ℕ} {σ σ' : ComposableArrows (PObj X τ m) q} (hσ : σ = σ')
    {g : D.H m (τ.obj (σ.obj (Fin.last q)).i) (τ.obj (Fin.last r))}
    {g' : D.H m (τ.obj (σ'.obj (Fin.last q)).i) (τ.obj (Fin.last r))} (hgg : HEq g g')
    (hg : D.tag g = τ.map (homOfLE (Fin.le_last _))) (hg' : D.tag g' = τ.map (homOfLE (Fin.le_last _))) :
    liftStr σ g hg = liftStr σ' g' hg' := by
  subst hσ
  obtain rfl := eq_of_heq hgg
  rfl

/-- Lifting the forgetful image of an `R`-string with its own last operator gives it back. -/
lemma liftStr_self {q : ℕ} (σ : ComposableArrows (RObj X τ m) q) :
    liftStr (σ ⋙ forgetF X τ m) (σ.obj (Fin.last q)).g (σ.obj (Fin.last q)).hg = σ := by
  have hobj : ∀ k, (liftStr (σ ⋙ forgetF X τ m) (σ.obj (Fin.last q)).g (σ.obj (Fin.last q)).hg).obj k =
      σ.obj k := fun k =>
    RObj.ext_same rfl HEq.rfl (heq_of_eq (σ.map (homOfLE (Fin.le_last k))).hgf)
  exact CategoryTheory.Functor.ext hobj fun k l φ => RHom.eq_eqToHom (hobj k) (hobj l) _ _ HEq.rfl

/-- Lifting commutes with restriction. -/
lemma liftStr_res {p q : ℕ} (θ : ⦋p⦌ ⟶ ⦋m⦌) (σ : ComposableArrows (PObj X τ m) q)
    (g : D.H m (τ.obj (σ.obj (Fin.last q)).i) (τ.obj (Fin.last r)))
    (hg : D.tag g = τ.map (homOfLE (Fin.le_last _))) :
    liftStr σ g hg ⋙ resR X τ θ = liftStr (σ ⋙ resP X τ θ) (D.res θ g) ((D.tag_res θ g).trans hg) := by
  have hobj : ∀ k, (liftStr σ g hg ⋙ resR X τ θ).obj k =
      (liftStr (σ ⋙ resP X τ θ) (D.res θ g) ((D.tag_res θ g).trans hg)).obj k := fun k =>
    RObj.ext_same rfl HEq.rfl (heq_of_eq (D.res_comp_hom θ _ g))
  exact CategoryTheory.Functor.ext hobj fun k l φ => RHom.eq_eqToHom (hobj k) (hobj l) _ _ HEq.rfl

/-! ### Contractions of tag fibres -/

/-- **A simplicial contraction of the tag fibres** of `D` onto chosen degenerate points. -/
structure TagContraction (D : DegCat B) where
  /-- the chosen point over a tag -/
  c : ∀ (m : ℕ) {a b : B}, (a ⟶ b) → D.H m a b
  tag_c : ∀ (m : ℕ) {a b : B} (t : a ⟶ b), D.tag (c m t) = t
  res_c : ∀ {p m : ℕ} (θ : ⦋p⦌ ⟶ ⦋m⦌) {a b : B} (t : a ⟶ b), D.res θ (c m t) = c p t
  /-- the contracting homotopy, parametrized by `Δ[1]_m` -/
  h : ∀ {m : ℕ} {a b : B}, D.H m a b → (⦋m⦌ ⟶ ⦋1⦌) → D.H m a b
  tag_h : ∀ {m : ℕ} {a b : B} (g : D.H m a b) (θ : ⦋m⦌ ⟶ ⦋1⦌), D.tag (h g θ) = D.tag g
  res_h : ∀ {p m : ℕ} (φ : ⦋p⦌ ⟶ ⦋m⦌) {a b : B} (g : D.H m a b) (θ : ⦋m⦌ ⟶ ⦋1⦌),
    D.res φ (h g θ) = h (D.res φ g) (φ ≫ θ)
  h_zero : ∀ {m : ℕ} {a b : B} (g : D.H m a b) (θ : ⦋m⦌ ⟶ ⦋1⦌), (∀ k, θ.toOrderHom k = 0) → h g θ = g
  h_one : ∀ {m : ℕ} {a b : B} (g : D.H m a b) (θ : ⦋m⦌ ⟶ ⦋1⦌), (∀ k, θ.toOrderHom k = 1) →
    h g θ = c m (D.tag g)

variable (T : TagContraction D) (X τ)

/-- The inner column of `H_τ` at operator-string degree `n`. -/
abbrev colR (n : SimplexCategoryᵒᵖ) : SSet.{u} := ((flipFunctor _ _ _).obj (hBar X τ)).obj n

/-- The inner column of `P_τ` at operator-string degree `n`. -/
abbrev colP (n : SimplexCategoryᵒᵖ) : SSet.{u} := ((flipFunctor _ _ _).obj (pBar X τ)).obj n

/-- The forgetful map on inner columns. -/
abbrev forgetCol (n : SimplexCategoryᵒᵖ) : colR X τ n ⟶ colP X τ n := ((flipFunctor _ _ _).map (forgetBis X τ)).app n

/-- The section of the column forgetful map by the chosen points. -/
def secCol (n : SimplexCategoryᵒᵖ) : colP X τ n ⟶ colR X τ n where
  app U := TypeCat.ofHom fun σ =>
    (liftStr (m := U.unop.len) (σ : ComposableArrows (PObj X τ U.unop.len) n.unop.len)
      (T.c U.unop.len (τ.map (homOfLE (Fin.le_last _)))) (T.tag_c _ _) : (colR X τ n).obj U)
  naturality U U' θ := by
    ext σ
    exact (liftStr_congr (σ := (σ : ComposableArrows (PObj X τ U.unop.len) n.unop.len) ⋙ resP X τ θ.unop) rfl
      (heq_of_eq (T.res_c θ.unop _).symm) (T.tag_c _ _) _).trans (liftStr_res θ.unop _ _ (T.tag_c _ _)).symm

/-- **The column deformation**: `(σ, θ) ↦` the lift of `forget σ` with last operator `h(g_last, θ)`. -/
def colHomotopy (n : SimplexCategoryᵒᵖ) : colR X τ n ⊗ Δ[1] ⟶ colR X τ n where
  app U := TypeCat.ofHom fun z =>
    (liftStr (m := U.unop.len) ((z.1 : ComposableArrows (RObj X τ U.unop.len) n.unop.len) ⋙ forgetF X τ _)
      (T.h (z.1.obj (Fin.last _)).g (SSet.stdSimplex.objEquiv z.2))
      ((T.tag_h _ _).trans (z.1.obj (Fin.last _)).hg) : (colR X τ n).obj U)
  naturality U U' θ := by
    ext z
    exact (liftStr_congr
      (σ := ((z.1 : ComposableArrows (RObj X τ U.unop.len) n.unop.len) ⋙ forgetF X τ _) ⋙ resP X τ θ.unop) rfl
      (heq_of_eq (T.res_h θ.unop _ _).symm)
      ((T.tag_h _ _).trans ((D.tag_res _ _).trans (z.1.obj (Fin.last _)).hg)) _).trans
      (liftStr_res θ.unop _ _ ((T.tag_h _ _).trans (z.1.obj (Fin.last _)).hg)).symm

theorem colHomotopy_zero (n : SimplexCategoryᵒᵖ) : SSet.ι₀ ≫ colHomotopy X τ T n = 𝟙 _ := by
  ext U σ
  exact (liftStr_congr rfl (heq_of_eq (T.h_zero _ _ fun _ => rfl))
    ((T.tag_h _ _).trans (σ.obj (Fin.last _)).hg) (σ.obj (Fin.last _)).hg).trans (liftStr_self _)

theorem colHomotopy_one (n : SimplexCategoryᵒᵖ) :
    SSet.ι₁ ≫ colHomotopy X τ T n = forgetCol X τ n ≫ secCol X τ T n := by
  ext U σ
  exact liftStr_congr rfl (heq_of_eq ((T.h_one _ _ fun _ => rfl).trans (congrArg (T.c _) (σ.obj (Fin.last _)).hg)))
    ((T.tag_h _ _).trans (σ.obj (Fin.last _)).hg) (T.tag_c _ _)

theorem secCol_forget (n : SimplexCategoryᵒᵖ) : secCol X τ T n ≫ forgetCol X τ n = 𝟙 _ := by
  ext U σ
  rfl

include T in
/-- **The forgetful map is weak in every inner column.** -/
theorem forgetCol_weak (n : SimplexCategoryᵒᵖ) : StableAdams.GammaSpaceHomotopyTheory.SSetW.IsWeakEquivalence (forgetCol X τ n) :=
  StableAdams.GammaSpaceHomotopyTheory.RelativeCategoryHammocks.DeltaComma.isWeakEquivalence_of_deformation (forgetCol X τ n) (secCol X τ T n)
    (secCol_forget X τ T n) (colHomotopy X τ T n) (colHomotopy_zero X τ T n) (colHomotopy_one X τ T n)

include T in
/-- **The forgetful map `diag H_τ → diag P_τ` is weak.** -/
theorem forgetDiag_weak : StableAdams.GammaSpaceHomotopyTheory.SSetW.IsWeakEquivalence (StableAdams.GammaSpaceHomotopyTheory.Bisimplicial.diag.map (forgetBis X τ)) :=
  StableAdams.GammaSpaceHomotopyTheory.Diagonal.diag_weakEquivalence_of_levelwise_inner _ (forgetCol_weak X τ T)

/-- The last-fibre inclusion `X(τ r) → diag P_τ`: the constant string at the length-zero identity, forgotten. -/
def lastIncl : X.X (τ.obj (Fin.last r)) ⟶ StableAdams.GammaSpaceHomotopyTheory.Bisimplicial.diag.obj (pBar X τ) :=
  secDiag X τ ≫ StableAdams.GammaSpaceHomotopyTheory.Bisimplicial.diag.map (forgetBis X τ)

include T in
/-- **The last-fibre inclusion into the bar over a base simplex is weak.** -/
theorem lastIncl_weak : StableAdams.GammaSpaceHomotopyTheory.SSetW.IsWeakEquivalence (lastIncl X τ) :=
  (secDiag_weak X τ).comp (forgetDiag_weak X τ T)

end StableAdams.SectionedFibrationClassification.OpRec
