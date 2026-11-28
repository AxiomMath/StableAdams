module

public import StableAdams.AlgebraicTopology.SimplicialObject.GeometricRealization.Bisimplicial.DoubleRealization
public import StableAdams.AlgebraicGeometry.EtaleHomotopy.RigidCech.Basic
public import StableAdams.Topology.Compactness.CompactlyGenerated.KProductQuotientMap
public import Mathlib.Tactic.Linter.HaveILetI
public import StableAdams.Topology.Compactness.CompactlyGenerated.IsGeneratedBy
public import StableAdams.AlgebraicTopology.SimplicialSet.Realization.SingularSet.SingularCubicalEquiv
public import Std.Internal.Order.Automation
public import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Diagonal versus iterated realization of a bisimplicial space

For `X : Δᵒᵖ ⥤ Δᵒᵖ ⥤ TopCat.{0}` with every `X_{p,q}` compactly generated (`LevelwiseCG X`):

* `diagIterHomeo X hX : Qk(diag X) ≃ₜ Qk(r ↦ Qk(X_{•,r}))`, an actual homeomorphism of kified
  coends. The outer coend runs over the second (nerve) index;
* `diagIterHomeo_generator`: `[n, x, t] ↦ [n, [n, x, t], t]`;
* `diagIterHomeo_symm_generator`: the inverse sends `[r, [p, x, s], u]` to `Θ_{p,r}(x, s, u)`, the
  realized box family evaluated at the point of `|Δ[p] ⊗ Δ[r]|` corresponding to `(s, u)` under
  `ordProdHomeo` (`theta_apply`).

`Θ_{p,q}` (`theta`) is continuous jointly in the coefficient and in both simplex variables. It is
the exponential transpose of the realized box family
`|Δ[p] ⊗ Δ[q]| → [X_{p,q}, Qk(diag X)]ₖ` (`boxFamily`). It carries the ordinary product
topology because `X_{p,q}` is a `k`-space and `Δᵖ × Δ^q` is compact Hausdorff
(`kProdHomeomorphProd`). Each row inverse is continuous on `Q(X_{•,r}) × Δʳ` because the product of
a quotient map with the locally compact `Δʳ` is a quotient map.
-/

noncomputable section
open CategoryTheory MonoidalCategory CartesianMonoidalCategory Opposite Simplicial Topology
open StableAdams.ArithmeticFractureSquare.CompactTest StableAdams.GammaSpaceHomotopyTheory.RealizationPiZero StableAdams.SimplicialSpaceRealization StableAdams.GammaSpaceHomotopyTheory.Bisimplicial

namespace StableAdams.ConnectiveComplexKTheory.TopReal

abbrev BiSpace := SimplexCategoryᵒᵖ ⥤ SimplexCategoryᵒᵖ ⥤ TopCat.{0}

variable (X : BiSpace)

/-- The diagonal simplicial space. -/
abbrev D : SimplexCategoryᵒᵖ ⥤ TopCat.{0} := StableAdams.AlgebraicPermutativeCategories.bisimplicialDiag.obj X

theorem D_obj (n : SimplexCategoryᵒᵖ) : (D X).obj n = (X.obj n).obj n := rfl

theorem D_map {m n : SimplexCategory} (θ : m ⟶ n) (y : (D X).obj (op n)) :
    (D X).map θ.op y = (X.obj (op m)).map θ.op ((X.map θ.op).app (op n) y) := rfl

variable {X}

/-- The box coefficient `X(a, b) x ∈ X_{m,m}` of an `m`-simplex `(a, b)` of `Δ[p] ⊗ Δ[q]`. -/
def boxCoef {p q m : SimplexCategory} (σ : (Δ[p.len] ⊗ Δ[q.len] : SSet.{0}).obj (op m))
    (x : (X.obj (op p)).obj (op q)) : (D X).obj (op m) :=
  (X.map (SSet.stdSimplex.objEquiv σ.1).op).app (op m) ((X.obj (op p)).map (SSet.stdSimplex.objEquiv σ.2).op x)

theorem boxCoef_map {p q m n : SimplexCategory} (θ : m ⟶ n) (σ : (Δ[p.len] ⊗ Δ[q.len] : SSet.{0}).obj (op n))
    (x : (X.obj (op p)).obj (op q)) :
    boxCoef ((Δ[p.len] ⊗ Δ[q.len] : SSet.{0}).map θ.op σ) x = (D X).map θ.op (boxCoef σ x) := by
  rw [D_map]
  simp only [boxCoef]
  have h1 : SSet.stdSimplex.objEquiv (((Δ[p.len] ⊗ Δ[q.len] : SSet.{0}).map θ.op σ).1) =
      θ ≫ SSet.stdSimplex.objEquiv σ.1 := rfl
  have h2 : SSet.stdSimplex.objEquiv (((Δ[p.len] ⊗ Δ[q.len] : SSet.{0}).map θ.op σ).2) =
      θ ≫ SSet.stdSimplex.objEquiv σ.2 := rfl
  rw [h1, h2, op_comp, op_comp, X.map_comp, Functor.map_comp]
  change ((X.map (SSet.stdSimplex.objEquiv σ.1).op ≫ X.map θ.op).app (op m))
      ((X.obj (op p)).map θ.op ((X.obj (op p)).map (SSet.stdSimplex.objEquiv σ.2).op x)) = _
  rw [NatTrans.comp_app]
  change ((X.map θ.op).app (op m)) (((X.map (SSet.stdSimplex.objEquiv σ.1).op).app (op m))
      ((X.obj (op p)).map θ.op _)) = _
  rw [← ConcreteCategory.comp_apply ((X.obj (op p)).map θ.op), (X.map (SSet.stdSimplex.objEquiv σ.1).op).naturality θ.op,
    ConcreteCategory.comp_apply, ← ConcreteCategory.comp_apply _ ((X.map θ.op).app (op m)),
    (X.map θ.op).naturality θ.op, ConcreteCategory.comp_apply]

instance isGeneratedBy_stdSimplex (m : ℕ) : IsGeneratedBy tests.{0} (stdSimplex ℝ (Fin (m + 1))) :=
  inferInstanceAs (IsGeneratedBy tests.{0} (tests (CompHaus.of (stdSimplex ℝ (Fin (m + 1))))))

/-- The class `[m, X(σ) a, w] ∈ Qk(diag X)` as a jointly continuous function of `(a, w)`. -/
def boxGen {p q m : SimplexCategory} (σ : (Δ[p.len] ⊗ Δ[q.len] : SSet.{0}).obj (op m)) :
    C(kProd.{0} ((X.obj (op p)).obj (op q)) (stdSimplex ℝ (Fin (m.len + 1))), Qk (D X)) :=
  ⟨fun aw => WithGeneratedByTopology.equiv.symm
      (mk (Z := D X) m (boxCoef σ (WithGeneratedByTopology.equiv aw).1)
        ((SimplexCategory.toTopSet m).symm (WithGeneratedByTopology.equiv aw).2)),
    (IsGeneratedBy.equiv_symm_comp_continuous_iff (X := tests.{0}) _).2
      ((continuous_mk (Z := D X) m).comp
        ((((X.map (SSet.stdSimplex.objEquiv σ.1).op).app (op m)).hom.continuous.comp
          (((X.obj (op p)).map (SSet.stdSimplex.objEquiv σ.2).op).hom.continuous.comp continuous_kProd_fst)).prodMk
          ((SimplexCategory.toTopSet m).symm.continuous.comp continuous_kProd_snd)))⟩

theorem kHom_ext {A Z : Type} [TopologicalSpace A] [TopologicalSpace Z] {f g : kHom.{0} A Z}
    (h : ∀ a, WithGeneratedByTopology.equiv f a = WithGeneratedByTopology.equiv g a) : f = g :=
  WithGeneratedByTopology.equiv.injective (ContinuousMapGeneratedBy.ext (funext h))

/-- Evaluation of a `k`-hom. -/
def kev {A Z : Type} [TopologicalSpace A] [TopologicalSpace Z] (f : kHom.{0} A Z) (a : A) : Z :=
  WithGeneratedByTopology.equiv f a

variable (X) in
/-- **The coefficient-parametrized box family** over `Δ[p] ⊗ Δ[q]`, valued in `[X_{p,q}, Qk(diag X)]ₖ`. -/
def boxFamily (p q : SimplexCategory) :
    SimpFamily (Δ[p.len] ⊗ Δ[q.len] : SSet.{0}) (TopCat.of (kHom.{0} ((X.obj (op p)).obj (op q)) (Qk (D X)))) where
  F m σ := expEquiv (boxGen σ)
  nat {m n} θ σ := by
    ext w
    apply kHom_ext
    intro a
    change WithGeneratedByTopology.equiv.symm
        (mk (Z := D X) m (boxCoef _ a) ((SimplexCategory.toTopSet m).symm w : Δ.{0} m)) =
      WithGeneratedByTopology.equiv.symm
        (mk (Z := D X) n (boxCoef σ a) ((SimplexCategory.toTopSet n).symm (stdSimplex.map θ w)))
    rw [boxCoef_map]
    exact congrArg _ ((mk_rel (Z := D X) θ (boxCoef σ a) _).trans
      (congrArg (mk (Z := D X) n (boxCoef σ a)) (SimplexCategory.toTop_map_toTopSet_symm θ w)))

theorem boxCoef_eq {p q m : SimplexCategory} (σ : (Δ[p.len] ⊗ Δ[q.len] : SSet.{0}).obj (op m))
    (x : (X.obj (op p)).obj (op q)) :
    boxCoef σ x = (X.map (SSet.stdSimplex.objEquiv σ.1).op).app (op m)
      ((X.obj (op p)).map (SSet.stdSimplex.objEquiv σ.2).op x) := rfl

theorem restrictT_left {p p' q m : SimplexCategory} (α : p ⟶ p') (a : m ⟶ p) (b : m ⟶ q)
    (x : (X.obj (op p')).obj (op q)) :
    (X.map a.op).app (op m) ((X.obj (op p)).map b.op ((X.map α.op).app (op q) x)) =
      (X.map (a ≫ α).op).app (op m) ((X.obj (op p')).map (b ≫ 𝟙 q).op x) := by
  rw [Category.comp_id, op_comp, X.map_comp, NatTrans.comp_app, ConcreteCategory.comp_apply]
  congr 1
  exact (ConcreteCategory.congr_hom ((X.map α.op).naturality b.op) x).symm

theorem restrictT_right {p q q' m : SimplexCategory} (β : q ⟶ q') (a : m ⟶ p) (b : m ⟶ q)
    (x : (X.obj (op p)).obj (op q')) :
    (X.map a.op).app (op m) ((X.obj (op p)).map b.op ((X.obj (op p)).map β.op x)) =
      (X.map (a ≫ 𝟙 p).op).app (op m) ((X.obj (op p)).map (b ≫ β).op x) := by
  rw [Category.comp_id, op_comp, Functor.map_comp, ConcreteCategory.comp_apply]

theorem boxCoef_left {p p' q m : SimplexCategory} (α : p ⟶ p')
    (σ : (Δ[p.len] ⊗ Δ[q.len] : SSet.{0}).obj (op m)) (x : (X.obj (op p')).obj (op q)) :
    boxCoef ((SSet.stdSimplex.map α ⊗ₘ SSet.stdSimplex.map (𝟙 q)).app (op m) σ) x =
      boxCoef σ ((X.map α.op).app (op q) x) :=
  (restrictT_left α (SSet.stdSimplex.objEquiv σ.1) (SSet.stdSimplex.objEquiv σ.2) x).symm

theorem boxCoef_right {p q q' m : SimplexCategory} (β : q ⟶ q')
    (σ : (Δ[p.len] ⊗ Δ[q.len] : SSet.{0}).obj (op m)) (x : (X.obj (op p)).obj (op q')) :
    boxCoef ((SSet.stdSimplex.map (𝟙 p) ⊗ₘ SSet.stdSimplex.map β).app (op m) σ) x =
      boxCoef σ ((X.obj (op p)).map β.op x) :=
  (restrictT_right β (SSet.stdSimplex.objEquiv σ.1) (SSet.stdSimplex.objEquiv σ.2) x).symm

/-- **Levelwise compact generation** of a bisimplicial space. -/
def LevelwiseCG (X : BiSpace) : Prop := ∀ p q, UCompactlyGeneratedSpace.{0} ((X.obj p).obj q)

variable (X) in
/-- `(s, t) ↦ (a ↦ |box_a|(ordProd⁻¹(s, t)))`, continuous into `[X_{p,q}, Qk(diag X)]ₖ`. -/
def boxCurve (p q : SimplexCategory) :
    C(Δ.{0} p × Δ.{0} q, kHom.{0} ((X.obj (op p)).obj (op q)) (Qk (D X))) :=
  (realDesc (boxFamily X p q)).hom.comp
    ⟨(ordProdHomeo p.len q.len).symm, (ordProdHomeo p.len q.len).symm.continuous⟩

/-- **`Θ_{p,q} : X_{p,q} × Δᵖ × Δ^q → Qk(diag X)`**, jointly continuous in the coefficient and
both simplex variables (ordinary product topology), using levelwise compact generation. -/
def theta (hX : LevelwiseCG X) (p q : SimplexCategory) :
    C((X.obj (op p)).obj (op q) × (Δ.{0} p × Δ.{0} q), Qk (D X)) :=
  haveI := hX (op p) (op q)
  haveI := isGeneratedBy_of_uCompactlyGeneratedSpace.{0} ((X.obj (op p)).obj (op q))
  (expEquiv.symm (boxCurve X p q)).comp
    ⟨(kProdHomeomorphProd (X := (X.obj (op p)).obj (op q)) (Δ.{0} p × Δ.{0} q)).symm,
      (kProdHomeomorphProd (X := (X.obj (op p)).obj (op q)) (Δ.{0} p × Δ.{0} q)).symm.continuous⟩

theorem theta_apply (hX : LevelwiseCG X) {p q : SimplexCategory} (x : (X.obj (op p)).obj (op q))
    (st : Δ.{0} p × Δ.{0} q) :
    theta hX p q (x, st) =
      kev (realDesc (boxFamily X p q) ((ordProdHomeo p.len q.len).symm st)) x :=
  rfl

theorem realDesc_boxFamily {p q : SimplexCategory} {n : ℕ} (σ : (Δ[p.len] ⊗ Δ[q.len] : SSet.{0}) _⦋n⦌)
    (w : stdSimplex ℝ (Fin (n + 1))) (x : (X.obj (op p)).obj (op q)) :
    kev (realDesc (boxFamily X p q) (simplex σ w)) x =
      WithGeneratedByTopology.equiv.symm
        (mk (Z := D X) ⦋n⦌ (boxCoef σ x) ((SimplexCategory.toTopSet ⦋n⦌).symm w)) := by
  rw [realDesc_simplex]
  rfl

theorem theta_left (hX : LevelwiseCG X) {p p' q : SimplexCategory} (α : p ⟶ p')
    (x : (X.obj (op p')).obj (op q)) (s : Δ.{0} p) (t : Δ.{0} q) :
    theta hX p q ((X.map α.op).app (op q) x, (s, t)) = theta hX p' q (x, (simplexMap α s, t)) := by
  have ht : simplexMap (𝟙 q) t = t := by
    change SimplexCategory.toTop.map (𝟙 q) t = t
    rw [CategoryTheory.Functor.map_id]; rfl
  rw [theta_apply, theta_apply]
  conv_rhs => rw [← ht]
  rw [ordProdHomeo_symm_natural (p := p.len) (p' := p'.len) (q := q.len) (q' := q.len) α (𝟙 q)]
  obtain ⟨n, σ, w, hz⟩ := exists_simplex ((ordProdHomeo p.len q.len).symm (s, t))
  rw [← hz, simplex_naturality, realDesc_boxFamily, realDesc_boxFamily, boxCoef_left]

theorem theta_right (hX : LevelwiseCG X) {p q q' : SimplexCategory} (β : q ⟶ q')
    (x : (X.obj (op p)).obj (op q')) (s : Δ.{0} p) (t : Δ.{0} q) :
    theta hX p q ((X.obj (op p)).map β.op x, (s, t)) = theta hX p q' (x, (s, simplexMap β t)) := by
  have hs : simplexMap (𝟙 p) s = s := by
    change SimplexCategory.toTop.map (𝟙 p) s = s
    rw [CategoryTheory.Functor.map_id]; rfl
  rw [theta_apply, theta_apply]
  conv_rhs => rw [← hs]
  rw [ordProdHomeo_symm_natural (p := p.len) (p' := p.len) (q := q.len) (q' := q'.len) (𝟙 p) β]
  obtain ⟨n, σ, w, hz⟩ := exists_simplex ((ordProdHomeo p.len q.len).symm (s, t))
  rw [← hz, simplex_naturality, realDesc_boxFamily, realDesc_boxFamily, boxCoef_right]

/-! ### Rows and the forward map -/

/-- The row functor `X ↦ (r ↦ Qk(X_{•,r}))` (the outer direction is the second index). -/
abbrev rowFunctor : BiSpace ⥤ (SimplexCategoryᵒᵖ ⥤ TopCat.{0}) :=
  flipFunctor _ _ _ ⋙ (Functor.whiskeringRight _ _ _).obj
    (qkFunctor.{0} ⋙ CompactlyGenerated.compactlyGeneratedToTop)

variable (X) in
/-- The iterated realization's simplicial space `r ↦ Qk(X_{•,r})`. -/
abbrev W : SimplexCategoryᵒᵖ ⥤ TopCat.{0} := rowFunctor.obj X

/-- The class of `[p, x, s]` in the `r`-th row realization. -/
def rmk {r : SimplexCategory} (p : SimplexCategory) (x : (X.obj (op p)).obj (op r)) (s : Δ.{0} p) :
    (W X).obj (op r) :=
  (WithGeneratedByTopology.equiv (X := tests.{0})).symm (StableAdams.SimplicialSpaceRealization.mk (Z := X.flip.obj (op r)) p x s)

theorem W_map_rmk {r r' p : SimplexCategory} (β : r ⟶ r') (x : (X.obj (op p)).obj (op r')) (s : Δ.{0} p) :
    (W X).map β.op (rmk p x s) = rmk p ((X.obj (op p)).map β.op x) s := by
  rfl

theorem rmk_left {r p p' : SimplexCategory} (α : p ⟶ p') (x : (X.obj (op p')).obj (op r)) (s : Δ.{0} p) :
    rmk (X := X) p ((X.map α.op).app (op r) x) s = rmk p' x (simplexMap α s) :=
  congrArg (WithGeneratedByTopology.equiv (X := tests.{0})).symm (mk_rel (Z := X.flip.obj (op r)) α x s)

theorem rmk_surjective {r : SimplexCategory} (w : (W X).obj (op r)) : ∃ p x s, rmk (X := X) p x s = w := by
  obtain ⟨p, x, s, h⟩ := mk_surjective
    ((WithGeneratedByTopology.equiv (X := tests.{0}) (Y := Q (X.flip.obj (op r)))) w)
  exact ⟨p, x, s, by rw [rmk, h]; rfl⟩

theorem continuous_rmk (hX : LevelwiseCG X) (n : SimplexCategory) :
    Continuous fun xt : (X.obj (op n)).obj (op n) × Δ.{0} n => rmk (X := X) n xt.1 xt.2 := by
  haveI := hX (op n) (op n)
  haveI := isGeneratedBy_of_uCompactlyGeneratedSpace.{0} ((X.obj (op n)).obj (op n))
  haveI := isGeneratedBy_prod (X := (X.obj (op n)).obj (op n)) (Δ.{0} n)
  exact (IsGeneratedBy.equiv_symm_comp_continuous_iff (X := tests.{0})
    (Y := (X.obj (op n)).obj (op n) × Δ.{0} n)
    (fun xt => StableAdams.SimplicialSpaceRealization.mk (Z := X.flip.obj (op n)) n xt.1 xt.2)).2 (continuous_mk (Z := X.flip.obj (op n)) n)

/-- **The forward map** `Q(diag X) → Q(W)`, `[n, x, t] ↦ [n, [n, x, t], t]`. -/
def fwdQ (hX : LevelwiseCG X) : C(Q (D X), Q (W X)) :=
  lift (fun n => ⟨fun xt => StableAdams.SimplicialSpaceRealization.mk (Z := W X) n (rmk n xt.1 xt.2) xt.2,
      (continuous_mk (Z := W X) n).comp ((continuous_rmk hX n).prodMk continuous_snd)⟩)
    fun {m n} α z t => by
      change StableAdams.SimplicialSpaceRealization.mk (Z := W X) m (rmk m ((D X).map α.op z) t) t =
        StableAdams.SimplicialSpaceRealization.mk (Z := W X) n (rmk n z (simplexMap α t)) (simplexMap α t)
      have e : rmk (X := X) m ((D X).map α.op z) t = (W X).map α.op (rmk n z (simplexMap α t)) :=
        (congrArg (fun y => rmk (X := X) m y t) ((D_map X α z).trans
          (ConcreteCategory.congr_hom ((X.map α.op).naturality α.op) z).symm)).trans
          ((rmk_left α ((X.obj (op n)).map α.op z) t).trans (W_map_rmk α z (simplexMap α t)).symm)
      rw [e]
      exact mk_rel (Z := W X) α _ t

theorem fwdQ_mk (hX : LevelwiseCG X) (n : SimplexCategory) (x : (X.obj (op n)).obj (op n)) (t : Δ.{0} n) :
    fwdQ hX (StableAdams.SimplicialSpaceRealization.mk (Z := D X) n x t) = StableAdams.SimplicialSpaceRealization.mk (Z := W X) n (rmk n x t) t := rfl

/-! ### The inverse -/

/-- The `r`-th row of the inverse, on the ordinary product `Q(X_{•,r}) × Δʳ`:
`([p, x, s], u) ↦ Θ_{p,r}(x, s, u)`. -/
def rowGen (hX : LevelwiseCG X) (r : SimplexCategory) : C(Gen (X.flip.obj (op r)) × Δ.{0} r, Qk (D X)) :=
  ⟨fun q => theta hX q.1.1 r (q.1.2.1, (q.1.2.2, q.2)), by
    have hc : Continuous fun q : Σ p : SimplexCategory, ((X.obj (op p)).obj (op r) × Δ.{0} p) × Δ.{0} r =>
        theta hX q.1 r (q.2.1.1, (q.2.1.2, q.2.2)) :=
      continuous_sigma fun p => (theta hX p r).continuous.comp
        ((continuous_fst.comp continuous_fst).prodMk ((continuous_snd.comp continuous_fst).prodMk continuous_snd))
    have e : (fun q : Gen (X.flip.obj (op r)) × Δ.{0} r => theta hX q.1.1 r (q.1.2.1, (q.1.2.2, q.2))) =
        (fun q : Σ p : SimplexCategory, ((X.obj (op p)).obj (op r) × Δ.{0} p) × Δ.{0} r =>
          theta hX q.1 r (q.2.1.1, (q.2.1.2, q.2.2))) ∘ (Homeomorph.sigmaProdDistrib) := by
      funext ⟨⟨i, a⟩, b⟩; rfl
    rw [e]
    exact hc.comp (Homeomorph.sigmaProdDistrib).continuous⟩

/-- The `r`-th row of the inverse, on the ordinary product `Q(X_{•,r}) × Δʳ`:
`([p, x, s], u) ↦ Θ_{p,r}(x, s, u)`. -/
def rowInv (hX : LevelwiseCG X) (r : SimplexCategory) : C(Q (X.flip.obj (op r)) × Δ.{0} r, Qk (D X)) where
  toFun vu := Quot.lift (fun g : Gen (X.flip.obj (op r)) => rowGen hX r (g, vu.2))
    (fun _ _ h => by
      cases h with
      | mk α z t => exact theta_left hX α z t vu.2) vu.1
  continuous_toFun :=
    (isQuotientMap_quotMk (Z := X.flip.obj (op r))).continuous_lift_prod_left (rowGen hX r).continuous

theorem rowInv_mk (hX : LevelwiseCG X) {r p : SimplexCategory} (x : (X.obj (op p)).obj (op r)) (s : Δ.{0} p)
    (u : Δ.{0} r) :
    rowInv hX r (StableAdams.SimplicialSpaceRealization.mk (Z := X.flip.obj (op r)) p x s, u) = theta hX p r (x, (s, u)) := rfl

/-- The underlying point of the row realization, `Qk(X_{•,r}) → Q(X_{•,r})`. -/
def wDown (r : SimplexCategory) : C((W X).obj (op r), Q (X.flip.obj (op r))) :=
  ⟨fun w => WithGeneratedByTopology.equiv (X := tests.{0}) (Y := Q (X.flip.obj (op r))) w, by
    exact WithGeneratedByTopology.continuous_equiv (X := tests.{0}) (Y := Q (X.flip.obj (op r)))⟩

/-- The inverse out of the ordinary iterated coend. -/
def invQ (hX : LevelwiseCG X) : C(Q (W X), Qk (D X)) :=
  lift (Z := W X) (Y := Qk (D X)) (fun r => (rowInv hX r).comp ((wDown r).prodMap (ContinuousMap.id _)))
    fun {r r'} β w u => by
      obtain ⟨p, x, s, rfl⟩ := rmk_surjective w
      change rowInv hX r (wDown r ((W X).map β.op (rmk p x s)), u) =
        rowInv hX r' (wDown r' (rmk p x s), simplexMap β u)
      rw [W_map_rmk]
      exact theta_right hX β x s u

theorem invQ_mk (hX : LevelwiseCG X) {r p : SimplexCategory} (x : (X.obj (op p)).obj (op r)) (s : Δ.{0} p)
    (u : Δ.{0} r) :
    invQ hX (StableAdams.SimplicialSpaceRealization.mk (Z := W X) r (rmk p x s) u) = theta hX p r (x, (s, u)) := rfl

theorem boxCoef_id {n : ℕ} (x : (X.obj (op ⦋n⦌)).obj (op ⦋n⦌)) :
    boxCoef (X := X) (p := ⦋n⦌) (q := ⦋n⦌) (m := ⦋n⦌) (idSimplex (op ⦋n⦌)) x = x := by
  change (X.map (SSet.stdSimplex.objEquiv.{0} (SSet.stdSimplex.objEquiv.{0}.symm (𝟙 ⦋n⦌))).op).app _
    ((X.obj (op ⦋n⦌)).map (SSet.stdSimplex.objEquiv.{0} (SSet.stdSimplex.objEquiv.{0}.symm (𝟙 ⦋n⦌))).op x) = x
  simp

theorem theta_diag (hX : LevelwiseCG X) {n : ℕ} (x : (X.obj (op ⦋n⦌)).obj (op ⦋n⦌))
    (t : stdSimplex ℝ (Fin (n + 1))) :
    theta hX ⦋n⦌ ⦋n⦌
        (x, ((SimplexCategory.toTopSet ⦋n⦌).symm t, (SimplexCategory.toTopSet ⦋n⦌).symm t)) =
      WithGeneratedByTopology.equiv.symm
        (StableAdams.SimplicialSpaceRealization.mk (Z := D X) ⦋n⦌ x ((SimplexCategory.toTopSet ⦋n⦌).symm t)) := by
  have h : (ordProdHomeo n n).symm
      ((SimplexCategory.toTopSet ⦋n⦌).symm t, (SimplexCategory.toTopSet ⦋n⦌).symm t) =
      simplex (idSimplex (op ⦋n⦌)) t := by
    rw [Homeomorph.symm_apply_eq, ordProdHomeo_simplex_pair]
    simp [idSimplex]
  rw [theta_apply, h, realDesc_boxFamily, boxCoef_id]

variable (X) in
/-- **The diagonal-versus-iterated realization homeomorphism** `Qk(diag X) ≃ₜ Qk(r ↦ Qk(X_{•,r}))`
for a levelwise compactly generated bisimplicial space. -/
def diagIterHomeo (hX : LevelwiseCG X) : Qk (D X) ≃ₜ Qk (W X) where
  toFun := kifyMap (fwdQ hX)
  invFun := (invQ hX).comp ⟨WithGeneratedByTopology.equiv, WithGeneratedByTopology.continuous_equiv⟩
  left_inv y := by
    obtain ⟨n, x, t, h⟩ := mk_surjective (WithGeneratedByTopology.equiv (X := tests.{0}) y)
    obtain rfl : y = WithGeneratedByTopology.equiv.symm (StableAdams.SimplicialSpaceRealization.mk (Z := D X) n x t) := by
      rw [h]; rfl
    obtain ⟨t, rfl⟩ := (SimplexCategory.toTopSet n).symm.surjective t
    change theta hX n n
      (x, ((SimplexCategory.toTopSet n).symm t, (SimplexCategory.toTopSet n).symm t)) = _
    exact theta_diag (n := n.len) hX x t
  right_inv z := by
    obtain ⟨r, w, u, h⟩ := mk_surjective (WithGeneratedByTopology.equiv (X := tests.{0}) z)
    obtain rfl : z = WithGeneratedByTopology.equiv.symm (StableAdams.SimplicialSpaceRealization.mk (Z := W X) r w u) := by
      rw [h]; rfl
    obtain ⟨p, x, s, rfl⟩ := rmk_surjective w
    change WithGeneratedByTopology.equiv.symm (fwdQ hX (WithGeneratedByTopology.equiv
      (invQ hX (StableAdams.SimplicialSpaceRealization.mk (Z := W X) r (rmk p x s) u)))) = _
    rw [invQ_mk, theta_apply]
    obtain ⟨m, σ, w', hz⟩ := exists_simplex ((ordProdHomeo p.len r.len).symm (s, u))
    have hst := congrArg (ordProdHomeo p.len r.len) hz
    rw [Homeomorph.apply_symm_apply, ordProdHomeo_simplex_pair] at hst
    rw [← hz, realDesc_boxFamily]
    obtain rfl : simplexMap (SSet.stdSimplex.objEquiv σ.1) ((SimplexCategory.toTopSet ⦋m⦌).symm w') = s :=
      (SimplexCategory.toTop_map_toTopSet_symm _ w').trans (congrArg Prod.fst hst)
    obtain rfl : simplexMap (SSet.stdSimplex.objEquiv σ.2) ((SimplexCategory.toTopSet ⦋m⦌).symm w') = u :=
      (SimplexCategory.toTop_map_toTopSet_symm _ w').trans (congrArg Prod.snd hst)
    have e1 : rmk (X := X) ⦋m⦌ (boxCoef σ x) ((SimplexCategory.toTopSet ⦋m⦌).symm w') =
        (W X).map (SSet.stdSimplex.objEquiv σ.2).op
          (rmk p x (simplexMap (SSet.stdSimplex.objEquiv σ.1) ((SimplexCategory.toTopSet ⦋m⦌).symm w'))) :=
      (rmk_left (SSet.stdSimplex.objEquiv σ.1) _ _).trans (W_map_rmk _ x _).symm
    change WithGeneratedByTopology.equiv.symm (StableAdams.SimplicialSpaceRealization.mk (Z := W X) ⦋m⦌
      (rmk ⦋m⦌ (boxCoef σ x) ((SimplexCategory.toTopSet ⦋m⦌).symm w'))
      ((SimplexCategory.toTopSet ⦋m⦌).symm w')) = _
    rw [e1]
    exact congrArg _ (mk_rel (Z := W X) (SSet.stdSimplex.objEquiv σ.2) _ _)

/-- **The literal diagonal generator formula** `[n, x, t] ↦ [n, [n, x, t], t]`. -/
theorem diagIterHomeo_generator (hX : LevelwiseCG X) (n : SimplexCategory) (x : (X.obj (op n)).obj (op n))
    (t : Δ.{0} n) :
    diagIterHomeo X hX (WithGeneratedByTopology.equiv.symm
        (StableAdams.SimplicialSpaceRealization.mk (Z := StableAdams.AlgebraicPermutativeCategories.bisimplicialDiag.obj X) n x t)) =
      WithGeneratedByTopology.equiv.symm (StableAdams.SimplicialSpaceRealization.mk (Z := rowFunctor.obj X) n
        ((WithGeneratedByTopology.equiv (X := tests.{0})).symm (StableAdams.SimplicialSpaceRealization.mk (Z := X.flip.obj (op n)) n x t)) t) := rfl

/-- The inverse on generators: `[r, [p, x, s], u] ↦ Θ_{p,r}(x, s, u)`. -/
theorem diagIterHomeo_symm_generator (hX : LevelwiseCG X) {r p : SimplexCategory}
    (x : (X.obj (op p)).obj (op r)) (s : Δ.{0} p) (u : Δ.{0} r) :
    (diagIterHomeo X hX).symm (WithGeneratedByTopology.equiv.symm
        (StableAdams.SimplicialSpaceRealization.mk (Z := rowFunctor.obj X) r (rmk p x s) u)) = theta hX p r (x, (s, u)) := rfl

end StableAdams.ConnectiveComplexKTheory.TopReal
