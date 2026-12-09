module

public import StableAdams.AlgebraicTopology.SimplicialSet.Realization.HypercoverDescent.SingularAugmentation
public import StableAdams.AlgebraicGeometry.EtaleHomotopy.AnalyticComparison.Descent.ObjectwiseReduction
import Mathlib.Tactic.Lemma
import StableAdams.AlgebraicTopology.SimplicialObject.GeometricRealization.Bisimplicial.DiagonalWeakEquivalence
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The triple diagonal: analytic descent reduces to descent along each row

For a bisimplicial object `D` of `Over B` and a point-space functor `An : Over B ⥤ TopCat`,
Friedlander's middle object is the triple diagonal `tripleF An D`, `k ↦ Sing_k (An D_{k,k})`.

* `rowSing An D : BisSet`, `n ↦ diag (m ↦ Sing (An D_{n,m}))`, the row-wise diagonal of the
  trisimplicial set `(n, m, l) ↦ Sing_l (An D_{n,m})`;
* `triIso D : tripleF An D ≅ diag (rowSing An D)`, with identity components, natural in `D`
  (`tripleF_map_eq`);
* **`isWeak_tripleF_map_of_rows`**: if every row `rowSing An D_n ⟶ rowSing An D'_n` is a weak
  equivalence, then so is `tripleF An f` (the diagonal lemma
  `DiagonalWE.isWeak_diag_of_rowwise`);
* `rowAug V n : (V_{n,•})^{an} ⟶ const (X_n^{an})`, the analytic augmentation of the `n`-th row of a
  pointed rigid hypercovering;
* **`analyticDescentWE_of_rows`**: `AnalyticDescentWE X` holds as soon as each row satisfies
  singular-form descent, `singAug (rowAug V n)` a weak equivalence.

No statement about the analytic rows themselves is made here: that each row is a hypercovering by
surjective local homeomorphisms is the analytic input, and the row descent theorem
is the topological input.
-/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite Simplicial

namespace StableAdams.EtaleHomotopyType

namespace AnalyticMiddle

open StableAdams.AlgebraicPermutativeCategories LiftOver StableAdams.GammaSpaceHomotopyTheory.Bisimplicial SingDescent

section general

variable {B : Scheme.{u}} (An : Over B ⥤ TopCat.{u})

/-- **The row-wise diagonal** `n ↦ diag (m ↦ Sing (An D_{n,m}))`. -/
def rowSing (D : SimplexCategoryᵒᵖ ⥤ SimplexCategoryᵒᵖ ⥤ Over B) : BisSet.{u} :=
  D ⋙ (Functor.whiskeringRight _ _ _).obj (An ⋙ TopCat.toSSet) ⋙ diag

/-- The row-wise diagonal of a map. -/
def rowSingMap {D D' : SimplexCategoryᵒᵖ ⥤ SimplexCategoryᵒᵖ ⥤ Over B} (f : D ⟶ D') :
    rowSing An D ⟶ rowSing An D' :=
  Functor.whiskerRight f ((Functor.whiskeringRight _ _ _).obj (An ⋙ TopCat.toSSet) ⋙ diag)

lemma rowSingMap_app {D D' : SimplexCategoryᵒᵖ ⥤ SimplexCategoryᵒᵖ ⥤ Over B} (f : D ⟶ D')
    (n : SimplexCategoryᵒᵖ) :
    (rowSingMap An f).app n = diag.map (Functor.whiskerRight (f.app n) (An ⋙ TopCat.toSSet)) :=
  rfl

/-- **The triple diagonal is the diagonal of the row-wise diagonal.** -/
def triIso (D : SimplexCategoryᵒᵖ ⥤ SimplexCategoryᵒᵖ ⥤ Over B) :
    (tripleF An).obj D ≅ diag.obj (rowSing An D) :=
  NatIso.ofComponents (fun _ => Iso.refl _) (fun {k k'} θ => by
    ext x
    change ((An ⋙ TopCat.toSSet).map ((D.map θ).app k ≫ (D.obj k').map θ)).app k' (
        ((An ⋙ TopCat.toSSet).obj ((D.obj k).obj k)).map θ x) = _
    simp only [Functor.map_comp, NatTrans.comp_app]
    rfl)

lemma triIso_hom_app (D : SimplexCategoryᵒᵖ ⥤ SimplexCategoryᵒᵖ ⥤ Over B) (k) (x) :
    (triIso An D).hom.app k x = x := rfl

/-- **Naturality of `triIso`.** -/
lemma tripleF_map_eq {D D' : SimplexCategoryᵒᵖ ⥤ SimplexCategoryᵒᵖ ⥤ Over B} (f : D ⟶ D') :
    (triIso An D).hom ≫ diag.map (rowSingMap An f) = (tripleF An).map f ≫ (triIso An D').hom :=
  rfl

/-- **The triple diagonal lemma.** -/
theorem isWeak_tripleF_map_of_rows {D D' : SimplexCategoryᵒᵖ ⥤ SimplexCategoryᵒᵖ ⥤ Over B}
    (f : D ⟶ D') (h : ∀ n, StableAdams.GammaSpaceHomotopyTheory.SSetW.IsWeakEquivalence ((rowSingMap An f).app n)) :
    StableAdams.GammaSpaceHomotopyTheory.SSetW.IsWeakEquivalence ((tripleF An).map f) :=
  DiagonalWE.isWeak_of_iso_conj (diag.map (rowSingMap An f)) ((tripleF An).map f) (triIso An D)
    (triIso An D') (tripleF_map_eq An f) (DiagonalWE.isWeak_diag_of_rowwise _ h)

/-- The target row `diag (m ↦ Sing (An X))` of a constant row is `Sing (An X)`. -/
def constRowIso (Xn : Over B) :
    diag.obj ((Functor.const SimplexCategoryᵒᵖ).obj Xn ⋙ An ⋙ TopCat.toSSet) ≅
      TopCat.toSSet.obj (An.obj Xn) :=
  NatIso.ofComponents (fun _ => Iso.refl _) (fun {k k'} θ => by
    change (((An ⋙ TopCat.toSSet).map (𝟙 Xn)).app k ≫ ((An ⋙ TopCat.toSSet).obj Xn).map θ) ≫ 𝟙 _ =
      𝟙 _ ≫ (TopCat.toSSet.obj (An.obj Xn)).map θ
    rw [CategoryTheory.Functor.map_id, NatTrans.id_app, Category.id_comp, Category.comp_id, Category.id_comp]
    rfl)

/-- The analytic augmentation of a row, into the constant simplicial space. -/
def rowAugOf {Yn : SimplexCategoryᵒᵖ ⥤ Over B} {Xn : Over B}
    (a : Yn ⟶ (Functor.const SimplexCategoryᵒᵖ).obj Xn) :
    Yn ⋙ An ⟶ (Functor.const SimplexCategoryᵒᵖ).obj (An.obj Xn) :=
  Functor.whiskerRight a An ≫ (Functor.constComp _ Xn An).hom

/-- **A row map is the singular augmentation of the row.** -/
lemma row_eq_singAug {Yn : SimplexCategoryᵒᵖ ⥤ Over B} {Xn : Over B}
    (a : Yn ⟶ (Functor.const SimplexCategoryᵒᵖ).obj Xn) :
    (Iso.refl _).hom ≫ singAug (rowAugOf An a) =
      diag.map (Functor.whiskerRight a (An ⋙ TopCat.toSSet)) ≫ (constRowIso An Xn).hom := by
  ext k x
  change (TopCat.toSSet.map (An.map (a.app k) ≫ 𝟙 _)).app k x =
    (TopCat.toSSet.map (An.map (a.app k))).app k x
  rw [Category.comp_id]

/-- **Singular-form descent of a row gives the weak equivalence of its row map.** -/
lemma isWeak_row_of_singAug {Yn : SimplexCategoryᵒᵖ ⥤ Over B} {Xn : Over B}
    (a : Yn ⟶ (Functor.const SimplexCategoryᵒᵖ).obj Xn)
    (h : StableAdams.GammaSpaceHomotopyTheory.SSetW.IsWeakEquivalence (singAug (rowAugOf An a))) :
    StableAdams.GammaSpaceHomotopyTheory.SSetW.IsWeakEquivalence (diag.map (Functor.whiskerRight a (An ⋙ TopCat.toSSet))) :=
  DiagonalWE.isWeak_of_iso_conj _ _ (Iso.refl _) (constRowIso An Xn) (row_eq_singAug An a) h

end general

section analytic

variable (X : SimplicialObject (Over SpecC)) [∀ n, IsLocallyNoetherian ((Xs X).obj n)]

/-- **The analytic augmentation of the `n`-th row** of a pointed rigid hypercovering,
`(V_{n,•})^{an} ⟶ const (X_n^{an})`. -/
def rowAug (V : SimplicialRigidHypercover ℂ (Xs X)) (n : SimplexCategoryᵒᵖ) :
    (hypOverF.obj V).obj n ⋙ ptFunctor ⟶
      (Functor.const SimplexCategoryᵒᵖ).obj (ptFunctor.obj (X.obj n)) :=
  rowAugOf ptFunctor ((augOver _ (hypAug V)).app n)

/-- **Analytic descent from singular-form row descent.** -/
theorem analyticDescentWE_of_rows
    (h : ∀ (V : SimplicialRigidHypercover ℂ (Xs X)) (n : SimplexCategoryᵒᵖ),
      StableAdams.GammaSpaceHomotopyTheory.SSetW.IsWeakEquivalence (singAug (rowAug X V n))) :
    AnalyticDescentWE X := by
  intro V
  exact isWeak_tripleF_map_of_rows ptFunctor _ fun n =>
    isWeak_row_of_singAug ptFunctor _ (h V n)

end analytic

end AnalyticMiddle

end StableAdams.EtaleHomotopyType
