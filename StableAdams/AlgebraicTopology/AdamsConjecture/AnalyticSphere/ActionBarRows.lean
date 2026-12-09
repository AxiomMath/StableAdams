module

public import StableAdams.AlgebraicTopology.AdamsConjecture.GeneratorDegree.RankOneFiber.LabelProjection
public import StableAdams.AlgebraicTopology.SimplicialObject.Bisimplicial.Diagonal
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Analytic action nerve with the bar degree separated

Keep the full analytic simplicial space as the object coordinate of each
row. An outer map changes only the label string and acts by its prefix
product.
-/

open CategoryTheory CategoryTheory.Limits Simplicial Opposite StableAdams.AlgebraicPermutativeCategories
open StableAdams.ArithmeticFractureSquare.ClassicalAdams.RankOneFull
open StableAdams.GammaSpaceHomotopyTheory.Bisimplicial

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

namespace StableAdams.ArithmeticFractureSquare.PointNerve

variable {X : SimplexCategoryᵒᵖ ⥤ TopCat.{0}}
variable {H : Type} [TopologicalSpace H] [Group H] [IsTopologicalGroup H]

private abbrev labels (H : Type) [TopologicalSpace H] (q : SimplexCategoryᵒᵖ) :
    SimplexCategoryᵒᵖ ⥤ TopCat.{0} :=
  (Functor.const _).obj (TopCat.of (Fin q.unop.len → H))

/-- The row with a fixed bar-label length. -/
abbrev analyticActionBarRow (X : SimplexCategoryᵒᵖ ⥤ TopCat.{0})
    (H : Type) [TopologicalSpace H] (q : SimplexCategoryᵒᵖ) :=
  topProd X (labels H q)

private theorem barRowOp_continuous (A : TopSimpAct X H) {q r : SimplexCategoryᵒᵖ}
    (α : q ⟶ r) (s : SimplexCategoryᵒᵖ) :
    Continuous (X := (analyticActionBarRow X H q).obj s)
      (Y := (analyticActionBarRow X H r).obj s) fun p => nerveOp (A.D.act s) α.unop p := by
  change Continuous (X := X.obj s × (Fin q.unop.len → H))
    (Y := X.obj s × (Fin r.unop.len → H)) (fun p =>
    ((A.D.act s).act p.1 (prefixProd p.2 (α.unop.toOrderHom 0)),
      fun j : Fin r.unop.len => (prefixProd p.2 (α.unop.toOrderHom j.castSucc))⁻¹ *
        prefixProd p.2 (α.unop.toOrderHom j.succ)))
  have h₁ : Continuous (X := X.obj s × (Fin q.unop.len → H)) (Y := X.obj s) (fun p =>
      (A.D.act s).act p.1 (prefixProd p.2 (α.unop.toOrderHom 0))) :=
    (A.cont s).comp (continuous_fst.prodMk ((continuous_prefixProd _).comp continuous_snd))
  have h₂ : Continuous (fun (p : X.obj s × (Fin q.unop.len → H)) (j : Fin r.unop.len) =>
      (prefixProd p.2 (α.unop.toOrderHom j.castSucc))⁻¹ * prefixProd p.2 (α.unop.toOrderHom j.succ)) :=
    continuous_pi fun j => ((continuous_prefixProd (α.unop.toOrderHom j.castSucc)).comp
      continuous_snd).inv.mul ((continuous_prefixProd (α.unop.toOrderHom j.succ)).comp continuous_snd)
  exact h₁.prodMk h₂

/-- The outer bar operation, natural in the original analytic simplicial degree. -/
def analyticActionBarRowMap (A : TopSimpAct X H) {q r : SimplexCategoryᵒᵖ} (α : q ⟶ r) :
    analyticActionBarRow X H q ⟶ analyticActionBarRow X H r where
  app s := TopCat.ofHom ⟨nerveOp (A.D.act s) α.unop, barRowOp_continuous A α s⟩
  naturality _s _t θ := ConcreteCategory.hom_ext _ _ fun p => A.D.nerveOp_map θ α.unop p

/-- The analytic simplicial space of rows with a separate bar direction. -/
def analyticActionBarRows (A : TopSimpAct X H) :
    SimplexCategoryᵒᵖ ⥤ SimplexCategoryᵒᵖ ⥤ TopCat.{0} where
  obj q := analyticActionBarRow X H q
  map α := analyticActionBarRowMap A α
  map_id _q := NatTrans.ext (funext fun s => ConcreteCategory.hom_ext _ _ fun p =>
    nerveOp_id (A.D.act s) p)
  map_comp α β := NatTrans.ext (funext fun s => ConcreteCategory.hom_ext _ _ fun p =>
    nerveOp_comp (A.D.act s) β.unop α.unop p)


private abbrev diagSingRows :
    (SimplexCategoryᵒᵖ ⥤ TopCat.{0}) ⥤ SSet.{0} :=
  (Functor.whiskeringRight _ _ _).obj TopCat.toSSet ⋙ bisimplicialDiag

/-- Sing and diagonalize each analytic row, retaining the outer bar direction. -/
def analyticActionBarBis (A : TopSimpAct X H) : SimplexCategoryᵒᵖ ⥤ SSet.{0} :=
  analyticActionBarRows A ⋙ diagSingRows

private def labelProjection (X : SimplexCategoryᵒᵖ ⥤ TopCat.{0}) (q : SimplexCategoryᵒᵖ) :
    analyticActionBarRow X H q ⟶ analyticActionBarRow
      ((Functor.const SimplexCategoryᵒᵖ).obj (TopCat.of PUnit)) H q where
  app _ := TopCat.ofHom ⟨fun p => (PUnit.unit, p.2), continuous_const.prodMk continuous_snd⟩
  naturality _ _ _ := ConcreteCategory.hom_ext _ _ fun _ => rfl

private def analyticActionBarRowsProj (A : TopSimpAct X H) :
    analyticActionBarRows A ⟶ analyticActionBarRows (trivTopAct H) where
  app q := labelProjection X q
  naturality _ _ _ :=
    NatTrans.ext (funext fun _ => ConcreteCategory.hom_ext _ _ fun _ => rfl)

/-- Projection from the action nerve to the label nerve, with the separate bar direction. -/
def analyticActionBarBisProj (A : TopSimpAct X H) :
    analyticActionBarBis A ⟶ analyticActionBarBis (trivTopAct H) :=
  Functor.whiskerRight (analyticActionBarRowsProj A) diagSingRows


/-- Separating the bar degree preserves the diagonal singular action nerve. -/
def analyticActionBarDiagonalIso (A : TopSimpAct X H) :
    diag.obj (analyticActionBarBis A) ≅ diagSing (topDiag A) :=
  NatIso.ofComponents (fun _ => Iso.refl _) fun {s t} θ => by
    change (diag.obj (analyticActionBarBis A)).map θ = (diagSing (topDiag A)).map θ
    apply ConcreteCategory.hom_ext
    intro σ
    apply ((topDiag A).obj t).toSSetObjEquiv t |>.injective
    apply ContinuousMap.ext
    intro x
    let v := ((topDiag A).obj s).toSSetObjEquiv s σ
    change (X.map θ (nerveOp (A.D.act s) θ.unop (v _)).1,
      (nerveOp (A.D.act s) θ.unop (v _)).2) =
      nerveOp (A.D.act t) θ.unop (X.map θ (v _).1, (v _).2)
    exact (A.D.nerveOp_map θ θ.unop _).symm

theorem analyticActionBarDiagonalIso_proj (A : TopSimpAct X H) :
    diag.map (analyticActionBarBisProj A) ≫ (analyticActionBarDiagonalIso (trivTopAct H)).hom =
      (analyticActionBarDiagonalIso A).hom ≫ diagSingMap (forgetCoord A).topDiagHom :=
  NatTrans.ext (funext fun _ => ConcreteCategory.hom_ext _ _ fun _ => rfl)

end StableAdams.ArithmeticFractureSquare.PointNerve
