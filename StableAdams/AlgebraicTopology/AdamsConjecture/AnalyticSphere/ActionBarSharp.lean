module

public import StableAdams.AlgebraicTopology.AdamsConjecture.AnalyticSphere.ActionBarRows
import all StableAdams.AlgebraicTopology.AdamsConjecture.AnalyticSphere.ActionBarRows
public import StableAdams.AlgebraicTopology.AdamsConjecture.GeneratorDegree.RankOneFiber.SphereFiber
public import StableAdams.AlgebraicTopology.SimplicialSet.SharpMap.Defs
public import StableAdams.AlgebraicTopology.HomotopyLimit.HomotopyPullback.Basic
import Batteries.Tactic.OpenPrivate
import StableAdams.AlgebraicTopology.HomotopyLimit.HomotopyPullback.Product
import StableAdams.AlgebraicTopology.SimplicialSet.SharpMap.Basic
import StableAdams.AlgebraicTopology.SimplicialObject.Bisimplicial.SharpDiagonalDescent
import StableAdams.AlgebraicTopology.SimplicialSet.SharpMap.SpanBaseComparison
import StableAdams.AlgebraicTopology.HomotopyLimit.HomotopyPullback.SimplicialSet
import StableAdams.AlgebraicTopology.AdamsConjecture.RankOne.NormalizerBar.BaseVertex
import Std.Internal.Order.Automation

@[expose] public section

/-!
# Sharpness of the analytic sphere action projection

Each fixed-length row projects from the product with the same diagonal
singular object. An outer bar operation is cartesian because the prefix
product acts by a bijection.
-/

open CategoryTheory CategoryTheory.Limits Simplicial Opposite StableAdams.AlgebraicPermutativeCategories
open StableAdams.ArithmeticFractureSquare.ClassicalAdams.RankOneFull
open StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.Bisimplicial StableAdams.GammaSpaceHomotopyTheory.StrictSequentialSpectrumModel StableAdams.GammaSpaceHomotopyTheory.SignedWordHammockDiagram.Sharp
open StableAdams.GammaSpaceHomotopyTheory.MappingComplexComponents StableAdams.GammaSpaceHomotopyTheory.StrongCotensorPrefixRefinement StableAdams.GammaSpaceHomotopyTheory.ProperModelDerivedPullback

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000

namespace StableAdams.ArithmeticFractureSquare.PointNerve
attribute [local instance] StableAdams.GammaSpaceHomotopyTheory.KanQuillen.modelCategory

open private labels diagSingRows from StableAdams.AlgebraicTopology.AdamsConjecture.AnalyticSphere.ActionBarRows

variable {X : SimplexCategoryᵒᵖ ⥤ TopCat.{0}}
variable {H : Type} [TopologicalSpace H] [Group H] [IsTopologicalGroup H]

private abbrev unitSimp : SimplexCategoryᵒᵖ ⥤ TopCat.{0} :=
  (Functor.const SimplexCategoryᵒᵖ).obj (TopCat.of PUnit)

private def labelRowTopIso (q : SimplexCategoryᵒᵖ) :
    analyticActionBarRow unitSimp H q ≅ labels H q :=
  NatIso.ofComponents (fun _ => TopCat.isoOfHomeo
    { toFun := Prod.snd
      invFun := fun g => (PUnit.unit, g)
      left_inv := fun _p => Prod.ext (Subsingleton.elim (α := PUnit) _ _) rfl
      right_inv := fun _ => rfl
      continuous_toFun := continuous_snd
      continuous_invFun := continuous_const.prodMk continuous_id })
    (fun _ => ConcreteCategory.hom_ext _ _ fun _ => rfl)

/-- A singular row is a product projection and hence sharp. -/
theorem analyticActionBarRowProj_sharp (A : TopSimpAct X H) (q : SimplexCategoryᵒᵖ) :
    IsSharp ((analyticActionBarBisProj A).app q) := by
  let e := diagSingProdIso X (labels H q)
  let d := diagSingRows.mapIso (labelRowTopIso (H := H) q)
  refine isSharp_of_iso (StableAdams.GammaSpaceHomotopyTheory.SegalSpectrification.isSharp_snd _ _) e.hom d.hom ?_
  exact NatTrans.ext (funext fun _ => ConcreteCategory.hom_ext _ _ fun _ => rfl)

private abbrev rowEval (s : SimplexCategoryᵒᵖ) (X : SimplexCategoryᵒᵖ ⥤ TopCat.{0})
    (q : SimplexCategoryᵒᵖ) :=
  ((analyticActionBarRow X H q).obj s).toSSetObjEquivSet s

private theorem rowMap_eval (A : TopSimpAct X H) {q r : SimplexCategoryᵒᵖ} (θ : q ⟶ r)
    (s : SimplexCategoryᵒᵖ) (σ : ((analyticActionBarBis A).obj q).obj s)
    (t : ↑(stdSimplex ℝ (Fin (s.unop.len + 1)))) :
    rowEval (H := H) s X r (((analyticActionBarBis A).map θ).app s σ) t =
      nerveOp (A.D.act s) θ.unop (rowEval (H := H) s X q σ t) := rfl

private theorem rowProj_eval (A : TopSimpAct X H) (q s : SimplexCategoryᵒᵖ)
    (σ : ((analyticActionBarBis A).obj q).obj s)
    (t : ↑(stdSimplex ℝ (Fin (s.unop.len + 1)))) :
    rowEval (H := H) s unitSimp q (((analyticActionBarBisProj A).app q).app s σ) t =
      (PUnit.unit, (rowEval (H := H) s X q σ t).2) := rfl


/-- Every outer operator gives a strict pullback because the action can be
undone using the inverse of the corresponding prefix product. -/
theorem analyticActionBarOuter_isPullback (A : TopSimpAct X H)
    {q r : SimplexCategoryᵒᵖ} (θ : q ⟶ r) :
    IsPullback ((analyticActionBarBis A).map θ) ((analyticActionBarBisProj A).app q)
      ((analyticActionBarBisProj A).app r) ((analyticActionBarBis (trivTopAct H)).map θ) := by
  let f := analyticActionBarBisProj A
  refine PointedSimplicialSetModel.isPullback_of_app (f.naturality θ) fun s => ?_
  refine (Types.isPullback_iff _ _ _ _).2 ⟨NatTrans.congr_app (f.naturality θ) s, ?_, ?_⟩
  · intro σ τ h
    apply (rowEval (H := H) s X q).injective
    apply ContinuousMap.ext
    intro t
    have h1 := congrArg (fun γ => rowEval (H := H) s X r γ t) h.1
    have h2 := congrArg (fun γ => rowEval (H := H) s unitSimp q γ t) h.2
    rw [rowMap_eval, rowMap_eval] at h1
    rw [rowProj_eval, rowProj_eval] at h2
    have hg := congrArg Prod.snd h2
    let u := rowEval (H := H) s X q σ t
    let v := rowEval (H := H) s X q τ t
    change u.2 = v.2 at hg
    have hc := congrArg Prod.fst h1
    change (A.D.act s).act u.1 (prefixProd u.2 (θ.unop.toOrderHom 0)) =
      (A.D.act s).act v.1 (prefixProd v.2 (θ.unop.toOrderHom 0)) at hc
    rw [← hg] at hc
    let a := A.D.act s
    let g := prefixProd u.2 (θ.unop.toOrderHom 0)
    have hx := congrArg (fun z => a.act z g⁻¹) hc
    change a.act (a.act u.1 g) g⁻¹ = a.act (a.act v.1 g) g⁻¹ at hx
    simp only [a.act_mul, mul_inv_cancel, a.act_one] at hx
    exact Prod.ext hx hg
  · intro σ τ h
    let v := rowEval (H := H) s X r σ
    let u := rowEval (H := H) s unitSimp q τ
    let g := ContinuousMap.snd.comp u
    let P : C(↑(stdSimplex ℝ (Fin (s.unop.len + 1))), H) :=
      ⟨fun t => prefixProd (g t) (θ.unop.toOrderHom 0),
        (continuous_prefixProd _).comp g.continuous⟩
    let w : C(↑(stdSimplex ℝ (Fin (s.unop.len + 1))), X.obj s × (Fin q.unop.len → H)) :=
      ⟨fun t => ((A.D.act s).act (v t).1 (P t)⁻¹, g t),
        ((A.cont s).comp
          ((continuous_fst.comp v.continuous).prodMk P.continuous.inv)).prodMk g.continuous⟩
    refine ⟨(rowEval (H := H) s X q).symm w, ?_, ?_⟩
    · apply (rowEval (H := H) s X r).injective
      apply ContinuousMap.ext
      intro t
      have e := congrArg (fun γ => rowEval (H := H) s unitSimp r γ t) h
      rw [rowProj_eval, rowMap_eval] at e
      rw [rowMap_eval, (rowEval (H := H) s X q).apply_symm_apply]
      apply Prod.ext
      · change (A.D.act s).act ((A.D.act s).act (v t).1 (P t)⁻¹) (P t) = (v t).1
        rw [(A.D.act s).act_mul, inv_mul_cancel, (A.D.act s).act_one]
      · exact (congrArg Prod.snd e).symm
    · apply (rowEval (H := H) s unitSimp q).injective
      apply ContinuousMap.ext
      intro t
      rw [rowProj_eval, (rowEval (H := H) s X q).apply_symm_apply]
      exact Prod.ext (Subsingleton.elim (α := PUnit) _ _) rfl

/-- The original analytic diagonal projection off the sphere coordinates is sharp. -/
theorem sharpAnalyticSphereBarProj (A : TopSimpAct X H) :
    IsSharp (diagSingMap (forgetCoord A).topDiagHom) := by
  have hs := (bisimplicial_sharp_diagonal_descent (analyticActionBarBisProj A)
    (analyticActionBarRowProj_sharp A) (fun _ _ θ =>
      isHomotopyCartesian_of_isPullback_of_isSharp
        (analyticActionBarOuter_isPullback A θ) (analyticActionBarRowProj_sharp A _))).1
  let e := analyticActionBarDiagonalIso A
  let b := analyticActionBarDiagonalIso (trivTopAct H)
  refine isSharp_of_iso hs e.inv b.inv ?_
  apply (cancel_mono b.hom).mp
  rw [Category.assoc, analyticActionBarDiagonalIso_proj A]
  simp only [e, b, Category.assoc, Iso.inv_hom_id_assoc, Iso.inv_hom_id, Category.comp_id]


private abbrev barVertexMap (H : Type) [TopologicalSpace H] [Group H] [IsTopologicalGroup H] :
    (Δ[0] : SSet.{0}) ⟶ diagSing (topDiag (trivTopAct H)) :=
  SSet.const (StableAdams.RankOneFiberDegree.analyticBarUnitVertex H)

private theorem analyticSphereBarIncl_comm (A : TopSimpAct X H) :
    diagSingMap (fibIncl A) ≫ diagSingMap (forgetCoord A).topDiagHom =
      SSet.stdSimplex.isTerminalObj₀.from (diagSing X) ≫ barVertexMap H := by
  rw [SSet.comp_const]
  exact ((diagSingRows.map_comp (fibIncl A) (forgetCoord A).topDiagHom).symm.trans
    ((congrArg diagSingRows.map (fibIncl_forget A)).trans
      (StableAdams.RankOneFiberDegree.diagSing_constBase H X)))

/-- The ordinary strict fibre over the identity strings is the same
diagonal singular sphere, with the literal insertion. -/
theorem analyticSphereBarIncl_isPullback (A : TopSimpAct X H) :
    IsPullback (diagSingMap (fibIncl A)) (SSet.stdSimplex.isTerminalObj₀.from (diagSing X))
      (diagSingMap (forgetCoord A).topDiagHom) (barVertexMap H) := by
  let j := diagSingMap (fibIncl A)
  let f := diagSingMap (forgetCoord A).topDiagHom
  let π := SSet.stdSimplex.isTerminalObj₀.from (diagSing X)
  let w := analyticSphereBarIncl_comm A
  refine PointedSimplicialSetModel.isPullback_of_app w fun s => ?_
  refine (Types.isPullback_iff _ _ _ _).2 ⟨NatTrans.congr_app w s, ?_, ?_⟩
  · intro σ τ h
    apply ((X.obj s).toSSetObjEquivSet s).injective
    apply ContinuousMap.ext
    intro t
    have e := congrArg (fun γ => ((topDiag A).obj s).toSSetObjEquivSet s γ t) h.1
    exact congrArg (fun p : X.obj s × (Fin s.unop.len → H) => p.1) e
  · intro σ τ h
    let v := ((topDiag A).obj s).toSSetObjEquivSet s σ
    let a := ((X.obj s).toSSetObjEquivSet s).symm (ContinuousMap.fst.comp v)
    have hπ : π.app s a = τ :=
      SSet.stdSimplex.objEquiv.injective (Subsingleton.elim _ _)
    refine ⟨a, ?_, hπ⟩
    have e : f.app s (j.app s a) = f.app s σ := calc
      f.app s (j.app s a) = (barVertexMap H).app s (π.app s a) :=
        ConcreteCategory.congr_hom (NatTrans.congr_app w s) a
      _ = (barVertexMap H).app s τ := congrArg (fun τ => (barVertexMap H).app s τ) hπ
      _ = f.app s σ := h.symm
    apply (((topDiag A).obj s).toSSetObjEquivSet s).injective
    apply ContinuousMap.ext
    intro t
    have hl := congrArg (fun γ => ((topDiag (trivTopAct H)).obj s).toSSetObjEquivSet s γ t) e
    change (PUnit.unit, fun _ : Fin s.unop.len => (1 : H)) = (PUnit.unit, (v t).2) at hl
    change (((X.obj s).toSSetObjEquivSet s) a t, fun _ => (1 : H)) = v t
    rw [Equiv.apply_symm_apply]
    exact Prod.ext rfl (congrArg (fun p : PUnit × (Fin s.unop.len → H) => p.2) hl)

/-- The identity-label sphere square is homotopy cartesian. -/
theorem analyticSphereBarIncl_homotopyCartesian (A : TopSimpAct X H) :
    IsHomotopyCartesian sSetFact (barVertexMap H) (diagSingMap (forgetCoord A).topDiagHom)
      (SSet.stdSimplex.isTerminalObj₀.from (diagSing X)) (diagSingMap (fibIncl A))
      (analyticSphereBarIncl_comm A).symm :=
  isHomotopyCartesian_of_isPullback_of_isSharp (analyticSphereBarIncl_isPullback A)
    (sharpAnalyticSphereBarProj A)

end StableAdams.ArithmeticFractureSquare.PointNerve
