module

public import StableAdams.AlgebraicTopology.SimplicialSet.KanComplex.LoopSpace.ConstantLoop
public import StableAdams.AlgebraicTopology.SimplicialSet.Realization.LoopSpace.KanLoopEvaluation
public import StableAdams.AlgebraicTopology.SimplicialSet.Pointed.ModelCategory
import all StableAdams.AlgebraicTopology.SimplicialSet.KanComplex.LoopSpace.ConstantLoop
public import StableAdams.AlgebraicTopology.Quasicategory.MappingSpace.ParameterFamily
import Batteries.Tactic.OpenPrivate
import Std.Internal.Order.Automation

@[expose] public section

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite SSet
open StableAdams.SectionedFibrationClassification StableAdams.SectionedFibrationClassification.MappingSpace StableAdams.SectionedFibrationClassification.CylinderEndpointInclusion StableAdams.SectionedFibrationClassification.MappingSpaceParameterFamily
open StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.CircleQuotient
open StableAdams.GammaSpaceHomotopyTheory.PtSSet StableAdams.GammaSpaceHomotopyTheory.PointedSimplicialSetModel.PointedModel

noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace StableAdams.PLocalStableAdamsConjecture.CoherentEndBar

open private fmUncurry_of from StableAdams.AlgebraicTopology.SimplicialSet.KanComplex.LoopSpace.ConstantLoop

universe u

variable {X : SSet.{u}} (x : X _⦋0⦌)

private abbrev based := StableAdams.GammaSpaceHomotopyTheory.PointedSimplicialSetModel.PointedModel.ofSSet X x
private abbrev circleLoops := PtSSet.toSSet.obj (PtSSet.loop (based x))

private def intervalSection {U : SimplexCategoryᵒᵖ} (b : (PtSSet.toSSet.obj ptCircle.{u}).obj U) :
    (Δ[1] : SSet.{u}).obj U :=
  ofMono (Circle.uncut b.down)

private theorem toMono_ofMono {U : SimplexCategoryᵒᵖ}
    (b : Fin (U.unop.len + 1) →o Fin 2) :
    toMono (ofMono (K := U) b : (Δ[1] : SSet.{u}).obj U) = b := by
  unfold toMono ofMono
  rw [Equiv.apply_symm_apply]
  rfl

private theorem intervalSection_quot {U : SimplexCategoryᵒᵖ}
    (b : (PtSSet.toSSet.obj ptCircle.{u}).obj U) :
    CircleQuotient.quot.{u}.app U (intervalSection b) = b := by
  change (⟨Circle.act (toMono (ofMono.{u} (Circle.uncut b.down))) 1⟩ : ULift _) = b
  rw [toMono_ofMono, Circle.act_uncut]
  rfl

private abbrev intervalVertex (i : Fin 2) : (Δ[1] : SSet.{u}) _⦋0⦌ :=
  stdSimplex.obj₀Equiv.symm i

private theorem intervalConst_value {A : SSet.{u}} (i : Fin 2)
    {U : SimplexCategoryᵒᵖ} (a : A.obj U) (j : Fin (U.unop.len + 1)) :
    toMono ((SSet.const (intervalVertex i) : A ⟶ (Δ[1] : SSet.{u})).app U a) j = i := rfl

private theorem endpoint_value {M U : SimplexCategoryᵒᵖ} (f : (FMap x x).obj M)
    (a : (stdSimplex.obj M.unop : SSet.{u}).obj U) (i : Fin 2) :
    f.1.app U (a, (SSet.const (intervalVertex i)).app U a) = X.map (StableAdams.GammaSpaceHomotopyTheory.PointedSimplicialSetModel.PointedModel.toZero U) x := by
  have e : ιv (stdSimplex.obj M.unop : SSet.{u}) i ≫ f.1 = SSet.const x := by
    fin_cases i
    · rw [← endIncl_eq]
      exact f.2.1
    · rw [← endIncl_eq]
      exact f.2.2
  exact ConcreteCategory.congr_hom (NatTrans.congr_app e U) a

private theorem circle_value {M U : SimplexCategoryᵒᵖ} (f : (FMap x x).obj M)
    (a : (stdSimplex.obj M.unop : SSet.{u}).obj U) (b : (Δ[1] : SSet.{u}).obj U) :
    f.1.app U (a, intervalSection (CircleQuotient.quot.{u}.app U b)) = f.1.app U (a, b) := by
  by_cases h : ∃ t, toMono b t ≠ 0
  · change f.1.app U (a, ofMono (Circle.uncut (Circle.act (toMono b) 1))) = _
    rw [Circle.uncut_act _ h, ofMono_toMono]
  · push Not at h
    have h₀ : b = (SSet.const (intervalVertex 0) : (stdSimplex.obj M.unop : SSet.{u}) ⟶ Δ[1]).app U a := by
      apply stdSimplex.objEquiv.injective
      ext j : 3
      exact (h j).trans (intervalConst_value 0 a j).symm
    have h₁ : ofMono (Circle.uncut (0 : Fin (U.unop.len + 1))) =
        (SSet.const (intervalVertex 1) : (stdSimplex.obj M.unop : SSet.{u}) ⟶ Δ[1]).app U a := by
      apply stdSimplex.objEquiv.injective
      ext j : 3
      rw [show (stdSimplex.objEquiv (ofMono (Circle.uncut (0 : Fin (U.unop.len + 1))))).toOrderHom j =
          Circle.uncut (0 : Fin (U.unop.len + 1)) j from DFunLike.congr_fun (toMono_ofMono _) j,
        intervalConst_value]
      simp [Circle.uncut]
    change f.1.app U (a, ofMono (Circle.uncut (Circle.act (toMono b) 1))) = _
    rw [Circle.act_eq_zero_of_forall h, h₁, h₀, endpoint_value, endpoint_value]

private def circleFamily {M : SimplexCategoryᵒᵖ} (f : (FMap x x).obj M) :
    PtSSet.MapFam ptCircle (based x) M.unop where
  app U a := ⟨fun b => f.1.app U (stdSimplex.objEquiv.symm a, intervalSection b), by
    let s : (stdSimplex.obj M.unop : SSet.{u}).obj U := stdSimplex.objEquiv.symm a
    let b := (SSet.const (intervalVertex 0) : (stdSimplex.obj M.unop : SSet.{u}) ⟶ Δ[1]).app U s
    have hb : CircleQuotient.quot.{u}.app U b = (ptCircle.obj U).point :=
      quot_eq_of_const _ fun i j => (intervalConst_value 0 s i).trans (intervalConst_value 0 s j).symm
    change f.1.app U (s, intervalSection (ptCircle.obj U).point) = _
    rw [← hb, circle_value]
    exact endpoint_value x f s 0⟩
  nat {U V} θ a b := by
    let s : (stdSimplex.obj M.unop : SSet.{u}).obj U := stdSimplex.objEquiv.symm a
    let t := intervalSection b
    have e := NatTrans.naturality_apply CircleQuotient.quot.{u} θ t
    change CircleQuotient.quot.{u}.app V ((Δ[1] : SSet.{u}).map θ t) =
      (PtSSet.toSSet.obj ptCircle.{u}).map θ (CircleQuotient.quot.{u}.app U (intervalSection b)) at e
    rw [intervalSection_quot] at e
    change f.1.app V ((stdSimplex.obj M.unop : SSet.{u}).map θ s,
      intervalSection ((PtSSet.toSSet.obj ptCircle.{u}).map θ b)) =
      X.map θ (f.1.app U (s, t))
    rw [← e, circle_value]
    exact NatTrans.naturality_apply f.1 θ ((s, t) : ((stdSimplex.obj M.unop : SSet.{u}) ⊗ Δ[1]).obj U)

private def toCircle : FMap x x ⟶ circleLoops x where
  app _ := TypeCat.ofHom (circleFamily x)
  naturality U V θ := ConcreteCategory.hom_ext _ _ fun f => by
    apply PtSSet.MapFam.ext
    funext W a
    apply Pointed.Hom.ext
    funext b
    rfl

private def circleEval : (circleLoops x : SSet.{u}) ⊗ Δ[1] ⟶ X :=
  TwoSidedNerveBarComparison.evalSimplicial (based x) ≫ (StableAdams.GammaSpaceHomotopyTheory.PointedSimplicialSetModel.PointedModel.ofSSetIso X x).hom

private theorem circleEval_ends (i : Fin 2) : ιv (circleLoops x) i ≫ circleEval x = SSet.const x := by
  refine NatTrans.ext (funext fun U => ConcreteCategory.hom_ext _ _ fun φ => ?_)
  change (φ.app U (𝟙 _)).toFun
    (CircleQuotient.quot.{u}.app U ((SSet.const (intervalVertex i) : circleLoops x ⟶ Δ[1]).app U φ)) =
      X.map (StableAdams.GammaSpaceHomotopyTheory.PointedSimplicialSetModel.PointedModel.toZero U) x
  rw [quot_eq_of_const _ (fun a b =>
    (intervalConst_value i φ a).trans (intervalConst_value i φ b).symm)]
  exact (φ.app U (𝟙 _)).map_point

private theorem circleFrom_app {M : SimplexCategoryᵒᵖ} (φ : (circleLoops x).obj M)
    {U : SimplexCategoryᵒᵖ} (a : (stdSimplex.obj M.unop : SSet.{u}).obj U)
    (b : (Δ[1] : SSet.{u}).obj U) :
    ((fmOf (circleEval x) (circleEval_ends x 0) (circleEval_ends x 1)).app M φ).1.app U (a, b) =
      (φ.app U (stdSimplex.objEquiv a)).toFun (CircleQuotient.quot.{u}.app U b) := by
  rw [fmOf_app_val]
  change (((SSet.yonedaEquiv.symm φ).app U a).app U (𝟙 _)).toFun (CircleQuotient.quot.{u}.app U b) = _
  rw [SSet.yonedaEquiv_symm_app]
  change (φ.app U (𝟙 _ ≫ stdSimplex.objEquiv a)).toFun _ = _
  rw [Category.id_comp]

/-- The actual full mapping fibre at one vertex is the based mapping
object of the simplicial circle, using the two original interval endpoints. -/
def fmapLoopCircleIso : FMap x x ≅ circleLoops x where
  hom := toCircle x
  inv := fmOf (circleEval x) (circleEval_ends x 0) (circleEval_ends x 1)
  hom_inv_id := NatTrans.ext (funext fun M => ConcreteCategory.hom_ext _ _ fun f => Subtype.ext (by
    refine NatTrans.ext (funext fun U => ConcreteCategory.hom_ext _ _ fun ⟨a,b⟩ => ?_)
    change ((fmOf (circleEval x) (circleEval_ends x 0) (circleEval_ends x 1)).app M
      (circleFamily x f)).1.app U (a,b) = f.1.app U (a,b)
    rw [circleFrom_app]
    change f.1.app U (stdSimplex.objEquiv.symm (stdSimplex.objEquiv a),
      intervalSection (CircleQuotient.quot.{u}.app U b)) = _
    rw [Equiv.symm_apply_apply, circle_value]))
  inv_hom_id := NatTrans.ext (funext fun M => ConcreteCategory.hom_ext _ _ fun φ => by
    apply PtSSet.MapFam.ext
    funext U a
    apply Pointed.Hom.ext
    funext b
    change ((fmOf (circleEval x) (circleEval_ends x 0) (circleEval_ends x 1)).app M φ).1.app U
      (stdSimplex.objEquiv.symm a, intervalSection b) = _
    rw [circleFrom_app, Equiv.apply_symm_apply, intervalSection_quot]
    rfl)

theorem fmapLoopCircleIso_mark :
    (fmapLoopCircleIso x).hom.app (op ⦋0⦌) (fmapLoopMark x) =
      ((PtSSet.loop (based x)).obj (op ⦋0⦌)).point := by
  apply PtSSet.MapFam.ext
  funext U a
  apply Pointed.Hom.ext
  funext b
  rfl

/-- After the chart, the literal evaluation cylinder is the original full
mapping-space cylinder. -/
theorem fmapLoopCircleIso_eval :
    ((fmapLoopCircleIso x).hom ▷ Δ[1]) ≫ TwoSidedNerveBarComparison.evalSimplicial (based x) ≫
      (StableAdams.GammaSpaceHomotopyTheory.PointedSimplicialSetModel.PointedModel.ofSSetIso X x).hom = fmUncurry (𝟙 (FMap x x)) := by
  have e := fmOf_comp (fmapLoopCircleIso x).hom (circleEval x) (circleEval_ends x 0) (circleEval_ends x 1)
  change (fmapLoopCircleIso x).hom ≫ (fmapLoopCircleIso x).inv = _ at e
  rw [Iso.hom_inv_id] at e
  exact (congrArg fmUncurry e).trans (fmUncurry_of x _ _ _) |>.symm

end StableAdams.PLocalStableAdamsConjecture.CoherentEndBar
