module

public import StableAdams.AlgebraicTopology.Quasicategory.Equivalence.Defs
import Mathlib.Tactic.Lemma
import StableAdams.AlgebraicTopology.Quasicategory.Equivalence.HomotopyCategory

@[expose] public section

/-!
# The equivalence-arrow path factorization

For an actual map `f : X → Y` of quasicategories, `P_f = X ×_{Y, e₀} EqArr(Y)` (degreewise pullback)
with `r(x, u) = x`, `p(x, u) = e₁ u`, `i(x) = (x, 1_{f x})` and `H(x, u) = u`; then `r i = 1`,
`p i = f`, `e₀ H = f r`, `e₁ H = p`. A vertex is a vertex `x` with an actual equivalence edge
`u : f x → y`; no inverse is chosen.
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite Limits

namespace StableAdams.SectionedFibrationClassification

namespace QCat

universe u

open SSet FunComplex

variable {X Y : SSet.{u}} [X.Quasicategory] [Y.Quasicategory] (f : X ⟶ Y)

/-- **`P_f = X ×_{Y, e₀} EqArr(Y)`**, degreewise. -/
noncomputable def Pf : SSet.{u} where
  obj U := {z : X.obj U × (EqArr (X := Y) : SSet.{u}).obj U // f.app U z.1 = (eqArrEval (X := Y) 0).app U z.2}
  map θ := ↾fun z => ⟨(X.map θ z.1.1, (EqArr (X := Y) : SSet.{u}).map θ z.1.2), by
    rw [NatTrans.naturality_apply, z.2, ← NatTrans.naturality_apply]⟩
  map_id U := ConcreteCategory.hom_ext _ _ fun z => Subtype.ext (Prod.ext
    (Functor.map_id_apply X _ _) (Functor.map_id_apply _ _ _))
  map_comp θ θ' := ConcreteCategory.hom_ext _ _ fun z => Subtype.ext (Prod.ext
    (Functor.map_comp_apply X _ _ _) (Functor.map_comp_apply _ _ _ _))

/-- `r(x, u) = x`. -/
noncomputable def pr : Pf f ⟶ X where
  app _ := ↾fun z => z.1.1
  naturality _ _ _ := rfl

/-- `H(x, u) = u`. -/
noncomputable def pH : Pf f ⟶ (EqArr (X := Y) : SSet.{u}) where
  app _ := ↾fun z => z.1.2
  naturality _ _ _ := rfl

/-- `p(x, u) = e₁ u`. -/
noncomputable def pp : Pf f ⟶ Y := pH f ≫ eqArrEval 1

omit [X.Quasicategory] in
lemma δ1_σ0 {Z : SSet.{u}} (c : Z _⦋0⦌) : Z.δ 1 (Z.σ 0 c) = c := by
  change Z.map (SimplexCategory.δ 1).op (Z.map (SimplexCategory.σ 0).op c) = c
  rw [← Functor.map_comp_apply, ← op_comp,
    show (SimplexCategory.δ 1 ≫ SimplexCategory.σ 0 : ⦋0⦌ ⟶ ⦋0⦌) = 𝟙 _ from by
      ext t : 3; exact Subsingleton.elim (α := Fin 1) _ _, op_id, Functor.map_id_apply]

omit [X.Quasicategory] in
lemma δ0_σ0 {Z : SSet.{u}} (c : Z _⦋0⦌) : Z.δ 0 (Z.σ 0 c) = c := by
  change Z.map (SimplexCategory.δ 0).op (Z.map (SimplexCategory.σ 0).op c) = c
  rw [← Functor.map_comp_apply, ← op_comp,
    show (SimplexCategory.δ 0 ≫ SimplexCategory.σ 0 : ⦋0⦌ ⟶ ⦋0⦌) = 𝟙 _ from by
      ext t : 3; exact Subsingleton.elim (α := Fin 1) _ _, op_id, Functor.map_id_apply]

omit [X.Quasicategory] in
/-- **Degenerate edges are equivalence edges.** -/
lemma isEquivEdge_of_degenerate {a b : Y _⦋0⦌} (e : Y.Edge a b) (c : Y _⦋0⦌) (h : e.edge = Y.σ 0 c) :
    IsEquivEdge e := by
  have ha : a = c := by rw [← e.src_eq, h, δ1_σ0]
  have hb : b = c := by rw [← e.tgt_eq, h, δ0_σ0]
  subst ha hb
  have he : e = SSet.Edge.id _ := SSet.Edge.ext (by rw [h]; rfl)
  subst he
  exact ⟨⟨𝟙 _, by rw [cls_id, Category.id_comp], by rw [cls_id, Category.id_comp]⟩⟩

omit [X.Quasicategory] in
lemma vertexEdgeSimplex_constPath (y₀ : Y _⦋0⦌) : vertexEdgeSimplex (constPath y₀) = Y.σ 0 y₀ := by
  unfold vertexEdgeSimplex constPath
  rw [← Category.assoc, edgeSec, lift_snd,
    ProductCone.toPt_ext (ProductCone.toPt _) (stdSimplex.map (SimplexCategory.σ (0 : Fin 1))),
    ← SSet.yonedaEquiv_naturality, Equiv.apply_symm_apply]
  rfl

omit [X.Quasicategory] in
/-- The vertices of a constant path are identity edges, hence equivalence edges. -/
lemma constPath_mem {U : SimplexCategoryᵒᵖ} (y : Y.obj U) :
    (constPath y : (pathObj Y).obj U) ∈ (EqArr (X := Y)).obj U := by
  intro k
  refine isEquivEdge_of_degenerate _ (Y.map (SimplexCategory.const ⦋0⦌ U.unop k).op y) ?_
  change vertexEdgeSimplex ((pathObj Y).map (SimplexCategory.const ⦋0⦌ U.unop k).op (constPath y)) = _
  rw [constPath_natural, vertexEdgeSimplex_constPath]

/-- `i(x) = (x, 1_{f x})`. -/
noncomputable def pi : X ⟶ Pf f where
  app U := ↾fun x => ⟨(x, ⟨constPath (f.app U x), constPath_mem _⟩), (eval_constPath 0 _).symm⟩
  naturality U V θ := ConcreteCategory.hom_ext _ _ fun x => by
    apply Subtype.ext
    apply Prod.ext
    · rfl
    · apply Subtype.ext
      change constPath (f.app V (X.map θ x)) = (pathObj Y).map θ (constPath (f.app U x))
      rw [constPath_natural, NatTrans.naturality_apply]

/-- **The factorization identities**: `r i = 1`, `p i = f`, `e₀ H = f r`, `e₁ H = p`. -/
theorem identities : pi f ≫ pr f = 𝟙 X ∧ pi f ≫ pp f = f ∧ pH f ≫ eqArrEval 0 = pr f ≫ f ∧
    pH f ≫ eqArrEval 1 = pp f := by
  refine ⟨NatTrans.ext (funext fun U => ConcreteCategory.hom_ext _ _ fun x => rfl), ?_, ?_,
    NatTrans.ext (funext fun U => ConcreteCategory.hom_ext _ _ fun x => rfl)⟩
  · exact NatTrans.ext (funext fun U => ConcreteCategory.hom_ext _ _ fun x => eval_constPath 1 _)
  · exact NatTrans.ext (funext fun U => ConcreteCategory.hom_ext _ _ fun z => z.2.symm)

end QCat

end StableAdams.SectionedFibrationClassification
