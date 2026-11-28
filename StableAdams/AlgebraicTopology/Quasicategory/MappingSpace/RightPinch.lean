module

public import StableAdams.AlgebraicTopology.Quasicategory.MappingSpace.RightPinchSection
public import StableAdams.AlgebraicTopology.SimplicialNerve.MappingSpace.Naturality
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.Linter.HaveILetI
import StableAdams.AlgebraicTopology.ModelCategory.KanQuillen.ModelStructure
import StableAdams.AlgebraicTopology.ModelCategory.KanQuillen.TrivialFibrationLifting
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The right pinch of a quasicategory is a weak equivalence

`a ∘ s` is literally the right pinch: for a right-mapping simplex `σ`, `p H(σ, -)` is `σ` precomposed with
`(i, 0) ↦ i`, `(i, 1) ↦ n + 1`. With `a` a trivial fibration and `s` weak, the right pinch
`Map^R_D(x, y) → Map_D(x, y)` is a weak equivalence of Kan complexes.
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite Limits MorphismProperty
  HomotopicalAlgebra

namespace StableAdams.SectionedFibrationClassification

namespace RPinch

universe u

open SSet MappingSpace FunComplex PW StableAdams.GammaSpaceHomotopyTheory

variable {D : SSet.{u}} (x y : D _⦋0⦌)

lemma ord_pinch {m n : ℕ} (w : ⦋m⦌ ⟶ ⦋n⦌) (t : Fin (m + 1) →o Fin 2) :
    ini m ≫ rhoHom t ≫ ext w = SimplexCategory.Hom.mk ⟨fun i => pinchFun n (w.toOrderHom i) (t i),
      fun i i' h => pinchFun_mono n (w.toOrderHom.monotone h) (t.monotone h)⟩ := by
  ext i : 3
  change (ext w).toOrderHom ((rhoHom t).toOrderHom ((Fin.last _).succAbove i)) = pinchFun n (w.toOrderHom i) (t i)
  rw [Fin.succAbove_last, rhoHom_castSucc]
  unfold pinchFun
  rcases Fin.exists_fin_two.1 ⟨t i, rfl⟩ with e | e
  · rw [e, ite_eq_right (by decide), ite_eq_left rfl, ext_apply_castSucc]
  · rw [e, ite_eq_left rfl, ite_eq_right (by decide), ext_apply_last]

/-- **`a ∘ s` is the right pinch.** -/
theorem sMap_amap : sMap x y ≫ amap x y = rightPinch x y := by
  refine NatTrans.ext (funext fun U => ConcreteCategory.hom_ext _ _ fun σ => Subtype.ext ?_)
  obtain ⟨⟨n⟩⟩ := U
  ext V ⟨w, t⟩
  obtain ⟨⟨m⟩⟩ := V
  change D.map (ini m).op (D.map (rhoHom (stdSimplex.objEquiv t).toOrderHom).op
      (D.map (ext (stdSimplex.objEquiv w)).op σ.1)) =
    D.map (stdSimplex.objEquiv ((pinch n).app _ (w, t))).op σ.1
  rw [← Functor.map_comp_apply, ← Functor.map_comp_apply, ← op_comp, ← op_comp, Category.assoc,
    ord_pinch]
  rfl

/-- **The right pinch is natural** in maps of simplicial sets. -/
lemma rightPinch_natural {N N' : SSet.{u}} (q : N ⟶ N') (a b : N _⦋0⦌) :
    rightPinch a b ≫ CoherentMapRes.fmapPost q a b = CoherentMapRes.rmapPost q a b ≫ rightPinch (q.app _ a) (q.app _ b) := by
  refine NatTrans.ext (funext fun U => ConcreteCategory.hom_ext _ _ fun σ => Subtype.ext ?_)
  change (pinch U.unop.len ≫ SSet.yonedaEquiv.symm σ.1) ≫ q = pinch U.unop.len ≫ SSet.yonedaEquiv.symm (q.app _ σ.1)
  rw [Category.assoc, SSet.yonedaEquiv_symm_comp]

attribute [local instance] StableAdams.GammaSpaceHomotopyTheory.KanQuillen.modelCategory in
/-- **The right pinch is weak.** -/
theorem rightPinch_weq [Quasicategory D] : SSetW.IsWeakEquivalence (rightPinch x y) := by
  rw [← sMap_amap, ← KanQuillen.weakEquivalence_iff]
  haveI := (KanQuillen.weakEquivalence_iff _).2 (sMap_weq x y)
  haveI := (KanQuillen.weakEquivalence_iff _).2 (KQ.trivialFibration_of_rlp_mono _ (amap_rlp_mono x y)).2
  infer_instance

end RPinch

universe u

end StableAdams.SectionedFibrationClassification
