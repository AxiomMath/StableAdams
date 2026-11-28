module

public import StableAdams.AlgebraicTopology.AdamsConjecture.SphereZigzag.RigidRealization.Rows
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Faces and degeneracies of the realized rows of `rigN`

* `rowMap_app`, `rigRowMap_app`: the nerve-direction operators of the rows are `nerveMap`.
* `insRow_natural`: insertion of rows commutes with every nerve operator (`nerveFun_nerveMap`).
* **`rigidRow_nerveMap`**, `rigidRowReal_nerveMap`: on every point of the realized rigid rows, the nerve operators
  are `(y, g) ↦ (y · ℓ(P_{α 0}), (P_{α k}⁻¹ P_{α(k+1)})_k)` for the realized action `realNerveAct`. This covers all
  faces and degeneracies, with successive sources.
-/

noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory StableAdams.AlgebraicPermutativeCategories
  StableAdams.AlgebraicPermutativeCategories.GradedPermCat StableAdams.AlgebraicPermutativeCategories.BlockPres Topology StableAdams.ArithmeticFractureSquare.CompactTest StableAdams.SectionedFibrationClassification
  StableAdams.SectionedFibrationClassification.GradedTPC StableAdams.ConnectiveComplexKTheory.Graded

namespace StableAdams.ConnectiveComplexKTheory.AlgebraMay.RealizedMay

variable {P : GradedPermCat (Over SpecC)} (B : BlockPres P) (hG : GroupConds P) {n : ℕ} (I : Fin n → ℕ)
  [∀ i s, LocallyCompactSpace (P.XP i s)] [∀ i s, T2Space (P.XP i s)]
  [∀ i, LocallyCompactSpace (P.GP i)] [∀ i, T2Space (P.GP i)]
  (hpb : P.BasepointFixed) (R : Finset (Fin n))

variable (P) in
/-- The nerve-direction operator on rigid rows. -/
abbrev rigRowMap {q r : ℕ} (α : SimplexCategory.mk q ⟶ SimplexCategory.mk r) : rigRow P I R r ⟶ rigRow P I R q :=
  (actionBisimplicial (actSimp P I R)).flip.map α.op

omit [∀ i s, LocallyCompactSpace (P.XP i s)] [∀ i s, T2Space (P.XP i s)]
  [∀ i, LocallyCompactSpace (P.GP i)] [∀ i, T2Space (P.GP i)] in
theorem rowMap_app {q r : ℕ} (α : SimplexCategory.mk q ⟶ SimplexCategory.mk r) (s : SimplexCategoryᵒᵖ) :
    (rowMap P I α).app s = StableAdams.AlgebraicPermutativeCategories.nerveMap (P.actIS I s Finset.univ) α := by
  rw [Functor.flip_map_app]; rfl

omit [∀ i s, LocallyCompactSpace (P.XP i s)] [∀ i s, T2Space (P.XP i s)]
  [∀ i, LocallyCompactSpace (P.GP i)] [∀ i, T2Space (P.GP i)] in
theorem rigRowMap_app {q r : ℕ} (α : SimplexCategory.mk q ⟶ SimplexCategory.mk r) (s : SimplexCategoryᵒᵖ) :
    (rigRowMap P I R α).app s = StableAdams.AlgebraicPermutativeCategories.nerveMap (P.actIS I s R) α := by
  rw [Functor.flip_map_app]; rfl

omit [∀ i s, LocallyCompactSpace (P.XP i s)] [∀ i s, T2Space (P.XP i s)]
  [∀ i, LocallyCompactSpace (P.GP i)] [∀ i, T2Space (P.GP i)] in
/-- Insertion of rows commutes with the nerve operators (`nerveFun_nerveMap`). -/
theorem insRow_natural {q r : ℕ} (α : SimplexCategory.mk q ⟶ SimplexCategory.mk r) :
    insRow P I hpb R r ≫ rowMap P I α = rigRowMap P I R α ≫ insRow P I hpb R q := by
  refine NatTrans.ext (funext fun s => ?_)
  rw [NatTrans.comp_app, NatTrans.comp_app, rowMap_app, rigRowMap_app]
  exact (insCoord P I hpb s R Finset.univ).nerveFun_nerveMap α

variable (hV : ∀ (f : {t : Fin (n + 1) // t ≠ 0} → ℕ) (T : HigherSubsets n),
    ValueUnitInversion ((B.RR hG).G (gradeSum (extGrade f) T.1)))

include hV in
/-- **Faces and degeneracies of the realized rigid rows**: under the insertion, the realized rigid rows carry
the realized nerve operators of the `K_I(ℂ)`-action, with successive source states. -/
theorem rigidRow_nerveMap {q r : ℕ} (α : SimplexCategory.mk q ⟶ SimplexCategory.mk r)
    (z : StableAdams.SimplicialSpaceRealization.Qk (anSO (rigRow P I R r))) :
    rowReal B I q (rowInsQ I hpb R q (StableAdams.SimplicialSpaceRealization.kmap (Functor.whiskerRight (rigRowMap P I R α) ptFunctor) z)) =
      nerveOp (realNerveAct B hG I hV) α (rowReal B I r (rowInsQ I hpb R r z)) := by
  have e : rowInsQ I hpb R q (StableAdams.SimplicialSpaceRealization.kmap (Functor.whiskerRight (rigRowMap P I R α) ptFunctor) z) =
      StableAdams.SimplicialSpaceRealization.kmap (Functor.whiskerRight (rowMap P I α) ptFunctor) (rowInsQ I hpb R r z) := by
    obtain ⟨s, p, t, hz⟩ := StableAdams.SimplicialSpaceRealization.mk_surjective (WithGeneratedByTopology.equiv z)
    have hz' : z = WithGeneratedByTopology.equiv.symm (StableAdams.SimplicialSpaceRealization.mk s p t) := by rw [hz]; rfl
    subst hz'
    change WithGeneratedByTopology.equiv.symm (StableAdams.SimplicialSpaceRealization.mk (Z := anSO (rowSimp P I q)) s
        (ptFunctor.map ((insRow P I hpb R q).app (Opposite.op s)) (ptFunctor.map ((rigRowMap P I R α).app (Opposite.op s)) p)) t) =
      WithGeneratedByTopology.equiv.symm (StableAdams.SimplicialSpaceRealization.mk (Z := anSO (rowSimp P I q)) s
        (ptFunctor.map ((rowMap P I α).app (Opposite.op s)) (ptFunctor.map ((insRow P I hpb R r).app (Opposite.op s)) p)) t)
    congr 2
    have := congrArg (fun φ => ptFunctor.map (NatTrans.app φ (Opposite.op s)) p) (insRow_natural I hpb R α)
    simp only [NatTrans.comp_app, Functor.map_comp] at this
    exact this.symm
  rw [e, rowReal_nerveMap B hG I hV]

include hV in
/-- The same in the coordinates of `rigidRowReal`: underlying points and labels of the realized rigid rows carry the
realized nerve operators. -/
theorem rigidRowReal_nerveMap {q r : ℕ} (α : SimplexCategory.mk q ⟶ SimplexCategory.mk r)
    (z : StableAdams.SimplicialSpaceRealization.Qk (anSO (rigRow P I R r))) :
    ((show OIS0 B hG I (up R) from (rigidRowReal B hG I hpb R q
        (StableAdams.SimplicialSpaceRealization.kmap (Functor.whiskerRight (rigRowMap P I R α) ptFunctor) z)).1).1,
      (rigidRowReal B hG I hpb R q (StableAdams.SimplicialSpaceRealization.kmap (Functor.whiskerRight (rigRowMap P I R α) ptFunctor) z)).2) =
      nerveOp (realNerveAct B hG I hV) α
        ((show OIS0 B hG I (up R) from (rigidRowReal B hG I hpb R r z).1).1, (rigidRowReal B hG I hpb R r z).2) :=
  rigidRow_nerveMap B hG I hpb R hV α z

end StableAdams.ConnectiveComplexKTheory.AlgebraMay.RealizedMay
