module

public import StableAdams.AlgebraicTopology.AdamsConjecture.SphereZigzag.MayComparison.Naturality
public import StableAdams.AlgebraicTopology.AdamsConjecture.SphereZigzag.RigidRealization.RowsPointedMaps
import StableAdams.AlgebraicTopology.AdamsConjecture.DiskModel.PointEvaluation.GeneratorMayObject
import StableAdams.AlgebraicTopology.AdamsConjecture.SphereZigzag.RigidRealization.Naturality
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Γ-naturality of the realized May object map

For a pointed map `d : m → n` and a grading `I`, the realized object map
`oIToMay : |O_I| → Ob 𝒜(𝐦)` of the realized permutative category intertwines the realized `F_d`
(`fdQ`, the realization of `Fd`) with May's reindexing along `ptLift d`:

* **`oIToMay_fdQ`**: `oIToMay (fdQ y) = reindexObj (ptLift d) 0 (oIToMay y)`, for every point `y` of `|O_I|`.

On a coend generator `[s, o, t]` both sides are pointwise realizations (`oIToMay_mk_eq`) of point-level May
objects, which agree by `Mpt_gamma`; the realization at `(s, t)` commutes with reindexing
(`pushObj_reindexObj`).
-/

open CategoryTheory StableAdams.SectionedFibrationClassification StableAdams.AlgebraicPermutativeCategories StableAdams.AlgebraicPermutativeCategories.GradedPermCat StableAdams.AlgebraicPermutativeCategories.BlockPres Opposite
  Topology StableAdams.ArithmeticFractureSquare.CompactTest StableAdams.ConnectiveComplexKTheory.AlgebraMay StableAdams.ConnectiveComplexKTheory.AlgebraMay.RealizedMay

noncomputable section

namespace StableAdams.ArithmeticFractureSquare.Coherent

variable {P : GradedPermCat (Over SpecC)} [∀ i s, LocallyCompactSpace (P.XP i s)] [∀ i s, T2Space (P.XP i s)]
  [∀ i, LocallyCompactSpace (P.GP i)] [∀ i, T2Space (P.GP i)] (B : BlockPres P) (hG : GroupConds P)
  {m n : ℕ} (I : Fin m → ℕ) (d : StableAdams.AlgebraicPermutativeCategories.PtMap m n)
  (hVm : ∀ (f : {t : Fin (m + 1) // t ≠ 0} → ℕ) (T : HigherSubsets m),
    ValueUnitInversion ((B.RR hG).G (gradeSum (extGrade f) T.1)))
  (hVn : ∀ (f : {t : Fin (n + 1) // t ≠ 0} → ℕ) (T : HigherSubsets n),
    ValueUnitInversion ((B.RR hG).G (gradeSum (extGrade f) T.1)))

/-- **The realized May object map intertwines `|F_d|` with May reindexing.** -/
theorem oIToMay_fdQ (y : OIQ P I) :
    (show MayObj (B.RR hG).toPermCat (Fin (n + 1)) 0 from B.oIToMay hG (imgGrading I d) hVn (fdQ I d y)) =
      MayObj.reindexObj (ptLift d) 0
        (show MayObj (B.RR hG).toPermCat (Fin (m + 1)) 0 from B.oIToMay hG I hVm y) := by
  induction y using StableAdams.ConnectiveComplexKTheory.TopReal.qk_induction with
  | h s o t =>
  change (show MayObj (B.RR hG).toPermCat (Fin (n + 1)) 0 from B.oIToMay hG (imgGrading I d) hVn
      (WithGeneratedByTopology.equiv.symm (StableAdams.SimplicialSpaceRealization.mk (Z := anSO (OIsimp P (imgGrading I d) Finset.univ)) s
        (ptFunctor.map (Fd P (op s) I d) o) t))) = _
  have ho : ptFunctor.map (Fd P (op s) I d) o = (ptE _).symm (ptE _ o ≫ Fd P (op s) I d) :=
    (ptE _).injective (by erw [ptFunctor_map_pt, Equiv.apply_symm_apply])
  rw [ho]
  refine (oIToMay_mk_eq B hG (imgGrading I d) s hVn _ t).trans ?_
  refine Eq.trans ?_ (congrArg (MayObj.reindexObj (ptLift d) 0) (oIToMay_mk_eq B hG I s hVm o t)).symm
  refine (congrArg ((ptRealGF B hG s t).F.mayMap (Fin (n + 1)) 0).obMap (Mpt_gamma I s d o)).trans ?_
  exact (ptRealGF B hG s t).F.pushObj_reindexObj (Fin (m + 1)) 0 (ptLift d) 0 _

end StableAdams.ArithmeticFractureSquare.Coherent
