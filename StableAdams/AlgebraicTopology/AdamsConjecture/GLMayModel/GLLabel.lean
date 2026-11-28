module

public import StableAdams.AlgebraicTopology.AdamsConjecture.GLMayModel.MayLabel
public import StableAdams.AlgebraicTopology.AdamsConjecture.GLMayModel.LabelBlockSum
public import StableAdams.AlgebraicTopology.AdamsConjecture.DiskModel.TopologicalSection.GammaNaturality
import StableAdams.AlgebraicTopology.AdamsConjecture.DiskModel.SegalProjection.DiskGLCoordinate
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The actual `(D, GL)` May labels at a fibre with at least two points, in `GL`

For the realized pointed May functor `fdJ I d U` of the `(D, GL)` system (`realFdS` wrapper) and a target
slot `v` with `|d⁻¹{v}| ≥ 2`:

* `ptE_symm_mul`, `ptE_symm_inv`: points of analytic groups multiply through `ptE`;
* **`glG_fdD_big`**: the `v`-th `GL` label of `fdJ(y, g)` under `glG` is the conjugate
  `glG(c_A(y))⁻¹ · blockL(glG g_u) · glG(c_A(y · g))` of the ordered block sum of the fibre labels by the
  realized source and target comparison coordinates, cast along `lr_sl` (general-fibre counterpart of singleton `glG_fdD`).
-/

open CategoryTheory Opposite AlgebraicGeometry StableAdams.AlgebraicPermutativeCategories GradedPermCat StableAdams.ConnectiveComplexKTheory StableAdams.PolarDeformationRetraction StableAdams.GammaSpaceHomotopyTheory
  StableAdams.SectionedFibrationClassification StableAdams.ConnectiveComplexKTheory.AlgebraMay StableAdams.ConnectiveComplexKTheory.AlgebraMay.RealizedMay StableAdams.ConnectiveComplexKTheory.GammaBar
  StableAdams.ArithmeticFractureSquare.DiskSphere StableAdams.ArithmeticFractureSquare.FdCoord CartesianMonoidalCategory MonObj StableAdams.AlgebraicPermutativeCategories.BlockPres

open scoped MonoidalCategory

noncomputable section

namespace StableAdams.SectionedFibrationClassification.FracQ

variable {Y : Over SpecC} [GrpObj Y]

theorem ptE_symm_mul (a b : 𝟙_ (Over SpecC) ⟶ Y) : (ptE Y).symm (a * b) = (ptE Y).symm a * (ptE Y).symm b := by
  apply (ptE Y).injective
  rw [Equiv.apply_symm_apply, ptHomEquiv_mul, Equiv.apply_symm_apply, Equiv.apply_symm_apply]

theorem ptE_symm_inv (a : 𝟙_ (Over SpecC) ⟶ Y) : (ptE Y).symm a⁻¹ = ((ptE Y).symm a)⁻¹ := by
  refine eq_inv_of_mul_eq_one_left ?_
  rw [← ptE_symm_mul, inv_mul_cancel]
  apply (ptE Y).injective
  rw [Equiv.apply_symm_apply, ptHomEquiv_one]

theorem glG_ptE_cast {a b : ℕ} (e : a = b) (X : 𝟙_ (Over SpecC) ⟶ PDGL.G a) :
    glG b ((ptE _).symm (X ≫ eqToHom (congrArg PDGL.G e))) = castMU e (glG a ((ptE _).symm X)) := by
  subst e; simp; rfl

variable {m n : ℕ} (I : Fin m → ℕ) (d : PtMap m n) (U : Finset (Fin m))

set_option maxHeartbeats 4000000 in
/-- **The actual `(D, GL)` May label at a fibre with at least two points.** -/
theorem glG_fdD_big (q : (realActS dglBlock dglGroupConds I (fun _ _ => realizedDGL_vui _)
      StableAdams.ConnectiveComplexKTheory.AlgebraMay.RealizedPointed.realizedDGL_pointedLabels (up U)
      (StableAdams.ConnectiveComplexKTheory.AlgebraMay.RealizedReset.whY_realizedDGL m _)
      (StableAdams.ConnectiveComplexKTheory.AlgebraMay.RealizedReset.whM_realizedDGL m _)).actionCat.Mor)
    (v : Fin n) (hA : 2 ≤ (d.pre {v}).card) :
    glG (imgGrading I d v) ((show ∀ s, PD.G (gradeOf (imgGrading I d) s) from
      (show _ × _ from (show _ × MJ dglBlock dglGroupConds (imgGrading I d) from
        (StableAdams.ArithmeticFractureSquare.ModP.Et.fdJ I d U).morMap q).2).1) (slotEquiv n v)) =
      castMU (lr_sl I (d.pre {v}))
        ((glG _ (ccA I dglBlock dglGroupConds
            (show OIS0 dglBlock dglGroupConds I (up U) from
              (show OIQS dglBlock dglGroupConds I (up U) × MJ dglBlock dglGroupConds I from q).1).1
            ⟨d.pre {v}, hA⟩))⁻¹ *
          blockL I (fun u => glG (I u) ((kiPt I ((ptLabHomeo dglBlock dglGroupConds I).symm
            (show OIQS dglBlock dglGroupConds I (up U) × MJ dglBlock dglGroupConds I from q).2)).1 u))
            (sl (d.pre {v})) *
          glG _ (ccA I dglBlock dglGroupConds (actQ dglBlock dglGroupConds
            (show OIS0 dglBlock dglGroupConds I (up U) from
              (show OIQS dglBlock dglGroupConds I (up U) × MJ dglBlock dglGroupConds I from q).1).1
            (kiPt I ((ptLabHomeo dglBlock dglGroupConds I).symm
              (show OIQS dglBlock dglGroupConds I (up U) × MJ dglBlock dglGroupConds I from q).2)))
            ⟨d.pre {v}, hA⟩)) := by
  set y := (show OIQS dglBlock dglGroupConds I (up U) × MJ dglBlock dglGroupConds I from q).1
  set g := (show OIQS dglBlock dglGroupConds I (up U) × MJ dglBlock dglGroupConds I from q).2
  have h0a : (show _ × MJ dglBlock dglGroupConds (imgGrading I d) from (StableAdams.ArithmeticFractureSquare.ModP.Et.fdJ I d U).morMap q).2 =
      ptLabHomeo dglBlock dglGroupConds (imgGrading I d) (hdQ dglBlock I d
        (show OIS0 dglBlock dglGroupConds I (up U) from y).1 ((ptLabHomeo dglBlock dglGroupConds I).symm g)) :=
    hdS_eq dglBlock dglGroupConds I d y g
  rw [h0a, ptLab_fst_slot,
    kiPt_hdQ_big I d dglBlock dglGroupConds (fun _ _ => realizedDGL_vui _) _ _ v hA]
  refine (glG_ptE_cast (b := imgGrading I d v) (lr_sl I (d.pre {v})) _).trans ?_
  congr 1
  rw [ptE_symm_mul, ptE_symm_mul, ptE_symm_inv, map_mul (glG _), map_mul (glG _), map_inv (glG _),
    Equiv.symm_apply_apply, Equiv.symm_apply_apply, glG_rkG]

end StableAdams.SectionedFibrationClassification.FracQ
