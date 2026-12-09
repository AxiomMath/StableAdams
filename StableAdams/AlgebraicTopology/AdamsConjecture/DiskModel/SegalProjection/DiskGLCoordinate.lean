module

public import StableAdams.AlgebraicTopology.AdamsConjecture.DiskModel.SegalProjection.MayLabel
public import StableAdams.AlgebraicTopology.AdamsConjecture.DiskModel.TopologicalSection.GammaNaturality
public import StableAdams.AlgebraicTopology.AdamsConjecture.DiskModel.ActionBar.GLHigherLabels
import StableAdams.AlgebraicTopology.AdamsConjecture.DiskModel.SegalProjection.RealizedCoordinate
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory Opposite AlgebraicGeometry StableAdams.AlgebraicPermutativeCategories GradedPermCat StableAdams.ConnectiveComplexKTheory StableAdams.PolarDeformationRetraction StableAdams.GammaSpaceHomotopyTheory StableAdams.SectionedFibrationClassification
open StableAdams.ConnectiveComplexKTheory.AlgebraMay StableAdams.ConnectiveComplexKTheory.AlgebraMay.RealizedMay StableAdams.ConnectiveComplexKTheory.GammaBar
  StableAdams.ConnectiveComplexKTheory.Graded StableAdams.ArithmeticFractureSquare.DiskSphere StableAdams.AlgebraicPermutativeCategories.BlockPres StableAdams.SectionedFibrationClassification.RigidSubset

/-!
# The D-side realized May functor at a singleton fibre

On the realized `(D, GL)` system, for a pointed map `d` with `d⁻¹{v} = {u}`:

* `castSph`, `sphD_cast`, `glG_ptCast`, `ptLab_fst`, `ptLab_fst_slot` (generic);
* **`sph_fdD`**: if `v ∈ d_I(U)`, the `v`-th sphere coordinate (`sphD ∘ yx`) of the realized pointed May functor
  `fdJ = realFdS` applied to `y` is the `u`-th sphere coordinate of `y`, cast along `I u = μ_I{u}`
  (`yx_fdQ`, `oIFiber_insQ_retrQ`);
* **`glG_fdD`**: the `v`-th `GL` label of `fdJ (y, g)` is the `u`-th `GL` label of `g`, cast along `I u = μ_I{u}`
  (`kiPt_hdQ_single`, `hdS_eq`).

These are the coordinates of the Γ-naturality of the D-side comparison `cmpDHFun` against the singleton
projections `rigidProjGL`.
-/

noncomputable section
namespace StableAdams.ArithmeticFractureSquare.FdCoord

/-- Transport of a sphere point along an equality of ranks. -/
def castSph {a b : ℕ} (e : a = b) (x : SphT a) : SphT b := cast (congrArg SphT e) x

theorem sphD_cast {a b : ℕ} (e : a = b) (x : dglBlock.Xr a) :
    sphD b (castHomeo dglBlock.Xr e x) = castSph e (sphD a x) := by
  subst e; rfl

theorem glG_ptCast {a b : ℕ} (e : a = b) (x : PDGL.GP a) :
    glG b (ptCast (P := PDGL) e x) = castMU e (glG a x) := by
  subst e; rw [ptCast_rfl]; rfl

theorem ptLab_fst {k : ℕ} (J : Fin k → ℕ) (g : Pt (PDGL.KI J).hom) (t : {t : Fin (k + 1) // t ≠ 0}) :
    (show ∀ s, PD.G (gradeOf J s) from (show _ × _ from ptLabHomeo dglBlock dglGroupConds J g).1) t =
      (kiPt J g).1 ((slotEquiv k).symm t) := rfl

theorem ptLab_fst_slot {k : ℕ} (J : Fin k → ℕ) (g : Pt (PDGL.KI J).hom) (v : Fin k) :
    (show ∀ s, PD.G (gradeOf J s) from (show _ × _ from ptLabHomeo dglBlock dglGroupConds J g).1) (slotEquiv k v) =
      (kiPt J g).1 v := by
  rw [ptLab_fst]
  have : ∀ w (h : w = v), (kiPt J g).1 w ≍ (kiPt J g).1 v := by rintro w rfl; rfl
  exact eq_of_heq (this _ ((slotEquiv k).symm_apply_apply v))

variable {m n : ℕ} (I : Fin m → ℕ) (d : PtMap m n) (U : Finset (Fin m))

/-- **D-side objects at a singleton fibre**: the `v`-th sphere coordinate of `realFdS(y)` is the `u`-th sphere
coordinate of `y`, cast along `I u = μ_I{u}`. -/
theorem sph_fdD (y : OIQS dglBlock dglGroupConds I (up U)) (v : Fin n) (u : Fin m) (hd : d.pre {v} = {u})
    (hv : v ∈ dI I d U) :
    sphD (imgGrading I d v) (yx PD n (gradeOf (imgGrading I d))
      (dglBlock.oIFiber dglGroupConds (imgGrading I d)
        (show OIS0 dglBlock dglGroupConds (imgGrading I d) (up (dI I d U)) from (StableAdams.ArithmeticFractureSquare.ModP.Et.fdJ I d U).obMap y).1) (slotEquiv n v)) =
      castSph (img_single d hd) (sphD (I u) (yx PD m (gradeOf I) (dglBlock.oIFiber dglGroupConds I
        (show OIS0 dglBlock dglGroupConds I (up U) from y).1) (slotEquiv m u))) := by
  have h1 := (oIFiber_insQ_retrQ dglBlock dglGroupConds (imgGrading I d) (dI I d U)
    (fdQ I d (show OIS0 dglBlock dglGroupConds I (up U) from y).1)).2 (slotEquiv n v) (succ_mem_up.2 hv)
  have h2 := yx_fdQ dglBlock dglGroupConds I d v u hd (show OIS0 dglBlock dglGroupConds I (up U) from y).1
  have e : (show OIS0 dglBlock dglGroupConds (imgGrading I d) (up (dI I d U)) from (StableAdams.ArithmeticFractureSquare.ModP.Et.fdJ I d U).obMap y).1 =
      insQ (imgGrading I d) (dI I d U)
        (retrQ (imgGrading I d) (dI I d U) (fdQ I d (show OIS0 dglBlock dglGroupConds I (up U) from y).1)) :=
    fdS_val dglBlock dglGroupConds I d U y
  rw [e, h1, h2]
  exact sphD_cast (a := I u) _ _

/-- **D-side labels at a singleton fibre**: the `v`-th `GL` label of `realFdS(y, g)` is the `u`-th `GL` label of
`g`, cast along `I u = μ_I{u}`. -/
theorem glG_fdD (q : (realActS dglBlock dglGroupConds I (fun _ _ => realizedDGL_vui _)
      StableAdams.ConnectiveComplexKTheory.AlgebraMay.RealizedPointed.realizedDGL_pointedLabels (up U)
      (StableAdams.ConnectiveComplexKTheory.AlgebraMay.RealizedReset.whY_realizedDGL m _)
      (StableAdams.ConnectiveComplexKTheory.AlgebraMay.RealizedReset.whM_realizedDGL m _)).actionCat.Mor)
    (v : Fin n) (u : Fin m) (hd : d.pre {v} = {u}) :
    glG (imgGrading I d v) ((show ∀ s, PD.G (gradeOf (imgGrading I d) s) from
      (show _ × _ from (show _ × MJ dglBlock dglGroupConds (imgGrading I d) from (StableAdams.ArithmeticFractureSquare.ModP.Et.fdJ I d U).morMap q).2).1)
        (slotEquiv n v)) =
      castMU (img_single d hd) (glG (I u) ((show ∀ s, PD.G (gradeOf I s) from
        (show _ × _ from (show _ × MJ dglBlock dglGroupConds I from q).2).1) (slotEquiv m u))) := by
  set y := (show OIQS dglBlock dglGroupConds I (up U) × MJ dglBlock dglGroupConds I from q).1
  set g := (show OIQS dglBlock dglGroupConds I (up U) × MJ dglBlock dglGroupConds I from q).2
  have h0a : (show _ × MJ dglBlock dglGroupConds (imgGrading I d) from (StableAdams.ArithmeticFractureSquare.ModP.Et.fdJ I d U).morMap q).2 =
      ptLabHomeo dglBlock dglGroupConds (imgGrading I d) (hdQ dglBlock I d
        (show OIS0 dglBlock dglGroupConds I (up U) from y).1 ((ptLabHomeo dglBlock dglGroupConds I).symm g)) :=
    hdS_eq dglBlock dglGroupConds I d y g
  have h1a : g = ptLabHomeo dglBlock dglGroupConds I ((ptLabHomeo dglBlock dglGroupConds I).symm g) :=
    ((ptLabHomeo dglBlock dglGroupConds I).apply_symm_apply g).symm
  rw [h0a, ptLab_fst_slot, kiPt_hdQ_single dglBlock I d v u hd, glG_ptCast]
  congr 2
  conv_rhs => rw [h1a]
  rw [ptLab_fst_slot]

end StableAdams.ArithmeticFractureSquare.FdCoord
