module

public import StableAdams.AlgebraicTopology.AdamsConjecture.GLMayModel.BlockHomotopy.UpdateCoordinate
public import StableAdams.AlgebraicTopology.AdamsConjecture.GLMayModel.BlockHomotopy.TargetCoordinate
public import StableAdams.AlgebraicTopology.AdamsConjecture.GLMayModel.BlockHomotopy.SideFunctors
import StableAdams.AlgebraicTopology.AdamsConjecture.GLMayModel.BlockHomotopy.Equivariance
import Std.Internal.Order.Automation
import Std.Tactic.BVDecide.Normalize.BitVec
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The moving functor `G_σ` of HU

For a pointed `d`, a grade `I`, `s ≠ 0` and the block `T_s` with fibre `A = d⁻¹{s-1}`:

* `XU S y u`: the realized `(D, GL)` coordinate `u` of a source object `y`; `continuous_XU`; `XU_act`: the
  source action is the realized action on coordinates;
* `rigU_coord`, `rigU_lab`: the `(s-1)`-coordinate of `rigU` is `smashIt` of the blockwise `sphD` over
  `blkE A`, its label the block sum `blockIt` of the fibre labels;
* **`phiS σ`**: the block homotopy `blkH` at `σ` of the fibre coordinates, in the target factor;
* **`GSig σ`** = `rigU` with the `(s-1)`-coordinate replaced by `phiS σ` (equivariant by `blkH_act`);
* **`GSig_one`**: `GSig 1 = rigU` (`blkH_one`).

Every fibre (empty, singleton, at least two points) and every rank-zero factor is included.
-/

open CategoryTheory MonoidalCategory Simplicial StableAdams.SectionedFibrationClassification StableAdams.SectionedFibrationClassification.RigidSubset StableAdams.ConnectiveComplexKTheory
  StableAdams.ConnectiveComplexKTheory.GammaSpaceRigidSections StableAdams.ConnectiveComplexKTheory.GammaBar StableAdams.PolarDeformationRetraction
open StableAdams.ArithmeticFractureSquare.DiskSphere StableAdams.ArithmeticFractureSquare.RigidGLSphereBundle StableAdams.GammaSpaceHomotopyTheory
open StableAdams.ArithmeticFractureSquare.ModP.Et StableAdams.ArithmeticFractureSquare.RigidReedyU.GLTop StableAdams.ArithmeticFractureSquare.FdCoord
open StableAdams.AlgebraicPermutativeCategories StableAdams.AlgebraicPermutativeCategories.GradedPermCat StableAdams.AlgebraicPermutativeCategories.FullDomain StableAdams.AlgebraicPermutativeCategories.EtGamma StableAdams.EtaleHomotopyType
  StableAdams.EtaleHomotopyType.RigidNerveEtaleComparison AnalyticMiddle
open StableAdams.ConnectiveComplexKTheory.AlgebraMay StableAdams.ConnectiveComplexKTheory.AlgebraMay.RealizedMay StableAdams.ConnectiveComplexKTheory.Graded

noncomputable section

namespace StableAdams.SectionedFibrationClassification.FracQ

variable {m n : ℕ} (d : StableAdams.GammaSpaceHomotopyTheory.FinPt.of m ⟶ StableAdams.GammaSpaceHomotopyTheory.FinPt.of n) (I : Vec m) {s : Fin (n + 1)} (hs : s ≠ 0)

/-- The realized coordinate `u` of a source object. -/
def XU (S : RS m) (y : (actDR I S).actionCat.Ob) (u : Fin m) : dglBlock.Xr (rJ I u) :=
  yx PD m _ (show {y // RigidY PD m (gradeOf (vecI I)) (StableAdams.ConnectiveComplexKTheory.AlgebraMay.up (nz S.carrier)) y} from
    fibSHomeo dglBlock dglGroupConds (vecI I) (StableAdams.ConnectiveComplexKTheory.AlgebraMay.up (nz S.carrier)) y).1 (eSucc m u)

theorem continuous_XU (S : RS m) (u : Fin m) : Continuous fun y => XU I S y u :=
  ((continuous_kpi_apply (eSucc m u)).comp (continuous_kprod_fst.comp (continuous_subtype_val.comp
    continuous_kspace_val))).comp (fibSHomeo dglBlock dglGroupConds (vecI I) _).continuous

theorem XU_act (S : RS m) (f : (actDR I S).actionCat.Mor) (u : Fin m) :
    XU I S ((actDR I S).actionCat.tgt f) u =
      dglBlock.actR _ (XU I S ((actDR I S).actionCat.src f) u)
        ((show ∀ s, PD.G (gradeOf (vecI I) s) from (show _ × _ from (show _ × MPD I from f).2).1) (eSucc m u)) := by
  change yx PD m _ (show {y // RigidY PD m (gradeOf (vecI I)) (StableAdams.ConnectiveComplexKTheory.AlgebraMay.up (nz S.carrier)) y} from
    fibSHomeo dglBlock dglGroupConds (vecI I) (StableAdams.ConnectiveComplexKTheory.AlgebraMay.up (nz S.carrier))
      (actS dglBlock dglGroupConds (vecI I) StableAdams.ConnectiveComplexKTheory.AlgebraMay.RealizedPointed.realizedDGL_pointedLabels _
        ((actDR I S).actionCat.src f) (show _ × MPD I from f).2)).1 (eSucc m u) = _
  erw [Homeomorph.apply_symm_apply]
  rfl

/-- The fibre of the target coordinate `s - 1`. -/
abbrev fA : Finset (Fin m) := gPre (ptD d.toFun) (s.pred hs)

theorem rigU_coord (y : (actDR I (blockRS d s)).actionCat.Ob) :
    (((rigU d I hs).obMap y).1 (s.pred hs)).1 = smashIt _ (blkI (rJ I) (fA d hs))
      (fun u => sphD _ (XU I (blockRS d s) y (blkE (fA d hs) u))) := by
  change smashIt _ _ (fun u => (if decide (blkE (fA d hs) u ∈ rG d hs) then _ else _)) = _
  congr 1
  funext u
  have hm : blkE (fA d hs) u ∈ rG d hs := Finset.orderEmbOfFin_mem _ rfl u
  simp only [hm, decide_true, ↓reduceIte]
  rfl

theorem rigU_lab (f : (actDR I (blockRS d s)).actionCat.Mor) :
    (lab _ ((rigU d I hs).morMap f)).1 (s.pred hs) =
      blockIt _ (blkI (rJ I) (fA d hs))
        (fun u => labD I (blockRS d s) (show _ × MPD I from f).2 (blkE (fA d hs) u)) := rfl

theorem mem_target : decide (s.pred hs ∈ ({s.pred hs} : Finset (Fin n))) = true :=
  decide_eq_true (Finset.mem_singleton_self _)

/-- **The block homotopy at `σ`** in the target factor `X_{s-1}`. -/
def phiS (sg : unitInterval) (y : (actDR I (blockRS d s)).actionCat.Ob) :
    (rigidFam n (gamI (ptD d.toFun) (rJ I)) {s.pred hs}).X (s.pred hs) :=
  ⟨blkH _ (blkI (rJ I) (fA d hs)) (fun u => XU I (blockRS d s) y (blkE (fA d hs) u)) sg, by
    rw [mem_target]; exact sphSet_true _ _⟩

theorem continuous_xMC (k : ℕ) : Continuous (xMC k) := by
  cases k with
  | zero => exact continuous_const
  | succ k => exact (StableAdams.ConnectiveComplexKTheory.SphereZigzagCoordinates.xrMC k).continuous

theorem continuous_phiS : Continuous fun p : unitInterval × (actDR I (blockRS d s)).actionCat.Ob => phiS d I hs p.1 p.2 :=
  Continuous.subtype_mk (continuous_blkH _ _ (fun _ => (continuous_xMC _).comp
    ((continuous_XU I _ _).comp continuous_snd)) continuous_fst) _

theorem phiS_act (sg : unitInterval) (f : (actDR I (blockRS d s)).actionCat.Mor) :
    ((rigidFam n (gamI (ptD d.toFun) (rJ I)) {s.pred hs}).β (s.pred hs)).act
        (phiS d I hs sg ((actDR I (blockRS d s)).actionCat.src f)) ((lab _ ((rigU d I hs).morMap f)).1 (s.pred hs)) =
      phiS d I hs sg ((actDR I (blockRS d s)).actionCat.tgt f) := by
  apply Subtype.ext
  change (sphGL _).act (blkH _ _ _ sg) _ = blkH _ _ _ sg
  rw [rigU_lab]
  have hx : (fun u => XU I (blockRS d s) ((actDR I (blockRS d s)).actionCat.tgt f) (blkE (fA d hs) u)) =
      fun u => dglBlock.actR _ (XU I (blockRS d s) ((actDR I (blockRS d s)).actionCat.src f) (blkE (fA d hs) u))
        ((show ∀ s, PD.G (gradeOf (vecI I) s) from (show _ × _ from (show _ × MPD I from f).2).1)
          (eSucc m (blkE (fA d hs) u))) :=
    funext fun u => XU_act I _ f _
  rw [hx]
  exact (blkH_act _ _ _ _ sg).symm

theorem continuous_phiS_at (sg : unitInterval) : Continuous (phiS d I hs sg) := by
  have h := (continuous_phiS d I hs).comp (Continuous.prodMk (continuous_const (y := sg)) continuous_id)
  exact h

/-- **The moving functor of HU.** -/
def GSig (sg : unitInterval) : ContArrowFunctor (actDR I (blockRS d s)).actionCat
    (rigidGL n (gamI (ptD d.toFun) (rJ I)) {s.pred hs}).actionCat :=
  updFun (rigU d I hs) (s.pred hs) (phiS d I hs sg) (continuous_phiS_at d I hs sg) (phiS_act d I hs sg)

/-- **At `σ = 1` the moving functor is `rigU`.** -/
theorem GSig_one : GSig d I hs 1 = rigU d I hs :=
  updFun_self (rigU d I hs) (s.pred hs) (phiS d I hs 1) _ _ fun y =>
    Subtype.ext ((blkH_one _ _ _).trans (rigU_coord d I hs y).symm)

end StableAdams.SectionedFibrationClassification.FracQ
