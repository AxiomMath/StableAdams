module

public import StableAdams.AlgebraicTopology.AdamsConjecture.DiskModel.SegalProjection.MayLabel
public import StableAdams.AlgebraicTopology.AdamsConjecture.GLMayModel.MayLabel
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Continuity of the realized comparison coordinates

* `continuous_ccPt`, `continuous_ptCast`, `ccA_eq`, **`continuous_ccA`**: the realized comparison coordinate
  `c_A(y)` of a realized May object at a big subset `A` depends continuously on `y`; this is the continuity of the
  `GL^J` conjugator of the GL⁺ reset (HB).
-/

open CategoryTheory AlgebraicGeometry Opposite Topology StableAdams.SectionedFibrationClassification StableAdams.SectionedFibrationClassification.GradedTPC StableAdams.AlgebraicPermutativeCategories
  StableAdams.ConnectiveComplexKTheory StableAdams.ConnectiveComplexKTheory.AlgebraMay StableAdams.ConnectiveComplexKTheory.AlgebraMay.RealizedMay
open StableAdams.AlgebraicPermutativeCategories.GradedPermCat StableAdams.AlgebraicPermutativeCategories.BlockPres StableAdams.ConnectiveComplexKTheory.Graded StableAdams.ConnectiveComplexKTheory.ForwardMay
  CartesianMonoidalCategory MonObj

open scoped Simplicial MonoidalCategory

noncomputable section

namespace StableAdams.SectionedFibrationClassification.FracQ

variable {P : StableAdams.AlgebraicPermutativeCategories.GradedPermCat (Over SpecC)} {m : ℕ} (I : Fin m → ℕ)
  (B : StableAdams.AlgebraicPermutativeCategories.BlockPres P) (hG : StableAdams.AlgebraicPermutativeCategories.GroupConds P)
  [∀ i s, LocallyCompactSpace (P.XP i s)] [∀ i s, T2Space (P.XP i s)]
  [∀ i, LocallyCompactSpace (P.GP i)] [∀ i, T2Space (P.GP i)]

theorem continuous_ccPt : Continuous (ccPt I B hG) :=
  (finProdPtHomeo _).symm.continuous.comp ((compHomeo hG I).symm.continuous.comp
    (continuous_pi fun T => (continuous_kpi_apply T).comp
      (continuous_kprod_snd.comp (B.oIFiber hG I).continuous)))

omit [∀ i s, LocallyCompactSpace (P.XP i s)] [∀ i s, T2Space (P.XP i s)]
  [∀ i, LocallyCompactSpace (P.GP i)] [∀ i, T2Space (P.GP i)] in
theorem continuous_ptCast {a b : ℕ} (e : a = b) :
    Continuous (StableAdams.ArithmeticFractureSquare.FdCoord.ptCast (P := P) e) := by
  subst e
  have : StableAdams.ArithmeticFractureSquare.FdCoord.ptCast (P := P) (rfl : a = a) = id := funext fun x => StableAdams.ArithmeticFractureSquare.FdCoord.ptCast_rfl x
  rw [this]; exact continuous_id

theorem ccA_eq (y : OIQ P I) (A : CompSub m) :
    ccA I B hG y A = StableAdams.ArithmeticFractureSquare.FdCoord.ptCast (lr_sl I A.1).symm
      (StableAdams.ArithmeticFractureSquare.FdCoord.ptCast (congrArg (fun A : CompSub m => muI I A.1) ((compEnum m).apply_symm_apply A))
        (finProdPtHomeo _ (ccPt I B hG y) ((compEnum m).symm A))) := by
  apply (ptE _).injective
  simp only [ccA, StableAdams.ArithmeticFractureSquare.FdCoord.ptCast, finProdPtHomeo_apply, Equiv.apply_symm_apply, Category.assoc,
    eqToHom_trans]

theorem continuous_ccA (A : CompSub m) : Continuous fun y => ccA I B hG y A := by
  simp only [ccA_eq]
  exact (continuous_ptCast _).comp ((continuous_ptCast _).comp
    ((continuous_apply _).comp ((finProdPtHomeo _).continuous.comp (continuous_ccPt I B hG))))

end StableAdams.SectionedFibrationClassification.FracQ
