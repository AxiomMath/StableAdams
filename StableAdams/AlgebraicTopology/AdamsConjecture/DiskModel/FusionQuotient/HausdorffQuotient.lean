module

public import StableAdams.AlgebraicTopology.AdamsConjecture.DiskModel.FusionQuotient.Tensor.JointContinuity
import Mathlib.Tactic.Linter.Style
import StableAdams.Topology.Compactness.CompactlyGenerated.IsGeneratedBy
import StableAdams.AlgebraicTopology.AdamsConjecture.DiskModel.ActionBar.NormalizerLevelHomotopyEquiv
import StableAdams.Topology.Compactness.CompactlyGenerated.QuotientMapProd
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The Hausdorff pointed face-fusion object

The quotient `ZK M` is replaced by its universal Hausdorff quotient `ZT M = T2Quotient (ZK M)` (Mathlib).
All structure descends functorially: the legs (Hausdorff targets), the action (locally compact `GL`), the tensor
(separately continuous, then the `k`-product of quotient maps).

* `ZT`, `tM`, `isQuotientMap_tM`, **`ZT_cg`**: Hausdorff (Mathlib instance) and compactly generated;
* `aT`, `bT`, `continuous_aT`, `continuous_bT`, `aT_tM`, `bT_tM`, `ptT`, `aT_ptT`, `bT_ptT`: the legs and basepoint;
* `gT`, `actT`, `actT_tM`, **`continuous_actT`**, `actT_one`, `actT_mul`, `actT_ptT`, `aT_actT`:
  the jointly continuous right action and its laws;
* `continuous_tensK_left`, `continuous_tensK_right`, `tensT`, `tensT_tM`, **`continuous_tensT_kprod`**,
  **`continuous_tensT`**, `tensT_collapse_left`, `tensT_collapse_right`: the jointly k-continuous tensor and its
  collapse laws.
-/

open unitInterval Matrix StableAdams.AlgebraicPermutativeCategories MulOpposite StableAdams.SectionedFibrationClassification Topology Set
open StableAdams.ArithmeticFractureSquare.CompactTest StableAdams.ConnectiveComplexKTheory.SphereZigzagCoordinates

noncomputable section

namespace StableAdams.ArithmeticFractureSquare.Coherent

open StableAdams.ArithmeticFractureSquare.DiskSphere StableAdams.ConnectiveComplexKTheory

variable {M M' : ℕ}

/-- **The Hausdorff pointed face-fusion object.** -/
abbrev ZT (M : ℕ) : Type := T2Quotient (ZK M)

/-- The Hausdorff quotient map. -/
def tM (z : ZK M) : ZT M := T2Quotient.mk z

theorem continuous_tM : Continuous (tM (M := M)) := T2Quotient.continuous_mk _

theorem isQuotientMap_tM : IsQuotientMap (tM (M := M)) := ⟨⟨rfl⟩, T2Quotient.surjective_mk _⟩

/-- **The Hausdorff pointed object is compactly generated.** -/
instance ZT_cg (M : ℕ) : UCompactlyGeneratedSpace.{0} (ZT M) :=
  uCompactlyGeneratedSpace_of_coinduced continuous_tM rfl

/-- The leg `a`. -/
def aT : ZT M → dglBlock.Xr (M + 1) := T2Quotient.lift continuous_aK

/-- The leg `b`. -/
def bT : ZT M → OnePoint (Fin (M + 1) → ℂ) := T2Quotient.lift continuous_bK

theorem continuous_aT : Continuous (aT (M := M)) := T2Quotient.continuous_lift _

theorem continuous_bT : Continuous (bT (M := M)) := T2Quotient.continuous_lift _

theorem aT_tM (z : ZK M) : aT (tM z) = aK z := rfl

theorem bT_tM (z : ZK M) : bT (tM z) = bK z := rfl

/-- The basepoint. -/
def ptT (M : ℕ) : ZT M := tM (ptK M)

theorem aT_ptT (M : ℕ) : aT (ptT M) = dglBlock.ptR (M + 1) := (aT_tM _).trans (aK_ptK M)

theorem bT_ptT (M : ℕ) : bT (ptT M) = OnePoint.infty := (bT_tM _).trans (bK_ptK M)

theorem continuous_actK_left (g : GL (Fin (M + 1)) ℂ) : Continuous fun z : ZK M => actK z g :=
  continuous_actK.comp (continuous_id.prodMk continuous_const)

/-- The action of one frame element. -/
def gT (g : GL (Fin (M + 1)) ℂ) : ZT M → ZT M := T2Quotient.lift (continuous_tM.comp (continuous_actK_left g))

/-- **The right action** `z · g = g⁻¹ z` on the Hausdorff object. -/
def actT (z : ZT M) (g : GL (Fin (M + 1)) ℂ) : ZT M := gT g z

theorem actT_tM (z : ZK M) (g : GL (Fin (M + 1)) ℂ) : actT (tM z) g = tM (actK z g) := rfl

/-- **The right action is jointly continuous.** -/
theorem continuous_actT : Continuous fun p : ZT M × GL (Fin (M + 1)) ℂ => actT p.1 p.2 := by
  refine StableAdams.ArithmeticFractureSquare.continuous_of_prodMap_id isQuotientMap_tM _ ?_
  refine (continuous_tM.comp continuous_actK).congr fun p => ?_
  exact (actT_tM p.1 p.2).symm

theorem actT_one (z : ZT M) : actT z 1 = z := by
  induction z using T2Quotient.inductionOn with
  | h x =>
    show actT (tM x) 1 = tM x
    rw [actT_tM, actK_one]

theorem actT_mul (z : ZT M) (g h : GL (Fin (M + 1)) ℂ) : actT z (g * h) = actT (actT z g) h := by
  induction z using T2Quotient.inductionOn with
  | h x =>
    show actT (tM x) (g * h) = actT (actT (tM x) g) h
    rw [actT_tM, actT_tM, actT_tM, actK_mul]

theorem actT_ptT (g : GL (Fin (M + 1)) ℂ) : actT (ptT M) g = ptT M := by
  rw [ptT, actT_tM, actK_ptK]

theorem aT_actT (z : ZT M) (g : GL (Fin (M + 1)) ℂ) :
    aT (actT z g) = dglBlock.actR (M + 1) (aT z) ((glPtMulEquiv (M + 1)).symm g) := by
  induction z using T2Quotient.inductionOn with
  | h x =>
    show aK (actK x g) = dglBlock.actR (M + 1) (aK x) ((glPtMulEquiv (M + 1)).symm g)
    exact aK_actK x g

theorem continuous_tensK_left (z' : ZK M') : Continuous fun z : ZK M => tensK z z' :=
  continuous_tensK.comp (continuous_toKSpace (W := ZK M) (Y := ZK M × ZK M') _ (continuous_id.prodMk continuous_const))

theorem continuous_tensK_right (z : ZK M) : Continuous fun z' : ZK M' => tensK z z' :=
  continuous_tensK.comp (continuous_toKSpace (W := ZK M') (Y := ZK M × ZK M') _ (continuous_const.prodMk continuous_id))

/-- **The tensor of the Hausdorff object.** -/
def tensT (w : ZT M) (w' : ZT M') : ZT (M + 1 + M') :=
  Quotient.lift₂ (s₁ := t2Setoid (ZK M)) (s₂ := t2Setoid (ZK M')) (fun z z' => tM (tensK z z'))
    (fun z₁ z₁' z₂ z₂' h₁ h₂ =>
      (T2Quotient.compatible (continuous_tM.comp (continuous_tensK_left z₁')) z₁ z₂ h₁).trans
        (T2Quotient.compatible (continuous_tM.comp (continuous_tensK_right z₂)) z₁' z₂' h₂)) w w'

theorem tensT_tM (z : ZK M) (z' : ZK M') : tensT (tM z) (tM z') = tM (tensK z z') := rfl

/-- **The tensor of the Hausdorff object is continuous on the k-product.** -/
theorem continuous_tensT_kprod :
    Continuous fun p : kProd.{0} (ZT M) (ZT M') =>
      tensT (WithGeneratedByTopology.equiv p).1 (WithGeneratedByTopology.equiv p).2 := by
  have : IsGeneratedBy tests.{0} (ZK M) := isGeneratedBy_of_uCompactlyGeneratedSpace _
  have : IsGeneratedBy tests.{0} (ZK M') := isGeneratedBy_of_uCompactlyGeneratedSpace _
  have : IsGeneratedBy tests.{0} (ZT M) := isGeneratedBy_of_uCompactlyGeneratedSpace _
  have : IsGeneratedBy tests.{0} (ZT M') := isGeneratedBy_of_uCompactlyGeneratedSpace _
  have hQ := isQuotientMap_kProdMap.{0} (q₁ := ⟨tM (M := M), continuous_tM⟩) (q₂ := ⟨tM (M := M'), continuous_tM⟩)
    isQuotientMap_tM isQuotientMap_tM
  refine hQ.continuous_iff.2 ?_
  exact continuous_tM.comp continuous_tensK_kprod

/-- **The tensor of the Hausdorff object is continuous on the k-ified product.** -/
theorem continuous_tensT :
    Continuous fun p : KSpace (ZT M × ZT M') =>
      tensT (show ZT M × ZT M' from p).1 (show ZT M × ZT M' from p).2 :=
  continuous_tensT_kprod.comp (kspaceKify (ZT M × ZT M')).continuous

theorem tensK_collapse_left (z' : ZK M') : tensK (ptK M) z' = ptK (M + 1 + M') := tensB_collapse_left _

theorem tensK_collapse_right (z : ZK M) : tensK z (ptK M') = ptK (M + 1 + M') := tensB_collapse_right _

/-- Left collapse law. -/
theorem tensT_collapse_left (w' : ZT M') : tensT (ptT M) w' = ptT (M + 1 + M') := by
  induction w' using T2Quotient.inductionOn with
  | h z' =>
    show tM (tensK (ptK M) z') = tM (ptK (M + 1 + M'))
    rw [tensK_collapse_left]

/-- Right collapse law. -/
theorem tensT_collapse_right (w : ZT M) : tensT w (ptT M') = ptT (M + 1 + M') := by
  induction w using T2Quotient.inductionOn with
  | h z =>
    show tM (tensK z (ptK M')) = tM (ptK (M + 1 + M'))
    rw [tensK_collapse_right]

end StableAdams.ArithmeticFractureSquare.Coherent
