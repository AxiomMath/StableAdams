module

public import StableAdams.AlgebraicTopology.AdamsConjecture.DiskModel.FusionQuotient.BasepointRelation
import StableAdams.AlgebraicTopology.AdamsConjecture.DiskModel.FusionQuotient.DiskLegContinuity
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The k-ified quotient topology of the pointed face-fusion object

The pointed object `ZQB M` is given the topology coinduced from the disjoint union of the k-ified
composition strata `KSpace ((GL × BStr) × Par)`.

* `PreK`, `toP`, `ZK`, `mkK`, `continuous_mkK`: the k-ified strata, the topological pointed object and its
  quotient map;
* **`ZK_cg`**: `ZK M` is compactly generated (Mathlib `uCompactlyGeneratedSpace_of_coinduced` and the sigma instance);
* `aK`, `continuous_aPre_toP`, `aK_mkK`, **`continuous_aK`**: the leg `a` is continuous on `ZK` (`continuous_aPre_comp`);
* `bK`, **`continuous_bK`**: the leg `b` is continuous on `ZK` (`continuous_bN`);
* `ptK`, `aK_ptK`, `bK_ptK`: the basepoint and its images;
* `gK`, `gK_ptK`: the frame translations on `ZK`, which fix the basepoint;
* `aK_frame`: strict equivariance of `a` on `ZK`.
-/

open unitInterval Matrix StableAdams.AlgebraicPermutativeCategories MulOpposite StableAdams.SectionedFibrationClassification
open StableAdams.ArithmeticFractureSquare.CompactTest StableAdams.ConnectiveComplexKTheory.SphereZigzagCoordinates

noncomputable section

namespace StableAdams.ArithmeticFractureSquare.Coherent

open StableAdams.ArithmeticFractureSquare.DiskSphere StableAdams.ConnectiveComplexKTheory

variable {M : ℕ}

/-- The k-ified composition strata. -/
abbrev PreK (M : ℕ) : Type :=
  Σ c : CompP M, KSpace ((GL (Fin (M + 1)) ℂ × BStr (fun b => c.2.1 b + 1)) × Par (c.1 + 1))

/-- The underlying pre-space point of a k-ified stratum point. -/
def toP (q : PreK M) : PreP M := ⟨q.1, (show (GL (Fin (M + 1)) ℂ × BStr (fun b => q.1.2.1 b + 1)) × Par (q.1.1 + 1)
  from q.2)⟩

/-- **The topological pointed face-fusion object**: `ZQB M` with the k-ified quotient topology. -/
def ZK (M : ℕ) : Type := ZQB M

/-- The quotient map from the k-ified strata. -/
def mkK (q : PreK M) : ZK M := (Quot.mk _ (toP q) : ZQB M)

instance (M : ℕ) : TopologicalSpace (ZK M) := TopologicalSpace.coinduced (mkK (M := M)) inferInstance

theorem continuous_mkK : Continuous (mkK (M := M)) := continuous_coinduced_rng

theorem mkK_surjective : Function.Surjective (mkK (M := M)) := by
  intro z
  obtain ⟨⟨c, q⟩, rfl⟩ := Quot.exists_rep (show ZQB M from z)
  exact ⟨⟨c, q⟩, rfl⟩

/-- **The topological pointed object is compactly generated.** -/
instance ZK_cg (M : ℕ) : UCompactlyGeneratedSpace.{0} (ZK M) :=
  uCompactlyGeneratedSpace_of_coinduced continuous_mkK rfl

/-- The leg `a` on the topological pointed object. -/
def aK (z : ZK M) : dglBlock.Xr (M + 1) := aB (show ZQB M from z)

/-- The leg `b` on the topological pointed object. -/
def bK (z : ZK M) : OnePoint (Fin (M + 1) → ℂ) := bB (show ZQB M from z)

theorem continuous_aPre_toP : Continuous fun q : PreK M => aPre (toP q) :=
  continuous_sigma fun c => continuous_aPre_comp c

theorem aK_mkK (q : PreK M) : aK (mkK q) = aPre (toP q) := rfl

/-- **The leg `a` is continuous.** -/
theorem continuous_aK : Continuous (aK (M := M)) := continuous_coinduced_dom.2 continuous_aPre_toP

/-- **The leg `b` is continuous.** -/
theorem continuous_bK : Continuous (bK (M := M)) := by
  refine continuous_coinduced_dom.2 (continuous_sigma fun c => ?_)
  exact (continuous_bN (epsP c)).comp continuous_kspace_val

/-- The basepoint of the topological pointed object. -/
def ptK (M : ℕ) : ZK M := ptB M

theorem aK_ptK (M : ℕ) : aK (ptK M) = dglBlock.ptR (M + 1) := aB_ptB M

theorem bK_ptK (M : ℕ) : bK (ptK M) = OnePoint.infty := bB_ptB M

/-- The frame translation on the topological pointed object. -/
def gK (g : GL (Fin (M + 1)) ℂ) (z : ZK M) : ZK M := gZB g (show ZQB M from z)

theorem gK_ptK (g : GL (Fin (M + 1)) ℂ) : gK g (ptK M) = ptK M := gZB_ptB g

/-- **Strict equivariance of the leg `a` on the topological pointed object.** -/
theorem aK_frame (g : GL (Fin (M + 1)) ℂ) (z : ZK M) :
    aK (gK g z) = dglBlock.actR (M + 1) (aK z) ((glPtMulEquiv (M + 1)).symm g⁻¹) :=
  aB_frame g (show ZQB M from z)

end StableAdams.ArithmeticFractureSquare.Coherent
