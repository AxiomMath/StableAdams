module

public import StableAdams.AlgebraicTopology.AdamsConjecture.DiskModel.FusionQuotient.QuotientTopology
import Mathlib.Tactic.Linter.Style
import StableAdams.AlgebraicTopology.AdamsConjecture.DiskModel.ActionBar.NormalizerLevelHomotopyEquiv
import StableAdams.Topology.Compactness.CompactlyGenerated.ProdLocallyCompact
import StableAdams.Topology.Compactness.CompactlyGenerated.QuotientMapProd
import StableAdams.Topology.Compactness.CompactlyGenerated.Kification
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Joint continuity of the frame action on the topological pointed object

* `isQuotientMap_mkK`: the defining map from the k-ified strata is a quotient map;
* `continuous_toKSpace`: a continuous map from a compactly generated space into `Y` is continuous into `KSpace Y`;
* `stratAct`, `continuous_stratAct`, `sigAct`, `continuous_sigAct`: the right frame action on each k-ified stratum
  and on their disjoint union, jointly continuous with `GL` (`compactlyGeneratedSpace_prod`, Mathlib
  `Homeomorph.sigmaProdDistrib`);
* `spd`, `actK`, `actK_mkK`, **`continuous_actK`**: the right action `z · g = g⁻¹ z` is jointly continuous on `ZK M × GL_{M+1}(ℂ)`
  (`continuous_of_prodMap_id`, `GL` locally compact);
* `gPreP_one`, `gPreP_mul`, `gZB_one`, `gZB_mul`, `actK_one`, `actK_mul`, `actK_ptK`, `aK_actK`: the action laws, the
  basepoint and the equivariance of `a`.
-/

open unitInterval Matrix StableAdams.AlgebraicPermutativeCategories MulOpposite StableAdams.SectionedFibrationClassification Topology
open StableAdams.ArithmeticFractureSquare.CompactTest StableAdams.ConnectiveComplexKTheory.SphereZigzagCoordinates

noncomputable section

namespace StableAdams.ArithmeticFractureSquare.Coherent

open StableAdams.ArithmeticFractureSquare.DiskSphere StableAdams.ConnectiveComplexKTheory

variable {M : ℕ}

theorem isQuotientMap_mkK : IsQuotientMap (mkK (M := M)) := ⟨⟨rfl⟩, mkK_surjective⟩

theorem continuous_toKSpace {W Y : Type} [TopologicalSpace W] [UCompactlyGeneratedSpace.{0} W] [TopologicalSpace Y]
    (f : W → Y) (hf : Continuous f) : Continuous fun w => (show KSpace Y from f w) :=
  (StableAdams.MatrixPolarDecomposition.TopologyFrontier.kification_mapping_iff.{0, 0, 0} W Y f).1 hf

/-- The stratum of a composition. -/
abbrev Strat (c : CompP M) : Type := (GL (Fin (M + 1)) ℂ × BStr (fun b => c.2.1 b + 1)) × Par (c.1 + 1)

/-- The right frame action on a k-ified stratum. -/
def stratAct (c : CompP M) (p : KSpace (Strat c) × GL (Fin (M + 1)) ℂ) : KSpace (Strat c) :=
  (show Strat c from ((p.2⁻¹ * (show Strat c from p.1).1.1, (show Strat c from p.1).1.2), (show Strat c from p.1).2))

theorem continuous_stratAct (c : CompP M) : Continuous (stratAct c) := by
  have : UCompactlyGeneratedSpace.{0} (KSpace (Strat c) × GL (Fin (M + 1)) ℂ) :=
    StableAdams.ArithmeticFractureSquare.compactlyGeneratedSpace_prod
  refine continuous_toKSpace (W := KSpace (Strat c) × GL (Fin (M + 1)) ℂ) (Y := Strat c)
    (fun p => ((p.2⁻¹ * (show Strat c from p.1).1.1, (show Strat c from p.1).1.2), (show Strat c from p.1).2)) ?_
  have h1 : Continuous fun p : KSpace (Strat c) × GL (Fin (M + 1)) ℂ => (show Strat c from p.1) :=
    continuous_kspace_val.comp continuous_fst
  exact (((continuous_inv.comp continuous_snd).mul (continuous_fst.comp (continuous_fst.comp h1))).prodMk
    (continuous_snd.comp (continuous_fst.comp h1))).prodMk (continuous_snd.comp h1)

/-- The right frame action on the disjoint union of the strata. -/
def sigAct (p : (Σ c : CompP M, KSpace (Strat c) × GL (Fin (M + 1)) ℂ)) : PreK M := ⟨p.1, stratAct p.1 p.2⟩

theorem continuous_sigAct : Continuous (sigAct (M := M)) :=
  continuous_sigma fun c => continuous_sigmaMk.comp (continuous_stratAct c)

/-- The distribution of the strata over the product with `GL`. -/
def spd (M : ℕ) : PreK M × GL (Fin (M + 1)) ℂ ≃ₜ Σ c : CompP M, KSpace (Strat c) × GL (Fin (M + 1)) ℂ :=
  Homeomorph.sigmaProdDistrib (X := fun c : CompP M => KSpace (Strat c)) (Y := GL (Fin (M + 1)) ℂ)

/-- **The right frame action** `z · g = g⁻¹ z`. -/
def actK (z : ZK M) (g : GL (Fin (M + 1)) ℂ) : ZK M := gK g⁻¹ z

theorem actK_mkK (q : PreK M) (g : GL (Fin (M + 1)) ℂ) :
    actK (mkK q) g = mkK (sigAct (spd M (q, g))) := by
  obtain ⟨c, x⟩ := q
  rfl

/-- **The right frame action is jointly continuous.** -/
theorem continuous_actK : Continuous fun p : ZK M × GL (Fin (M + 1)) ℂ => actK p.1 p.2 := by
  refine StableAdams.ArithmeticFractureSquare.continuous_of_prodMap_id isQuotientMap_mkK _ ?_
  have h : Continuous fun p : PreK M × GL (Fin (M + 1)) ℂ => mkK (sigAct (spd M p)) :=
    continuous_mkK.comp (continuous_sigAct.comp (spd M).continuous)
  refine h.congr fun p => ?_
  exact (actK_mkK p.1 p.2).symm

theorem gPreP_one (p : PreP M) : gPreP 1 p = p := by
  obtain ⟨c, ⟨u, x⟩, s⟩ := p
  show (⟨c, ((1 * u, x), s)⟩ : PreP M) = _
  rw [one_mul]

theorem gPreP_mul (g h : GL (Fin (M + 1)) ℂ) (p : PreP M) : gPreP g (gPreP h p) = gPreP (g * h) p := by
  obtain ⟨c, ⟨u, x⟩, s⟩ := p
  show (⟨c, ((g * (h * u), x), s)⟩ : PreP M) = ⟨c, ((g * h * u, x), s)⟩
  rw [mul_assoc]

theorem gZB_one (z : ZQB M) : gZB 1 z = z := by
  induction z using Quot.ind with
  | mk p => exact congrArg (Quot.mk _) (gPreP_one p)

theorem gZB_mul (g h : GL (Fin (M + 1)) ℂ) (z : ZQB M) : gZB g (gZB h z) = gZB (g * h) z := by
  induction z using Quot.ind with
  | mk p => exact congrArg (Quot.mk _) (gPreP_mul g h p)

theorem actK_one (z : ZK M) : actK z 1 = z := by
  show gZB 1⁻¹ (show ZQB M from z) = z
  rw [inv_one]
  exact gZB_one _

theorem actK_mul (z : ZK M) (g h : GL (Fin (M + 1)) ℂ) : actK z (g * h) = actK (actK z g) h := by
  show gZB (g * h)⁻¹ (show ZQB M from z) = gZB h⁻¹ (gZB g⁻¹ (show ZQB M from z))
  rw [gZB_mul, _root_.mul_inv_rev]

theorem actK_ptK (g : GL (Fin (M + 1)) ℂ) : actK (ptK M) g = ptK M := gK_ptK g⁻¹

/-- **The leg `a` is equivariant for the right action.** -/
theorem aK_actK (z : ZK M) (g : GL (Fin (M + 1)) ℂ) :
    aK (actK z g) = dglBlock.actR (M + 1) (aK z) ((glPtMulEquiv (M + 1)).symm g) := by
  have h := aK_frame g⁻¹ z
  rw [inv_inv] at h
  exact h

end StableAdams.ArithmeticFractureSquare.Coherent
