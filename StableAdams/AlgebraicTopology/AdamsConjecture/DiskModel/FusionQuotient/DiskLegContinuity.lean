module

public import StableAdams.AlgebraicTopology.AdamsConjecture.DiskModel.IteratedTensor.DiskLegPreSpace
import Mathlib.Tactic.Linter.Style
import StableAdams.AlgebraicTopology.AdamsConjecture.DiskModel.ActionBar.GLLevelHomotopyEquiv
import StableAdams.Topology.Compactness.CompactlyGenerated.Kification
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# k-continuity of the leg `a`

The realized tensor and action are continuous on k-ified products only (`BlockPres.continuous_tXR`,
`BlockPres.continuous_actR`), so the leg `a` is continuous on the k-ification of each composition stratum.

* **`continuous_tensN`**: the actual iterated tensor is continuous on `KSpace (∀ b, X_{d b + 1})`;
* **`continuous_aStr`**: the tensor of the blocks `xrMC⁻¹ (x b)` is continuous on `KSpace (BStr _)`;
* `continuous_tXR_of`, `continuous_actR_of`: the k-continuity of the realized tensor and action, applied to
  continuous maps from compactly generated spaces;
* `continuous_castXr`, `continuous_aLab`;
* **`continuous_aPre_comp`**: on each composition `c`, the leg `a` is continuous on `KSpace ((GL × BStr) × Par)`.
-/

open unitInterval Matrix StableAdams.AlgebraicPermutativeCategories MulOpposite StableAdams.SectionedFibrationClassification
open StableAdams.ArithmeticFractureSquare.CompactTest StableAdams.ConnectiveComplexKTheory.SphereZigzagCoordinates

noncomputable section

namespace StableAdams.ArithmeticFractureSquare.Coherent

open StableAdams.ArithmeticFractureSquare.DiskSphere StableAdams.ConnectiveComplexKTheory

theorem continuous_tXR_of0 (i j : ℕ) {W : Type} [TopologicalSpace W] [UCompactlyGeneratedSpace.{0} W]
    (f : W → dglBlock.Xr i × dglBlock.Xr j) (hf : Continuous f) :
    Continuous fun w => dglBlock.tXR i j (f w).1 (f w).2 := by
  have hk : Continuous (fun w => (show KSpace (dglBlock.Xr i × dglBlock.Xr j) from f w)) :=
    (StableAdams.MatrixPolarDecomposition.TopologyFrontier.kification_mapping_iff.{0, 0, 0} W _ f).1 hf
  exact (dglBlock.continuous_tXR i j).comp hk

theorem continuous_actR_of0 (i : ℕ) {W : Type} [TopologicalSpace W] [UCompactlyGeneratedSpace.{0} W]
    (f : W → dglBlock.Xr i × PDGL.GP i) (hf : Continuous f) :
    Continuous fun w => dglBlock.actR i (f w).1 (f w).2 := by
  have hk : Continuous (fun w => (show KSpace (dglBlock.Xr i × PDGL.GP i) from f w)) :=
    (StableAdams.MatrixPolarDecomposition.TopologyFrontier.kification_mapping_iff.{0, 0, 0} W _ f).1 hf
  exact (dglBlock.continuous_actR i).comp hk

/-- The realized tensor of two continuous maps from a compactly generated space is continuous. -/
theorem continuous_tXR_of (i j : ℕ) {W : Type} [TopologicalSpace W] [UCompactlyGeneratedSpace.{0} W]
    (f : W → dglBlock.Xr i) (g : W → dglBlock.Xr j) (hf : Continuous fun w => (f w, g w)) :
    Continuous fun w => dglBlock.tXR i j (f w) (g w) :=
  continuous_tXR_of0 i j (fun w => (f w, g w)) hf

/-- The realized action of two continuous maps from a compactly generated space is continuous. -/
theorem continuous_actR_of (i : ℕ) {W : Type} [TopologicalSpace W] [UCompactlyGeneratedSpace.{0} W]
    (f : W → dglBlock.Xr i) (g : W → PDGL.GP i) (hf : Continuous fun w => (f w, g w)) :
    Continuous fun w => dglBlock.actR i (f w) (g w) :=
  continuous_actR_of0 i (fun w => (f w, g w)) hf

/-- **The actual iterated tensor is k-continuous.** -/
theorem continuous_tensN : ∀ (n : ℕ) (d : Fin (n + 1) → ℕ),
    Continuous fun X : KSpace (∀ b, dglBlock.Xr (d b + 1)) => tensN n d (show ∀ b, dglBlock.Xr (d b + 1) from X)
  | 0, d => (continuous_apply 0).comp continuous_kspace_val
  | n + 1, d => by
    have ht : Continuous fun X : KSpace (∀ b, dglBlock.Xr (d b + 1)) =>
        (show KSpace (∀ b : Fin (n + 1), dglBlock.Xr (Fin.tail d b + 1)) from
          fun b => (show ∀ b, dglBlock.Xr (d b + 1) from X) b.succ) :=
      StableAdams.MatrixPolarDecomposition.TopologyFrontier.kification_map_continuous (Y := ∀ b, dglBlock.Xr (d b + 1))
        (Z := ∀ b : Fin (n + 1), dglBlock.Xr (Fin.tail d b + 1))
        ⟨fun X b => X b.succ, continuous_pi fun b => continuous_apply b.succ⟩
    have hg : Continuous fun X : KSpace (∀ b, dglBlock.Xr (d b + 1)) =>
        ((show ∀ b, dglBlock.Xr (d b + 1) from X) 0,
          tensN n (Fin.tail d) fun b : Fin (n + 1) =>
            ((show ∀ b, dglBlock.Xr (d b + 1) from X) b.succ : dglBlock.Xr (Fin.tail d b + 1))) :=
      ((continuous_apply 0).comp continuous_kspace_val).prodMk ((continuous_tensN n (Fin.tail d)).comp ht)
    show Continuous fun X : KSpace (∀ b, dglBlock.Xr (d b + 1)) =>
      dglBlock.tXR (d 0 + 1) (gradeN n (Fin.tail d) + 1) ((show ∀ b, dglBlock.Xr (d b + 1) from X) 0)
        (tensN n (Fin.tail d) fun b : Fin (n + 1) =>
          ((show ∀ b, dglBlock.Xr (d b + 1) from X) b.succ : dglBlock.Xr (Fin.tail d b + 1)))
    exact continuous_tXR_of (d 0 + 1) (gradeN n (Fin.tail d) + 1) _ _ hg

/-- **The block tensor of a string is k-continuous.** -/
theorem continuous_aStr (n : ℕ) (e : Fin (n + 1) → ℕ) :
    Continuous fun x : KSpace (BStr fun b => e b + 1) => aStr n e (show BStr fun b => e b + 1 from x) := by
  have h : Continuous fun x : KSpace (BStr fun b => e b + 1) =>
      (show KSpace (∀ b, dglBlock.Xr (e b + 1)) from
        fun b => (xrMC (e b)).symm ((show BStr fun b => e b + 1 from x) b)) :=
    StableAdams.MatrixPolarDecomposition.TopologyFrontier.kification_map_continuous (Y := BStr fun b => e b + 1)
      (Z := ∀ b, dglBlock.Xr (e b + 1))
      ⟨fun x b => (xrMC (e b)).symm (x b), continuous_pi fun b => (xrMC (e b)).symm.continuous.comp (continuous_apply b)⟩
  exact (continuous_tensN n e).comp h

theorem continuous_castXr {k N : ℕ} (h : k = N) : Continuous (castXr h) := by
  subst h
  exact continuous_id

variable {M : ℕ}

theorem continuous_aLab (c : CompP M) : Continuous (aLab c) := by
  unfold aLab
  exact (StableAdams.ArithmeticFractureSquare.DiskSphere.continuous_glPtMulEquiv_symm _).comp ((continuous_reindexG _).comp continuous_inv)

/-- **On each composition stratum the leg `a` is k-continuous.** -/
theorem continuous_aPre_comp (c : CompP M) :
    Continuous fun q : KSpace ((GL (Fin (M + 1)) ℂ × BStr (fun b => c.2.1 b + 1)) × Par (c.1 + 1)) =>
      aPre ⟨c, (show (GL (Fin (M + 1)) ℂ × BStr (fun b => c.2.1 b + 1)) × Par (c.1 + 1) from q)⟩ := by
  have hx : Continuous fun q : KSpace ((GL (Fin (M + 1)) ℂ × BStr (fun b => c.2.1 b + 1)) × Par (c.1 + 1)) =>
      (show KSpace (BStr fun b => c.2.1 b + 1) from
        (show (GL (Fin (M + 1)) ℂ × BStr (fun b => c.2.1 b + 1)) × Par (c.1 + 1) from q).1.2) :=
    StableAdams.MatrixPolarDecomposition.TopologyFrontier.kification_map_continuous
      (Y := (GL (Fin (M + 1)) ℂ × BStr (fun b => c.2.1 b + 1)) × Par (c.1 + 1)) (Z := BStr fun b => c.2.1 b + 1)
      ⟨fun q => q.1.2, continuous_snd.comp continuous_fst⟩
  have hg : Continuous fun q : KSpace ((GL (Fin (M + 1)) ℂ × BStr (fun b => c.2.1 b + 1)) × Par (c.1 + 1)) =>
      (aStr c.1 c.2.1 (show (GL (Fin (M + 1)) ℂ × BStr (fun b => c.2.1 b + 1)) × Par (c.1 + 1) from q).1.2,
        aLab c (show (GL (Fin (M + 1)) ℂ × BStr (fun b => c.2.1 b + 1)) × Par (c.1 + 1) from q).1.1) :=
    ((continuous_aStr c.1 c.2.1).comp hx).prodMk
      ((continuous_aLab c).comp (continuous_fst.comp (continuous_fst.comp continuous_kspace_val)))
  show Continuous fun q : KSpace ((GL (Fin (M + 1)) ℂ × BStr (fun b => c.2.1 b + 1)) × Par (c.1 + 1)) =>
    castXr c.2.2 (dglBlock.actR (gradeN c.1 c.2.1 + 1)
      (aStr c.1 c.2.1 (show (GL (Fin (M + 1)) ℂ × BStr (fun b => c.2.1 b + 1)) × Par (c.1 + 1) from q).1.2)
      (aLab c (show (GL (Fin (M + 1)) ℂ × BStr (fun b => c.2.1 b + 1)) × Par (c.1 + 1) from q).1.1))
  exact (continuous_castXr c.2.2).comp (continuous_actR_of (gradeN c.1 c.2.1 + 1) _ _ hg)

end StableAdams.ArithmeticFractureSquare.Coherent
