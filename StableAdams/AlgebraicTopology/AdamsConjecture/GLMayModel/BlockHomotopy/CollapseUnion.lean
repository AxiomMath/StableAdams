module

public import StableAdams.AlgebraicTopology.AdamsConjecture.GLMayModel.BlockHomotopy.CollapsePieces
import Mathlib.Tactic.Basify
import Mathlib.Tactic.ENatToNat
import StableAdams.AlgebraicTopology.AdamsConjecture.GLMayModel.BlockHomotopy.RetractionSquare
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# HU on the collapse union, and positive-grade clause (3) of `glDiskRigidSections` at `T_s`

For a pointed `d`, a grade `I`, `s ≠ 0` with nonempty preimage, and the block `T_s`:

* `zero_coll`, `coll_of_rCollapse`: the zero section and every collapse piece satisfy `PieceColl`;
* `HU_piece_map`: `(F(incl) ▷ Δ[1]) ≫ HU = ((F(incl) ≫ fretr) ▷ Δ[1]) ≫ HB ≫ ulift σ` on every collapsed piece;
* **`HU_L`**: `(fUnion.ι ▷ Δ[1]) ≫ HU = (fUnionRetr ▷ Δ[1]) ≫ HB ≫ ulift σ` (elementwise over `mem_fUnion_cases`);
* **`clause3HC_glDiskRigidSections_blockPos`**: the actual `Clause3HC (glDiskRigidSections (singularAnalyticRealization 𝟭) eT).X d I T_s` at every positive grade with
  positive pushed grade and nonempty preimage, from `clause3HC_glDiskRigidSections_of_secCyl` with HU, HB and all six face laws;
* `push_ne_zv`; **`clause3HC_glDiskRigidSections_block`**: the actual `Clause3HC` at `T_s` for every pointed `d`, every positive grade
  `I` and every `s ≠ 0` — empty fibres, fibres of grade zero (`clause3HC_glDiskRigidSections_block_allZero`) and fibres of positive
  grade (`clause3HC_glDiskRigidSections_blockPos`) alike.
-/

open CategoryTheory MonoidalCategory Simplicial StableAdams.SectionedFibrationClassification StableAdams.SectionedFibrationClassification.RigidSubset StableAdams.ConnectiveComplexKTheory StableAdams.SectionedFibrationClassification.GradedTPC
  StableAdams.ConnectiveComplexKTheory.GammaSpaceRigidSections StableAdams.ConnectiveComplexKTheory.GammaBar StableAdams.PolarDeformationRetraction
open StableAdams.ArithmeticFractureSquare.DiskSphere StableAdams.ArithmeticFractureSquare.RigidGLSphereBundle StableAdams.GammaSpaceHomotopyTheory
open StableAdams.ArithmeticFractureSquare.ModP.Et StableAdams.ArithmeticFractureSquare.RigidReedyU.GLTop StableAdams.ArithmeticFractureSquare.FdCoord
open StableAdams.AlgebraicPermutativeCategories StableAdams.AlgebraicPermutativeCategories.GradedPermCat StableAdams.AlgebraicPermutativeCategories.FullDomain StableAdams.AlgebraicPermutativeCategories.EtGamma StableAdams.EtaleHomotopyType
  StableAdams.EtaleHomotopyType.RigidNerveEtaleComparison AnalyticMiddle StableAdams.ConnectiveComplexKTheory.AlgebraMay StableAdams.ConnectiveComplexKTheory.AlgebraMay.RealizedMay
  StableAdams.ConnectiveComplexKTheory.Graded StableAdams.AlgebraicPermutativeCategories.BlockPres

noncomputable section

namespace StableAdams.SectionedFibrationClassification.FracQ

variable {m n : ℕ} (d : StableAdams.GammaSpaceHomotopyTheory.FinPt.of m ⟶ StableAdams.GammaSpaceHomotopyTheory.FinPt.of n) (I : Vec m) {s : Fin (n + 1)} (hs : s ≠ 0)
  (hne : ∃ t, t ≠ 0 ∧ d.toFun t = s)

theorem zero_coll : PieceColl d I hs (zeroRS m) := by
  by_cases h : ∃ u ∈ fA d hs, rJ I u ≠ 0
  · obtain ⟨u, hu, hu0⟩ := h
    exact Or.inl ⟨u, hu, by rw [svF_zero]; exact Finset.notMem_empty u, hu0⟩
  · push Not at h
    exact Or.inr h

theorem coll_of_rCollapse {T : RS m} (hT : T ∈ rCollapse d I (blockRS d s)) : PieceColl d I hs T := by
  obtain ⟨-, h⟩ := rCollapse_rigid d I hs hT
  rcases h with h0 | ⟨t, ht, ht0⟩
  · by_cases h : ∃ u ∈ fA d hs, rJ I u ≠ 0
    · obtain ⟨u, hu, hu0⟩ := h
      exact Or.inl ⟨u, hu, by rw [h0]; exact Finset.notMem_empty u, hu0⟩
    · push Not at h
      exact Or.inr h
  · exact Or.inl ⟨t, (Finset.mem_sdiff.1 ht).1, (Finset.mem_sdiff.1 ht).2, ht0⟩

private theorem HU_piece_map_aux {X B Z E : SSet.{1}} {f f' : X ⟶ B} {r : B ⟶ Z} {g' : X ⟶ Z}
    {H : B ⊗ Δ[1] ⟶ E} {K : Z ⊗ Δ[1] ⟶ E} (e1 : f = f') (e2 : f ≫ r = g')
    (h : (f' ▷ Δ[1]) ≫ H = (g' ▷ Δ[1]) ≫ K) : (f ▷ Δ[1]) ≫ H = ((f ≫ r) ▷ Δ[1]) ≫ K := by
  subst e1 e2
  exact h

attribute [local irreducible] ContArrowCat.internalNerve in
theorem HU_piece_map {T : RS m} (hT : T.carrier ⊆ (blockRS d s).carrier) (hC : PieceColl d I hs T) :
    ((glMayF I).map (incl hT) ▷ Δ[1]) ≫ HU d I hs hne =
      (((glMayF I).map (incl hT) ≫ fretr (blockRS d s) (glMayF I)) ▷ Δ[1]) ≫
        (HB d I hs ≫ (rigData d I hs).ulift.σ) := by
  have e1 := (glMayF_map I (incl hT)).trans (mayMapU_incl I hT)
  have h2 := (glMayF_map I (retr (zeroRS_le m (blockRS d s)))).trans (mayMapU_retr I (zeroRS_le m (blockRS d s)))
  have e2 := (congrArg₂ (· ≫ ·) e1 h2).trans ((dsU_comp _ _).symm.trans (congrArg dsU (low_raise d I hT)))
  have h' : (dsU (raiseP (I := I) hT) ▷ Δ[1]) ≫ HU d I hs hne =
      (dsU (lowP I T) ▷ Δ[1]) ≫ (HB d I hs ≫ (rigData d I hs).ulift.σ) := HU_piece d I hs hne hT hC
  exact HU_piece_map_aux (X := glMayU (I := I) T) (B := glMayU (I := I) (blockRS d s))
    (Z := glMayU (I := I) (zeroRS m)) e1 e2 h'

/-- **HU on the collapse union.** -/
theorem HU_L : ((fUnion d I (blockRS d s) (glMayF I)).ι ▷ Δ[1]) ≫ HU d I hs hne =
    (fUnionRetr d I (blockRS d s) (glMayF I) ▷ Δ[1]) ≫ (HB d I hs ≫ (rigData d I hs).ulift.σ) := by
  ext k ⟨x, a⟩
  change (HU d I hs hne).app k (x.1, a) =
    (HB d I hs ≫ (rigData d I hs).ulift.σ).app k ((fretr (blockRS d s) (glMayF I)).app k x.1, a)
  rcases mem_fUnion_cases d I (blockRS d s) (glMayF I) x.2 with ⟨b, hb⟩ | ⟨T, hT, y, hy⟩
  · rw [← hb]
    exact congrArg (fun φ => φ.app k (b, a))
      (HU_piece_map d I hs hne (zeroRS_le m (blockRS d s)) (zero_coll d I hs))
  · rw [← hy]
    exact congrArg (fun φ => φ.app k (y, a)) (HU_piece_map d I hs hne hT.1.1 (coll_of_rCollapse d I hs hT))

include hs hne in
/-- **Positive-grade clause (3) of `glDiskRigidSections (singularAnalyticRealization 𝟭)` at the block `T_s`**, with nonempty preimage and positive pushed
grade: the actual `Clause3HC`, through the section cylinder over the rigid clause-(3) data. -/
theorem clause3HC_glDiskRigidSections_blockPos (eT : Vtx (singularAnalyticRealization (𝟭 SSet.{0})))
    (hc : ¬ I = zv (StableAdams.GammaSpaceHomotopyTheory.FinPt.of m)) (hc' : ¬ MonoidGamma.push d I = zv (StableAdams.GammaSpaceHomotopyTheory.FinPt.of n)) :
    StableAdams.ArithmeticFractureSquare.RigidReedyU.SecU.Clause3HC (glDiskRigidSections (singularAnalyticRealization (𝟭 SSet.{0})) eT).X d I (blockRS d s) :=
  clause3HC_glDiskRigidSections_of_secCyl d I hs hne eT hc hc' (HU d I hs hne) (HB d I hs) (HU_ι₀ d I hs hne) (HU_ι₁ d I hs hne)
    (HB_ι₀ d I hs) (HB_ι₁ d I hs) (HU_ρ d I hs hne) (HU_L d I hs hne)

include hs in
/-- A fibre point of positive grade makes the pushed grade positive. -/
theorem push_ne_zv {t : Fin (m + 1)} (hdt : d.toFun t = s) (hIt : I.1 t ≠ 0) :
    ¬ MonoidGamma.push d I = zv (StableAdams.GammaSpaceHomotopyTheory.FinPt.of n) := by
  intro h
  have h1 := congrArg (fun a : MonoidGamma.Vec ℕ (StableAdams.GammaSpaceHomotopyTheory.FinPt.of n) => a.1 s) h
  rw [MonoidGamma.push_apply_ne _ _ hs] at h1
  have hle : I.1 t ≤ ∑ u ∈ Finset.univ.filter (fun u => d.toFun u = s), I.1 u :=
    Finset.single_le_sum (f := fun u => I.1 u) (fun _ _ => Nat.zero_le _) (by simp [hdt])
  rw [h1] at hle
  exact hIt (Nat.le_zero.1 hle)

include hs in
/-- **Positive-grade clause (3) of `glDiskRigidSections (singularAnalyticRealization 𝟭)` at every block `T_s`.** -/
theorem clause3HC_glDiskRigidSections_block (eT : Vtx (singularAnalyticRealization (𝟭 SSet.{0}))) (hc : ¬ I = zv (StableAdams.GammaSpaceHomotopyTheory.FinPt.of m)) :
    StableAdams.ArithmeticFractureSquare.RigidReedyU.SecU.Clause3HC (glDiskRigidSections (singularAnalyticRealization (𝟭 SSet.{0})) eT).X d I (blockRS d s) := by
  by_cases hz : ∀ t, d.toFun t = s → I.1 t = 0
  · exact clause3HC_glDiskRigidSections_block_allZero eT d I s hs hc hz
  · push Not at hz
    obtain ⟨t, hdt, hIt⟩ := hz
    have ht0 : t ≠ 0 := fun h => hIt (by subst h; exact I.2)
    exact clause3HC_glDiskRigidSections_blockPos d I hs ⟨t, ht0, hdt⟩ eT hc (push_ne_zv d I hs hdt hIt)

end StableAdams.SectionedFibrationClassification.FracQ
