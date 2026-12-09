module

public import StableAdams.AlgebraicTopology.Completion.Rational.Convergence.UnitHomologyDegreeThree
public import StableAdams.AlgebraicTopology.Completion.Rational.Convergence.FirstStagePathPullback
public import StableAdams.AlgebraicTopology.Completion.Rational.Convergence.UnitHomologyInjective
public import StableAdams.AlgebraicTopology.Completion.Rational.Convergence.StageSquare
import Mathlib.Algebra.Order.Star.Int
import Mathlib.CategoryTheory.EffectiveEpi.Comp
import Mathlib.CategoryTheory.ExtremalEpi
import StableAdams.AlgebraicTopology.Completion.Rational.Convergence.UnitHomologyEpiIff
import StableAdams.AlgebraicTopology.Completion.NormalizedConnectivity.UniformBound
import StableAdams.AlgebraicTopology.Completion.StableRange.Connectivity
import StableAdams.AlgebraicTopology.Completion.StableRange.ConnectivityNextDegree
import StableAdams.AlgebraicTopology.Completion.Rational.Convergence.HigherStageInjective
import StableAdams.AlgebraicTopology.SimplicialModule.MappingSpace.HornModuleContractible
import StableAdams.AlgebraicTopology.SimplicialModule.MappingSpace.HornRestrictionSurjective
import StableAdams.AlgebraicTopology.Completion.Rational.Convergence.TransgressionLinearSquare
import StableAdams.AlgebraicTopology.Completion.Rational.Convergence.TransgressionMetastable
import StableAdams.AlgebraicTopology.SimplicialModule.MappingSpace.RelativeConnectivity
import StableAdams.AlgebraicTopology.Completion.NormalizedConnectivity.SharpGrowth
import StableAdams.AlgebraicTopology.Completion.Rational.Convergence.FirstStageStableRange
import StableAdams.AlgebraicTopology.ModelCategory.KanQuillen.VertexSurjective
import StableAdams.AlgebraicTopology.SimplicialModule.HomotopyGroup.ArbitraryVertex
import StableAdams.AlgebraicTopology.SimplicialSet.KanComplex.Contractible
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The Tot tower in the sharp range

For `Y : SSet.{u}` with a vertex and `H_k(Y; Qu) = 0` for `k ≤ c`, `1 ≤ c` (`Qu = ULift ℚ`), using the
sharp growth (`N^{m+1}` acyclic below `(m+2)(c+1)`):

* `epi_homologyMap_totDelta_sharp`: `δ : Tot_0 Z ⟶ U N¹` is onto on `H_m(−; ℚ)` for `1 ≤ m ≤ 4c + 3`;
* `mono_homologyMap_totSSucc_zero_sharp`: `Tot_1 Z ⟶ Tot_0 Z` is injective on `H_n(−; ℚ)` for
  `1 ≤ n ≤ 3c + 1`;
* `mono_homologyMap_totSSucc_succ_sharp_of_epi`: `Tot_{t+2} Z ⟶ Tot_{t+1} Z` is injective on
  `H_n(−; ℚ)` for `1 ≤ n ≤ (t+4)c + 1`, given that `stageBot` is onto on `H_{n+1}(−; ℚ)` (explicit
  hypothesis, the cross-effect input), and `mono_homologyMap_totSSucc_succ_sharp_all`: with no
  hypothesis for `1 ≤ n ≤ (t+3)c`;
* **`isIso_homologyMap_ratCompletionUnit_three_c`**: the rational completion unit `Y ⟶ ℚ_∞ Y` is an
  isomorphism on `H_n(−; ℚ)` for every `n ≤ 3c`.

This is a statement for `ULift ℚ` coefficients (characteristic zero); it is not claimed hR-only.
-/

open CategoryTheory Limits Simplicial Opposite AlgebraicTopology HomotopicalAlgebra

universe u

noncomputable section

namespace StableAdams.ArithmeticFractureSquare.BKCompleteness.StageTwo

open SSet SSet.modelCategoryQuillen StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.KanQuillen StableAdams.ArithmeticFractureSquare.SimplicialModel
  StableAdams.ArithmeticFractureSquare.BKCompleteness.Normalized StableAdams.ArithmeticFractureSquare.Reedy.AffineResolution StableAdams.ArithmeticFractureSquare.Affine
  StableAdams.ArithmeticFractureSquare.MonadResolution StableAdams.ArithmeticFractureSquare.BKRational StableAdams.ArithmeticFractureSquare.Totalization
  StableAdams.ArithmeticFractureSquare.SimplicialModel.AffineFree StableAdams.ArithmeticFractureSquare.SphereDegree StableAdams.ArithmeticFractureSquare.BKCompleteness
  StableAdams.ArithmeticFractureSquare.BKCompleteness.StableRange StableAdams.ArithmeticFractureSquare.BKCompleteness.ProConvergence
  StableAdams.ArithmeticFractureSquare.BKCompleteness.Base StableAdams.ArithmeticFractureSquare.BKCompleteness.HomologyConvergence
  StableAdams.ArithmeticFractureSquare.Reedy

variable (Y : SSet.{u}) (y₀ : Y _⦋0⦌) {c : ℕ}
  (hY : ∀ k ≤ c, Subsingleton ((moore (V Qu.{u} Y)).homology k))
include y₀ hY

/-- **`δ` is onto on `H_m(−; ℚ)` for `1 ≤ m ≤ 4c + 3`.** -/
theorem epi_homologyMap_totDelta_sharp (m : ℕ) (hm1 : 1 ≤ m) (hm : m ≤ 4 * c + 3) :
    Epi (SSet.homologyMap (totDelta (LQ Y y₀)) QMod.{u} m) := by
  have hN : ∀ k ≤ 2 * c + 1, Subsingleton ((moore (NN (LQ Y y₀))).homology k) := fun k hk =>
    normalizedGrowth_sharp Qu_surj Y y₀ c hY 0 k (by omega)
  have hfac : totDelta (LQ Y y₀) = ev0T ≫ jQ Y y₀ ≫ Umap (prj (LQ Y y₀)) := by
    rw [← resolution_δ_zero_comp]
    rfl
  have hψ : Function.Surjective (HM (prj (LQ Y y₀)) m) := by
    intro x
    refine ⟨HM (normι (LQ Y y₀) 0) m x, ?_⟩
    have := congrArg (fun f => (HomologicalComplex.homologyMap
      ((normalizedMooreComplex (ModuleCat.{u} Qu.{u})).map f) m).hom x)
      (normι_normProj (LQ Y y₀) 0)
    simpa only [Functor.map_comp, HomologicalComplex.homologyMap_comp, ModuleCat.hom_comp,
      LinearMap.comp_apply, CategoryTheory.Functor.map_id, HomologicalComplex.homologyMap_id,
      ModuleCat.hom_id, LinearMap.id_apply] using this
  have hj := epi_homologyMap_jW_comp_stable ((ZQ Y).obj ⦋0⦌) (w₀Q Y y₀) (NN (LQ Y y₀)) (2 * c + 1)
    hN (prj (LQ Y y₀)) m hm1 (by omega) hψ
  have hev : IsIso (ev0T (Z := ZQ Y)) := by
    have : IsIso (BKCompleteness.mapSEval ((ZQ Y).obj ⦋0⦌)) :=
      (BKCompleteness.mapSZeroIso _).isIso_hom
    infer_instance
  rw [hfac, SSet.homologyMap_comp]
  have := HomologyConvergence.isIso_homologyMap_of_isIso (ev0T (Z := ZQ Y)) QMod.{u} m
  have hj' : Epi (SSet.homologyMap (jQ Y y₀ ≫ Umap (prj (LQ Y y₀))) QMod.{u} m) := hj
  exact epi_comp _ _

/-- **`Tot_1 Z ⟶ Tot_0 Z` is injective on `H_n(−; ℚ)` for `1 ≤ n ≤ 3c + 1`.** -/
theorem mono_homologyMap_totSSucc_zero_sharp (hc : 1 ≤ c) (n : ℕ) (hn1 : 1 ≤ n)
    (hn : n ≤ 3 * c + 1) :
    Mono (SSet.homologyMap ((BKCompleteness.totSSucc 0).app (ZQ Y)) QMod.{u} n) := by
  have hY1 : ∀ k ≤ 1, Subsingleton ((moore (V Qu.{u} Y)).homology k) := fun k hk => hY k (by omega)
  have hN : ∀ k ≤ 2 * c + 1, Subsingleton ((moore (NN (LQ Y y₀))).homology k) := fun k hk =>
    normalizedGrowth_sharp Qu_surj Y y₀ c hY 0 k (by omega)
  have : Fibration ((BKCompleteness.totSSucc 0).app (ZQ Y)) :=
    (BKCompleteness.totSSucc_fibration (BKCompleteness.reedyFib_of_linear (LQ Y y₀)) 0).2
  have hM0 : Subsingleton ((moore ((LQ Y y₀).M 0)).homology 0) :=
    normalized_zero_vanishing (R := Qu.{u}) y₀ (c := 1) hY1 0 (by omega)
  let N := NN (LQ Y y₀)
  have hsurj := pq_surjective N (hN 0 (Nat.zero_le _))
  have hK : ∀ k, k + 1 ≤ 2 * c + 1 → Subsingleton ((moore (kerObj (pq N))).homology k) := by
    intro k hk
    have := subsingleton_π_loop N k (fun j hj => hN j (by omega)) (zeroV _)
    rcases k with _ | k
    · exact ((Milnor.π0Equiv (zeroV (ΩN N))).trans (piZeroEquiv (ΩN N))).symm.subsingleton
    · exact (vertexEquiv (ΩN N) k (zeroV _)).symm.subsingleton
  let e := BKCompleteness.tot0ModIso (LQ Y y₀)
  let x₀ := e.inv.app _ (zeroV _)
  exact mono_homologyMap_of_linearPullback_range Qu.{u} ((BKCompleteness.totSSucc 0).app (ZQ Y))
    (pq N) (totPhi (LQ Y y₀)) (totDelta (LQ Y y₀)) (tot_isPullback (LQ Y y₀)) hsurj
    (fun b hb => subsingleton_NH_P0 Qu.{u} N b hb) (2 * c + 1) (by omega) hK
    (fun M a ha1 ha => subsingleton_homology_U N (2 * c + 1) hN M a ha1 ha) c
    (subsingleton_homology_tot0_stable Y y₀ hc hY) n hn1 (by omega) (by omega) x₀
    (fun y _ => exists_edge_of_iso e hM0 x₀ y)
    (epi_homologyMap_totDelta_sharp Y y₀ hY (n + 1) (by omega) (by omega))

/-- **`Tot_{t+2} Z ⟶ Tot_{t+1} Z` is injective on `H_n(−; ℚ)` for `1 ≤ n ≤ (t+4)c + 1`**, given
that `stageBot` is onto on `H_{n+1}(−; ℚ)` (the cross-effect input, assumed here). -/
theorem mono_homologyMap_totSSucc_succ_sharp_of_epi (hc : 1 ≤ c) (t n : ℕ) (hn1 : 1 ≤ n)
    (hn : n ≤ (t + 4) * c + 1)
    (hδ : Epi (SSet.homologyMap (stageBot (LQ Y y₀) t) QMod.{u} (n + 1))) :
    Mono (SSet.homologyMap ((totSSucc (t + 1)).app (ZQ Y)) QMod.{u} n) := by
  let L := LQ Y y₀
  let N := normS L (t + 1)
  have : Fibration ((totSSucc (t + 1)).app (ZQ Y)) :=
    (totSSucc_fibration (reedyFib_of_linear L) (t + 1)).2
  let _ := totS_kanComplex (reedyFib_of_linear L) (t + 1)
  have hN : ∀ j ≤ (t + 3) * c + t + 2, Subsingleton ((moore N).homology j) := fun j hj =>
    normalizedGrowth_sharp Qu_surj Y y₀ c hY (t + 1) j (by nlinarith)
  have hsurjV := surjective_vertex_totSSucc_Qu Y y₀ c hc hY (t + 1)
  obtain ⟨⟨x₀⟩, h0, -⟩ := totS_connected_Qu Y y₀ hc hY (t + 1)
  exact mono_homologyMap_of_linearSquare_range Qu.{u} ((totSSucc (t + 1)).app (ZQ Y))
    (hornRes N t) (stageTop L t) (stageBot L t) (stage_square_comm L t)
    (fun b y y' hy => isIso_nH_of_bijective Qu.{u} b _
      (stage_fibre_bijective_of_surj L t hsurjV y y' hy))
    (fun r => hornRes_surjective N t (hN (t + 1) (by nlinarith)) r)
    (fun b hb => subsingleton_NH_hornMod N (t + 1) b hb) ((t + 3) * c + 1) (by nlinarith)
    (fun k hk => subsingleton_moore_kerHornRes N t k (fun j hj => hN j (by omega)))
    (fun M a ha1 ha => subsingleton_homology_relMod_sharp_Qu Y y₀ hY t M a ha1 ha) c
    (fun M a ha1 ha => subsingleton_homology_totS_Qu Y y₀ hc hY (t + 1) M a ha1 ha)
    n hn1 (by nlinarith) (by nlinarith) x₀
    (fun y _ => exists_edge_of_subsingleton_π₀ h0 x₀ y) hδ

/-- **`Tot_{t+2} Z ⟶ Tot_{t+1} Z` is injective on `H_n(−; ℚ)` for `1 ≤ n ≤ (t+3)c`**, with no
further hypothesis. -/
theorem mono_homologyMap_totSSucc_succ_sharp_all (hc : 1 ≤ c) (t n : ℕ) (hn1 : 1 ≤ n)
    (hn : n ≤ (t + 3) * c) :
    Mono (SSet.homologyMap ((totSSucc (t + 1)).app (ZQ Y)) QMod.{u} n) := by
  refine mono_homologyMap_totSSucc_succ_sharp_of_epi Y y₀ hY hc t n hn1 (by nlinarith) ?_
  have := subsingleton_homology_relMod_sharp_Qu Y y₀ hY t QMod.{u} (n + 1) (by omega) (by omega)
  exact (ModuleCat.epi_iff_surjective _).2 fun _ => ⟨0, Subsingleton.elim _ _⟩

/-- **`Tot_{s+1} Z ⟶ Tot_0 Z` is injective on `H_n(−; ℚ)` for `1 ≤ n ≤ 3c`.** -/
theorem mono_homologyMap_totSRestr_three_c (hc : 1 ≤ c) (n : ℕ) (hn1 : 1 ≤ n) (hn : n ≤ 3 * c)
    (s : ℕ) :
    Mono (SSet.homologyMap ((totSRestr (Nat.zero_le (s + 1))).app (ZQ Y)) QMod.{u} n) := by
  induction s with
  | zero => exact mono_homologyMap_totSSucc_zero_sharp Y y₀ hY hc n hn1 (by omega)
  | succ s ih =>
    have hr : (totSRestr (Nat.zero_le (s + 1 + 1))).app (ZQ Y) =
        (totSSucc (s + 1)).app (ZQ Y) ≫ (totSRestr (Nat.zero_le (s + 1))).app (ZQ Y) := rfl
    rw [hr, SSet.homologyMap_comp]
    have := mono_homologyMap_totSSucc_succ_sharp_all Y y₀ hY hc s n hn1 (by nlinarith)
    exact mono_comp _ _

/-- **`H_n(ev₀ : ℚ_∞ Y ⟶ A_ℚ Y; ℚ)` is injective for `n ≤ 3c`.** -/
theorem mono_homologyMap_totEv0_three_c (hc : 1 ≤ c) (n : ℕ) (hn : n ≤ 3 * c) :
    Mono (SSet.homologyMap (totEv0 (resolution AQ.{u} Y)) QMod.{u} n) := by
  have hY1 : ∀ k ≤ 1, Subsingleton ((moore (V Qu.{u} Y)).homology k) := fun k hk => hY k (by omega)
  rcases Nat.lt_or_ge n 3 with h3 | h3
  · exact (epi_homologyMap_ratCompletionUnit_iff Y n).1
      (epi_homologyMap_ratCompletionUnit_of_le_two Y y₀ hY1 n (by omega))
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  exact (mono_totEv0_iff_mono_totSRestr Y y₀ hY1 (m + 1) (m + 1) (by omega)).2
    (mono_homologyMap_totSRestr_three_c Y y₀ hY hc (m + 1) (by omega) hn m)

/-- **The rational completion unit is onto on `H_n(−; ℚ)` for `n ≤ 3c`.** -/
theorem epi_homologyMap_ratCompletionUnit_three_c (hc : 1 ≤ c) (n : ℕ) (hn : n ≤ 3 * c) :
    Epi (SSet.homologyMap (ratCompletionUnit Y) QMod.{u} n) :=
  (epi_homologyMap_ratCompletionUnit_iff Y n).2 (mono_homologyMap_totEv0_three_c Y y₀ hY hc n hn)

/-- **The rational completion unit is an isomorphism on `H_n(−; ℚ)` for `n ≤ 3c`.** -/
theorem isIso_homologyMap_ratCompletionUnit_three_c (hc : 1 ≤ c) (n : ℕ) (hn : n ≤ 3 * c) :
    IsIso (SSet.homologyMap (ratCompletionUnit Y) QMod.{u} n) := by
  have := epi_homologyMap_ratCompletionUnit_three_c Y y₀ hY hc n hn
  exact isIso_of_mono_of_epi _

end StableAdams.ArithmeticFractureSquare.BKCompleteness.StageTwo
