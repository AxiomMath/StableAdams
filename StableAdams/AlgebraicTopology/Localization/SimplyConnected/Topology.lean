module

public import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
public import StableAdams.AlgebraicTopology.Localization.SphereDegreeGenerator.Basic
import Mathlib.Tactic.TypeStar
import StableAdams.Topology.CWComplex.HomotopyType.Attachment
import StableAdams.AlgebraicTopology.Localization.SphereDegreeGenerator.LocalityAndConnectivity
import StableAdams.AlgebraicTopology.Localization.SimplyConnected.CellAttachment
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Point-set and homotopy properties of the strict localization `L_S X`

All clauses of `strict_localization_unit_properties` except the homology clause,
which is `StableAdams.ArithmeticFractureSquare.StrictLocalization.isIso_homology_eta`:

* every stage inclusion is an actual attachment of finite relative CW pairs of cell dimensions
  `≥ 2` (`isHighCatAttachStep_stageIncl`), so the attachment interface gives closed inclusions,
  Hausdorff topology, compact smallness and pointed CW homotopy type of `L_S X`
  (`cw_closed_sequential_attachment_topology_cat`, `hasPointedCWType_colim_catAttachSteps`),
  and simple connectivity persists to the colimit (`cw_high_cell_connectivity_colim_cat`);
* locality: a pointed map `A_j → L_S X` factors through a stage `X_r` by compactness; the
  factorization is pointed because the stages embed; it extends over `B_j` in `X_{r+1}` (a
  nonzero map by its own cell, the zero map by zero, `SphereDegree.exists_extension`); the
  generator test (`generator_rlp_iff_isSLocalHigh`) converts the lifting property to locality.
-/

open CategoryTheory Topology Set
open StableAdams.ArithmeticFractureSquare.SphereDegree StableAdams.ArithmeticFractureSquare.CWCat StableAdams.ArithmeticFractureSquare.CWHEP StableAdams.ArithmeticFractureSquare.NDR
  StableAdams.ArithmeticFractureSquare.Telescope

noncomputable section

universe u

namespace StableAdams.ArithmeticFractureSquare.StrictLocalization

variable (S : Submonoid ℤ) (X : PtSp.{u})

/-! ### Compact smallness -/

/-- **Maps from compact spaces into `L_S X` factor continuously through a stage.** -/
theorem exists_factor_lsStage {K : Type*} [TopologicalSpace K] [CompactSpace K]
    (g : C(K, LS.{u} S X)) : ∃ (r : ℕ) (h : C(K, Xr.{u} S X r)), (lsStage.{u} S X r).comp h = g :=
  colim_exists_factor _ (isClosedEmbedding_stageIncl.{u} S X)
    (fun r => (isCatAttachStep_stageIncl.{u} S X r).props.2.1) g

/-! ### Simple connectivity -/

/-- **`L_S X` is simply connected** when `X` is. -/
theorem simplyConnectedSpace_LS [SimplyConnectedSpace X.carrier] :
    SimplyConnectedSpace (LS.{u} S X) :=
  (cw_high_cell_connectivity_colim_cat (stageIncl.{u} S X)
    (isHighCatAttachStep_stageIncl.{u} S X)).2 (inferInstanceAs (SimplyConnectedSpace X.carrier))

/-! ### Hausdorff topology and CW homotopy type -/

/-- **`L_S X` is Hausdorff** when `X` is. -/
theorem t2Space_LS [T2Space X.carrier] : T2Space (LS.{u} S X) :=
  (cw_closed_sequential_attachment_topology_cat.{u, u} (stageIncl.{u} S X)
    (isCatAttachStep_stageIncl.{u} S X)).2.2.2.1 (inferInstanceAs (T2Space X.carrier))

/-- **`L_S X` has pointed Hausdorff CW homotopy type and is well-pointed**, for a well-pointed `X`
of pointed Hausdorff CW homotopy type. -/
theorem hasPointedCWType_LS (hX : IsClosedHEP.{u} ({X.base} : Set X.carrier))
    (hXc : HasPointedCWType X.carrier X.base) :
    HasPointedCWType (LS.{u} S X) (lsBase.{u} S X) ∧
      IsClosedHEP.{u} ({lsBase.{u} S X} : Set (LS.{u} S X)) :=
  hasPointedCWType_colim_catAttachSteps (stageIncl.{u} S X) (isCatAttachStep_stageIncl.{u} S X)
    X.base hX hXc

/-! ### Locality -/

/-- **Right lifting property of `L_S X` against `J`.** -/
theorem lsBase_rlp (j : JIdx S) (a : C(JIdx.A.{u} j, LS.{u} S X))
    (ha : a (JIdx.aBase.{u} j) = lsBase.{u} S X) :
    ∃ e : C(JIdx.Bj.{u} j, LS.{u} S X), e.comp (J.{u} S j) = a := by
  obtain ⟨r, b, hb⟩ := exists_factor_lsStage.{u} S X a
  have hb0 : b (JIdx.aBase.{u} j) = (stageSp.{u} S X r).base := by
    apply (isClosedEmbedding_lsStage.{u} S X r).injective
    rw [lsStage_base]
    exact (DFunLike.congr_fun hb _).trans ha
  obtain ⟨e, he, -⟩ := exists_extension.{u} S (stageSp.{u} S X r).base j b hb0
  refine ⟨(lsStage.{u} S X (r + 1)).comp e, ?_⟩
  refine ContinuousMap.ext fun z => ?_
  have h1 : e (J.{u} S j z) = stageIncl.{u} S X r (b z) := DFunLike.congr_fun he z
  change lsStage.{u} S X (r + 1) (e (J.{u} S j z)) = a z
  rw [h1, ← DFunLike.congr_fun hb z]
  exact DFunLike.congr_fun (lsStage_comp_stageIncl.{u} S X r) (b z)

/-- **`L_S X` is `S`-local in higher degrees**, for every pointed `X`. -/
theorem isSLocalHigh_LS : IsSLocalHigh S (lsBase.{u} S X) :=
  (SphereDegreeGen.generator_rlp_iff_isSLocalHigh.{u, u} S (lsBase.{u} S X)).1
    (lsBase_rlp.{u} S X)

end StableAdams.ArithmeticFractureSquare.StrictLocalization
