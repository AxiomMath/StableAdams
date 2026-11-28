module

public import Mathlib.Topology.Algebra.Group.Units
public import Mathlib.Topology.Algebra.Star.Unitary
public import StableAdams.AlgebraicTopology.BarConstruction.SingularBar.TopologicalGroup
public import StableAdams.AlgebraicTopology.BarConstruction.Shapiro.Transfer
public import StableAdams.Topology.Algebra.UnitaryGroup.TorusMonomialTopology
public import StableAdams.Analysis.Matrix.PolarDecomposition.CGWHTopology
import Mathlib.Analysis.Normed.Algebra.GelfandRadius
import Mathlib.Tactic.Measurability.Init
import StableAdams.AlgebraicTopology.BarConstruction.SingularBar.RationalHomologyInvariance
import StableAdams.AlgebraicTopology.BarConstruction.SingularBar.TopologicalGroupProduct
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The base clause of the rational normalizer comparison

The base map `B_sing N_n → B_sing GL_n` (induced by the inclusion `N_n ⊂ GL_n`) is a rational homology
isomorphism if and only if the compact map `B_sing N_n^c → B_sing U(n)` is: in the strictly
commuting square of inclusion-induced bar maps, both polar comparisons
`B_sing N_n^c → B_sing N_n` and `B_sing U(n) → B_sing GL_n` are rational homology isomorphisms. For
`n ≤ 1` every invertible (resp. unitary) matrix is monomial, so both maps are isomorphisms of
simplicial sets.
-/

noncomputable section

open CategoryTheory StableAdams.PolarDeformationRetraction

namespace StableAdams.ConnectiveComplexKTheory

/-- The compact base comparison `B_sing N_n^c → B_sing U(n)`. -/
abbrev compactNormalizerBarMap (n : ℕ) : singBar (monomialU (Fin n)) ⟶ singBar (U n) :=
  singBarMap (monomialU (Fin n)).subtype continuous_subtype_val

/-- The base comparison `B_sing N_n → B_sing GL_n`. -/
abbrev normalizerBarMap (n : ℕ) : singBar (monomial (Fin n)) ⟶ singBar (MatrixUnits n) :=
  singBarMap (monomial (Fin n)).subtype continuous_subtype_val

/-- **Reduction to the compact case.** -/
theorem isIso_homology_normalizerBarMap_iff (n k : ℕ) :
    IsIso (SSet.homologyMap (normalizerBarMap n) ratCoeff k) ↔
      IsIso (SSet.homologyMap (compactNormalizerBarMap n) ratCoeff k) := by
  have hsq := congrArg (fun f => SSet.homologyMap f ratCoeff k) (monomial_unitary_bar_square n)
  simp only [SSet.homologyMap_comp] at hsq
  have hu := isIso_homologyMap_unitaryBarComparison n k
  have hm := isIso_homologyMap_monomialBarComparison n k
  constructor
  · intro h
    have : IsIso (SSet.homologyMap (compactNormalizerBarMap n) ratCoeff k ≫
        SSet.homologyMap (unitaryBarComparison n) ratCoeff k) := by
      rw [hsq]; infer_instance
    exact IsIso.of_isIso_comp_right _ (SSet.homologyMap (unitaryBarComparison n) ratCoeff k)
  · intro h
    have : IsIso (SSet.homologyMap (monomialBarComparison n) ratCoeff k ≫
        SSet.homologyMap (normalizerBarMap n) ratCoeff k) := by
      rw [← hsq]; infer_instance
    exact IsIso.of_isIso_comp_left (SSet.homologyMap (monomialBarComparison n) ratCoeff k) _

theorem monomial_eq_top_of_subsingleton {ι : Type} [Fintype ι] [DecidableEq ι] [Subsingleton ι] :
    monomial ι = ⊤ :=
  eq_top_iff.2 fun a _ => ⟨1, fun i j h => absurd (Subsingleton.elim i j) h⟩

/-- The inclusion of a subgroup equal to `⊤` induces an isomorphism of selected bars. -/
theorem isIso_singBarMap_subtype_of_eq_top {G : Type} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [SequentialSpace G] [T2Space G] (S : Subgroup G) [SequentialSpace S]
    (h : S = ⊤) : IsIso (singBarMap S.subtype continuous_subtype_val) := by
  let e : S ≃* G := (MulEquiv.subgroupCongr h).trans Subgroup.topEquiv
  have he : Continuous e := continuous_subtype_val
  have he' : Continuous e.symm := by
    change Continuous fun g : G => (⟨g, h ▸ Subgroup.mem_top g⟩ : S)
    exact continuous_id.subtype_mk _
  have : singBarMap S.subtype continuous_subtype_val = (singBarIsoOfMulEquiv e he he').hom :=
    singBarMap_congr (by ext; rfl) _ _
  rw [this]
  infer_instance

end StableAdams.ConnectiveComplexKTheory
