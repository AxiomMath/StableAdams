module

public import Mathlib.Analysis.CStarAlgebra.Classes
public import Mathlib.Topology.Instances.Matrix
public import StableAdams.LinearAlgebra.Matrix.GeneralLinearGroup.TorusNormalizer
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.Normed.Algebra.GelfandRadius
import Mathlib.Tactic.Basify
import Mathlib.Tactic.ENatToNat
import Mathlib.Tactic.Measurability.Init
import Mathlib.Topology.Algebra.Star.Unitary
import StableAdams.Topology.Algebra.UnitaryGroup.MonomialSemidirectProduct
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Topology of the torus and monomial subgroups

The torus and the monomial group are closed in `(Matrix ι ι ℂ)ˣ`; the unitary group is compact,
hence so are the compact torus and the unitary monomial group. All four subgroups carry the
subspace topology, are topological groups, are metrizable, and satisfy the CGWH convention.
-/

noncomputable section

universe u w

namespace StableAdams.ConnectiveComplexKTheory

open Matrix Topology

variable {ι : Type u} [Fintype ι] [DecidableEq ι]

theorem continuous_entry_units (i j : ι) :
    Continuous fun a : MatGL ι => (a : Matrix ι ι ℂ) i j :=
  (Units.continuous_val : Continuous fun a : MatGL ι => (a : Matrix ι ι ℂ)).matrix_elem i j

theorem isClosed_supportedOn (σ : Equiv.Perm ι) :
    IsClosed {a : MatGL ι | SupportedOn σ (a : Matrix ι ι ℂ)} := by
  have : {a : MatGL ι | SupportedOn σ (a : Matrix ι ι ℂ)} =
      ⋂ i, ⋂ j, ⋂ (_ : i ≠ σ j), {a : MatGL ι | (a : Matrix ι ι ℂ) i j = 0} := by
    ext a; simp [SupportedOn]
  rw [this]
  exact isClosed_iInter fun i => isClosed_iInter fun j => isClosed_iInter fun _ =>
    isClosed_eq (continuous_entry_units i j) continuous_const

theorem isClosed_torus : IsClosed (torus ι : Set (MatGL ι)) := isClosed_supportedOn 1

theorem isClosed_monomial : IsClosed (monomial ι : Set (MatGL ι)) := by
  have : (monomial ι : Set (MatGL ι)) =
      ⋃ σ : Equiv.Perm ι, {a : MatGL ι | SupportedOn σ (a : Matrix ι ι ℂ)} := by
    ext a; simp [mem_monomial_iff]
  rw [this]
  exact isClosed_iUnion_of_finite isClosed_supportedOn

instance : CompactSpace (UG ι) := by
  have hc : IsClosed (unitary (Matrix ι ι ℂ) : Set (Matrix ι ι ℂ)) := isClosed_unitary
  have hK : IsCompact (Set.univ.pi fun _ : ι => Set.univ.pi fun _ : ι => Metric.closedBall (0 : ℂ) 1 :
      Set (Matrix ι ι ℂ)) :=
    isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_closedBall (0 : ℂ) 1
  refine isCompact_iff_compactSpace.mp (hK.of_isClosed_subset hc fun U hU => ?_)
  simp only [Set.mem_pi, Set.mem_univ, true_implies, Metric.mem_closedBall, dist_zero_right]
  exact fun i j => entry_norm_bound_of_unitary hU i j

theorem isClosed_torusU : IsClosed (torusU ι : Set (UG ι)) :=
  isClosed_torus.preimage continuous_uLift

theorem isClosed_monomialU : IsClosed (monomialU ι : Set (UG ι)) :=
  isClosed_monomial.preimage continuous_uLift

instance : CompactSpace (torusU ι) := isCompact_iff_compactSpace.mp isClosed_torusU.isCompact

instance : CompactSpace (monomialU ι) :=
  isCompact_iff_compactSpace.mp isClosed_monomialU.isCompact

open scoped Matrix.Norms.L2Operator in
instance : TopologicalSpace.MetrizableSpace (MatGL ι) :=
  Units.isOpenEmbedding_val.isEmbedding.metrizableSpace

open scoped Matrix.Norms.L2Operator in
instance : TopologicalSpace.MetrizableSpace (UG ι) := inferInstance

instance : TopologicalSpace.MetrizableSpace (torus ι) := IsEmbedding.subtypeVal.metrizableSpace
instance : TopologicalSpace.MetrizableSpace (monomial ι) := IsEmbedding.subtypeVal.metrizableSpace
instance : TopologicalSpace.MetrizableSpace (torusU ι) := IsEmbedding.subtypeVal.metrizableSpace
instance : TopologicalSpace.MetrizableSpace (monomialU ι) := IsEmbedding.subtypeVal.metrizableSpace

end StableAdams.ConnectiveComplexKTheory
