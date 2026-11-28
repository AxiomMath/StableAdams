module

public import StableAdams.AlgebraicTopology.AdamsConjecture.GradedPermutative.ConstantSymmetry
public import StableAdams.AlgebraicTopology.AdamsConjecture.GradedPermutative.ComplexPoints.SphereCategories
import StableAdams.AlgebraicTopology.AdamsConjecture.SphereScheme.PermutativeModel.ConstantSymmetryLabels
import StableAdams.Topology.Compactness.CompactlyGenerated.Kification
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The graded May hypotheses for the actual realized sphere categories

* `valueUnitInversion_of_continuousInv`: for a monoid that is a group with continuous inversion, the
  value-unit inversion condition `ValueUnitInversion` (continuity of inversion on the
  k-ified value-subspace units `U_v`) holds. Hence it holds for every analytic group `G_n(ℂ)^{an}`
  of the systems `(E, N)` and `(D, GL)` (`realizedEN_vui`, `realizedDGL_vui`), in every degree.
* `constantSymmetry_of_constSymm`: algebraic constant symmetry labels (`ConstSymm`, the block-swap
  permutation sections) realize to `GradedTPC.ConstantSymmetry`; hence it holds for the
  realized category of `(D, GL)` (`realizedDGL_constSym`).
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
  Opposite Topology StableAdams.SectionedFibrationClassification

namespace StableAdams.AlgebraicPermutativeCategories

noncomputable section

/-! ### Value-unit inversion -/

/-- Inversion is continuous on the k-ified value units of a group with continuous inversion. -/
theorem valueUnitInversion_of_continuousInv (M : Type) [Group M] [TopologicalSpace M] [ContinuousInv M] :
    ValueUnitInversion M := by
  unfold ValueUnitInversion
  let t : TopologicalSpace Mˣ := TopologicalSpace.induced (Units.val : Mˣ → M) inferInstance
  have h : @Continuous Mˣ Mˣ t t (fun a => a⁻¹) := by
    refine continuous_induced_rng.2 ?_
    have : (Units.val ∘ fun a : Mˣ => a⁻¹) = (fun m : M => m⁻¹) ∘ Units.val := by
      funext a; simp [Units.val_inv_eq_inv_val]
    rw [this]
    exact continuous_inv.comp continuous_induced_dom
  exact @StableAdams.MatrixPolarDecomposition.TopologyFrontier.kification_map_continuous Mˣ Mˣ t t ⟨_, h⟩

/-! ### Constant symmetry -/

namespace BlockPres

open GradedPermCat

variable {P : GradedPermCat (Over SpecC)} (B : BlockPres P)

/-- The analytic symmetry lift is the constant label. -/
theorem sigAn_constSymm (h : ConstSymm P) {i j : ℕ} {s : SimplexCategoryᵒᵖ} (x : P.XP i s) (y : P.XP j s) :
    sigAn x y = (ptE _).symm (h.s i j) := by
  apply (ptE _).injective
  rw [sigAn, ptE_symm_apply, ptE_symm_apply, h.sig_eq, toUnit_unit', Category.id_comp]

/-- The realized symmetry lift is the constant label. -/
theorem sigR_constSymm (h : ConstSymm P) {i j : ℕ} (x : B.Xr i) (y : B.Xr j) :
    B.sigR i j x y = (ptE _).symm (h.s i j) := by
  obtain ⟨s, t, x, y, rfl, rfl⟩ := common2 (B := B) x y
  rw [sigR_mk, sigAn_constSymm]

end BlockPres

/-- Algebraic constant symmetry labels give the constant symmetry of the realization. -/
theorem constantSymmetry_of_constSymm {P : GradedPermCat (Over SpecC)} (B : BlockPres P) (hG : GroupConds P)
    (h : ConstSymm P) : (realizedData B hG).toGradedTPC.ConstantSymmetry :=
  ⟨fun i j => (show (P.GP (i + j))ˣ from toUnits ((GradedPermCat.ptE _).symm (h.s i j))),
    fun i j x y => B.sigR_constSymm h x y⟩

theorem realizedDGL_constSym : realizedDGL.ConstantSymmetry :=
  constantSymmetry_of_constSymm dglBlock dglGroupConds (constSymm_DGL SpecC)

/-! ### Value-unit inversion for the actual analytic groups -/

theorem realizedEN_vui (k : ℕ) : ValueUnitInversion (realizedEN.G k) :=
  valueUnitInversion_of_continuousInv (PEN.GP k)

theorem realizedDGL_vui (k : ℕ) : ValueUnitInversion (realizedDGL.G k) :=
  valueUnitInversion_of_continuousInv (PDGL.GP k)

end

end StableAdams.AlgebraicPermutativeCategories
