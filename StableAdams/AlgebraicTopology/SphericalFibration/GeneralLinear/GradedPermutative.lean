module

public import StableAdams.AlgebraicTopology.SphericalFibration.GeneralLinear.ContinuousPermutative
public import StableAdams.Topology.Algebra.UnitaryGroup.WellPointed
public import StableAdams.CategoryTheory.Monoidal.Permutative.GradedTopological
import StableAdams.Analysis.Matrix.PolarDecomposition.CGWHTopology
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The general-linear graded topological permutative category

`glTPC : GradedTPC` packages the general-linear category `GL^top(ℂ, 𝕊)`
in the `StableAdams.SectionedFibrationClassification.GradedTPC` conventions:
`X i = 𝕊^i` (a point for `i = 0`), `G i = GL_i(ℂ)` (trivial for `i = 0`), the right action
`x · a = a⁻¹ x`, the block smash and block sum, nondegenerate basepoints and units
(`hasHEPk_ptX`, `hasHEPk_one_GL`) and the constant block-transposition symmetry labels.

* `glTPC_constantSymmetry`: the symmetry labels are constant on grades.
-/

noncomputable section

open StableAdams.PolarDeformationRetraction OnePoint Matrix StableAdams.SectionedFibrationClassification Topology

namespace StableAdams.ConnectiveComplexKTheory.Graded

instance : Subsingleton (MatrixUnits 0) :=
  ⟨fun a b => Units.ext (Subsingleton.elim _ _)⟩

/-- `Mor ≃ₜ ∐ Xⁱ ×_k G_i`. -/
def morEquivG : GMor ≃ₜ Σ i, KSpace (SphX i × MatrixUnits i) where
  toFun m := ⟨m.1, m.2⟩
  invFun m := ⟨m.1, m.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := continuous_sigma_iff.2 fun i =>
    continuous_sigmaMk.comp (kspaceHomeomorph (SphX i × MatrixUnits i)).symm.continuous
  continuous_invFun := continuous_sigma_iff.2 fun i =>
    continuous_sigmaMk.comp (kspaceHomeomorph (SphX i × MatrixUnits i)).continuous

theorem collapse_left_aux (i j : ℕ) (y : SphX j) (hi : 0 < i) (hj : 0 < j) :
    tXs (ptX i) y = ptX (i + j) :=
  Subtype.ext (by
    change csSmash i j ((ptX i).1, y.1) = (ptX (i + j)).1
    rw [ptX_pos hi, csSmash_infty_left, ptX_pos (by omega)])

theorem collapse_right_aux (i j : ℕ) (x : SphX i) (hi : 0 < i) (hj : 0 < j) :
    tXs x (ptX j) = ptX (i + j) :=
  Subtype.ext (by
    change csSmash i j (x.1, (ptX j).1) = (ptX (i + j)).1
    rw [ptX_pos hj, csSmash_infty_right, ptX_pos (by omega)])

/-- **The general-linear graded topological permutative category `GL^top(ℂ, 𝕊)`.** -/
def glTPC : GradedTPC.{0} where
  toContPermCat := glContPermCat
  X := SphX
  G := MatrixUnits
  pt := ptX
  hep_pt := hasHEPk_ptX
  hep_one := hasHEPk_one_GL
  subsingleton_X_zero := inferInstance
  subsingleton_G_zero := inferInstance
  continuous_mul i := (continuous_mul (M := MatrixUnits i)).comp continuous_kspace_val
  act _ x a := actX x a
  act_one _ x := actX_one x
  act_mul _ x a b := actX_mul x a b
  continuous_act i := (continuous_actX i).comp continuous_kspace_val
  obEquiv := Homeomorph.refl _
  morEquiv := morEquivG
  src_eq _ := rfl
  tgt_eq _ := rfl
  ident_eq _ := rfl
  comp_eq _ _ _ _ := rfl
  tX _ _ x y := tXs x y
  tG i j a b := blockUnits i j (a, b)
  tG_one i j := map_one (blockUnits i j)
  tG_mul i j a a' b b' := map_mul (blockUnits i j) (a, b) (a', b')
  continuous_tX i j := (continuous_tXs i j).comp continuous_kspace_val
  continuous_tG i j := (continuous_blockUnits i j).comp continuous_kspace_val
  collapse_left := collapse_left_aux
  collapse_right := collapse_right_aux
  unit_eq := rfl
  tensorOb_eq _ _ := rfl
  tensorMor_eq _ _ := rfl
  sig i j _ _ := sigU i j
  continuous_sig _ _ := continuous_const
  sym_eq _ _ := rfl

/-- **The symmetry labels of `GL^top(ℂ, 𝕊)` are constant on grades**: `s(x, y) = s_{i,j}` is the
fixed block-transposition matrix. -/
theorem glTPC_constantSymmetry : glTPC.ConstantSymmetry :=
  ⟨fun i j => toUnits (sigU i j), fun _ _ _ _ => rfl⟩

end StableAdams.ConnectiveComplexKTheory.Graded
