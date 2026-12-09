module

public import StableAdams.AlgebraicTopology.KTheory.Connective.UnitaryGammaSpace
public import StableAdams.Topology.Algebra.UnitaryGroup.WellPointed
public import StableAdams.AlgebraicTopology.GammaSpace.May.Graded.Grading
public import StableAdams.AlgebraicTopology.GammaSpace.RigidSection.GradedOverNat
public import StableAdams.Analysis.Matrix.PolarDecomposition.DeformationRetraction
import Mathlib.Topology.Connected.Separation
import Mathlib.Topology.UniformSpace.Uniformizable
import StableAdams.Topology.Algebra.UnitaryGroup.TorusMonomialTopology
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The unitary graded topological permutative category and the rank grading of `KGeom`

* `uContraction i`: a local contraction of `U(i)` onto `1`: the straight-line segment `glSeg` of `GL_i`
  near `1`, followed by the polar retraction `polarRetraction` (which fixes unitaries, in particular `1`);
  hence **`hasHEPk_one_U`**: `1 ∈ U(i)` is a nondegenerate basepoint (closed HEP, k-ified);
* **`uTPC : GradedTPC.{0}`**: the unitary category `𝒰` with point object spaces `Xⁱ = *`, label groups
  `G_i = U(i)`, the ordered block sum and the block-transposition symmetry labels; its underlying continuous
  permutative category is `uContPermCat` (`uTPC_toContPermCat`);
* **`KGeomGraded := GammaSpaceRigidSections.mayGraded uTPC`**: the May grading of `KGeom` over `𝒩` by singleton ranks
  (`KGeomGraded_E : KGeomGraded.E = KGeom`), i.e. the **rank map** `rankHom : KGeom ⟶ natGammaSpace`.
-/

noncomputable section

open StableAdams.PolarDeformationRetraction Matrix StableAdams.SectionedFibrationClassification Topology StableAdams.ConnectiveComplexKTheory.Graded StableAdams.ArithmeticFractureSquare.NDR
open scoped unitInterval

namespace StableAdams.ConnectiveComplexKTheory.KGeom

attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra

/-! ### The unit of `U(i)` is nondegenerate -/

theorem continuous_toUnitsU (i : ℕ) : Continuous (Unitary.toUnits : U i → MatrixUnits i) :=
  continuous_units_of_continuous_val continuous_subtype_val

/-- `δ(u) = ‖u - 1‖`. -/
def uδ (i : ℕ) : C(U i, ℝ) := (glδ i).comp ⟨Unitary.toUnits, continuous_toUnitsU i⟩

theorem polarRetraction_toUnits {i : ℕ} (u : U i) : polarRetraction i (Unitary.toUnits u) = u :=
  Subtype.ext (polarUnitary_unitary u)

theorem polarRetraction_one (i : ℕ) : polarRetraction i 1 = 1 := by
  have := polarRetraction_toUnits (1 : U i)
  rwa [map_one] at this

/-- **The local contraction of `U(i)` onto `1`**: the polar retraction of the straight segment in `GL_i`. -/
def uContraction (i : ℕ) : LocalContraction (1 : U i) where
  δ := uδ i
  δ_nonneg u := norm_nonneg (((Unitary.toUnits u : MatrixUnits i) : Mat i) - 1)
  δ_eq_zero u := by
    change ‖((Unitary.toUnits u : MatrixUnits i) : Mat i) - 1‖ = 0 ↔ u = 1
    rw [norm_eq_zero, sub_eq_zero]
    exact ⟨fun h => Subtype.ext h, fun h => by rw [h]; rfl⟩
  K := ⟨fun q => polarRetraction i (glSeg (Unitary.toUnits q.1.1) q.1.2 q.2), by
    have h := (polarRetraction i).continuous.comp ((continuous_glSeg i).comp
      ((((continuous_toUnitsU i).comp continuous_subtype_val).subtype_mk
        (fun x : {x // uδ i x < 1} => (x.2 : glδ i (Unitary.toUnits x.1) < 1))).prodMap continuous_id))
    exact h⟩
  K_zero q := by
    change polarRetraction i (glSeg (Unitary.toUnits q.1) q.2 0) = q.1
    have : glSeg (Unitary.toUnits q.1) q.2 0 = Unitary.toUnits q.1 := Units.ext ((glSeg_val _ _ _).trans (by simp))
    rw [this, polarRetraction_toUnits]
  K_one q := by
    change polarRetraction i (glSeg (Unitary.toUnits q.1) q.2 1) = 1
    have : glSeg (Unitary.toUnits q.1) q.2 1 = 1 := Units.ext ((glSeg_val _ _ _).trans (by simp))
    rw [this, polarRetraction_one]
  K_fix hp s := by
    change polarRetraction i (glSeg (Unitary.toUnits (1 : U i)) hp s) = 1
    have : glSeg (Unitary.toUnits (1 : U i)) hp s = 1 := Units.ext ((glSeg_val _ _ _).trans (by simp))
    rw [this, polarRetraction_one]

/-- **The unit of `U(i)` is a nondegenerate basepoint.** -/
theorem hasHEPk_one_U (i : ℕ) : HasHEPk ({1} : Set (U i)) :=
  hasHEPk_of_isClosedHEP (closed_hep_of_ndr (uContraction i).ndr)

theorem hasHEPk_pt_unit : HasHEPk ({PUnit.unit} : Set PUnit.{1}) := by
  rw [show ({PUnit.unit} : Set PUnit.{1}) = Set.univ from Set.eq_univ_of_forall fun x => Subsingleton.elim x _]
  exact hasHEPk_of_isClosedHEP (closed_hep_of_ndr (ndrUniv PUnit.{1}))

/-! ### The graded category -/

/-- `Ob 𝒰 = ℕ ≃ₜ ∐ᵢ *`. -/
def uObEquiv : ℕ ≃ₜ Σ _ : ℕ, PUnit.{1} where
  toFun i := ⟨i, PUnit.unit⟩
  invFun p := p.1
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := continuous_of_discreteTopology
  continuous_invFun := continuous_sigma fun _ => continuous_const

/-- `Mor 𝒰 = ∐ᵢ U(i) ≃ₜ ∐ᵢ * ×_k U(i)`. -/
def uMorEquiv : UMor ≃ₜ Σ i, KSpace (PUnit.{1} × U i) where
  toFun m := ⟨m.1, show KSpace (PUnit.{1} × U m.1) from (PUnit.unit, m.2)⟩
  invFun p := ⟨p.1, (show PUnit.{1} × U p.1 from p.2).2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := continuous_sigma_iff.2 fun i =>
    continuous_sigmaMk.comp ((kspaceHomeomorph (PUnit.{1} × U i)).symm.continuous.comp
      (continuous_const.prodMk continuous_id))
  continuous_invFun := continuous_sigma_iff.2 fun i =>
    continuous_sigmaMk.comp (continuous_snd.comp (kspaceHomeomorph (PUnit.{1} × U i)).continuous)

/-- **The unitary graded topological permutative category.** -/
def uTPC : GradedTPC.{0} where
  toContPermCat := uContPermCat
  X _ := PUnit.{1}
  G i := ↥(U i)
  pt _ := PUnit.unit
  hep_pt _ := hasHEPk_pt_unit
  hep_one := hasHEPk_one_U
  subsingleton_X_zero := inferInstance
  subsingleton_G_zero := ⟨fun a b => Subtype.ext (Subsingleton.elim _ _)⟩
  continuous_mul i := (continuous_mul (M := U i)).comp continuous_kspace_val
  act _ x _ := x
  act_one _ _ := rfl
  act_mul _ _ _ _ := rfl
  continuous_act i := continuous_fst.comp continuous_kspace_val
  obEquiv := uObEquiv
  morEquiv := uMorEquiv
  src_eq _ := rfl
  tgt_eq _ := rfl
  ident_eq _ := rfl
  comp_eq _ _ _ _ := rfl
  tX _ _ _ _ := PUnit.unit
  tG i j a b := blockUnitary i j (a, b)
  tG_one i j := map_one (blockUnitary i j)
  tG_mul i j a a' b b' := map_mul (blockUnitary i j) (a, b) (a', b')
  continuous_tX _ _ := continuous_const
  continuous_tG i j := (continuous_blockUnitary i j).comp continuous_kspace_val
  collapse_left _ _ _ _ _ := rfl
  collapse_right _ _ _ _ _ := rfl
  unit_eq := rfl
  tensorOb_eq _ _ := rfl
  tensorMor_eq _ _ := rfl
  sig i j _ _ := sigUU i j
  continuous_sig _ _ := continuous_const
  sym_eq _ _ := rfl

theorem uTPC_toContPermCat : uTPC.toContPermCat = uContPermCat := rfl

/-! ### The rank grading -/

/-- **`KGeom` graded over `𝒩` by ranks.** -/
abbrev KGeomGraded : GammaSpaceRigidSections.GradedGamma.{0} := GammaSpaceRigidSections.mayGraded uTPC

theorem KGeomGraded_E : KGeomGraded.E = KGeom := rfl

/-- **The rank map** `KGeom ⟶ 𝒩` (the grade natural map of `mayGraded`). -/
abbrev rankHom : KGeom ⟶ StableAdams.GammaSpaceHomotopyTheory.natGammaSpace := KGeomGraded.gradeHom

end StableAdams.ConnectiveComplexKTheory.KGeom
