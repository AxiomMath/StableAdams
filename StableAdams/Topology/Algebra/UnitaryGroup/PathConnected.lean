module

public import StableAdams.Topology.Algebra.UnitaryGroup.MonomialPolarDeformation
public import StableAdams.Topology.Algebra.UnitaryGroup.WeylInvariants
import Mathlib.Analysis.Normed.Algebra.GelfandRadius
import Mathlib.Tactic.Measurability.Init
import Mathlib.Tactic.Polynomial.Basic
import Mathlib.Tactic.ReduceModChar
import StableAdams.Topology.Algebra.UnitaryGroup.MaximalTorus
import StableAdams.Analysis.Matrix.PolarDecomposition.CGWHTopology
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Path-connectedness of the compact torus, `U(ι)` and `GL_n`

Each element of the compact torus is joined to `1` inside the torus by the exponential path
`s ↦ diag(exp(i s θ_j))`, `θ_j = arg χ_j`. By the maximal torus theorem every unitary is conjugate
into the torus, so `U(ι)` is path connected; the polar deformation then joins every
element of `GL_n` to a unitary, so `GL_n` is path connected. This holds for every finite index
type, including the empty one.
-/

noncomputable section

universe u

namespace StableAdams.ConnectiveComplexKTheory

open Matrix Complex

variable {ι : Type u} [Fintype ι] [DecidableEq ι]

/-- The exponential diagonal unitary `diag(exp(i s θ_j))`. -/
def expDiag (θ : ι → ℝ) (s : ℝ) : UG ι :=
  ⟨diagonal fun j => exp (((s * θ j : ℝ) : ℂ) * I), by
    rw [← monomialMatrix_one, monomialMatrix_mem_unitary_iff]
    intro j; exact norm_exp_ofReal_mul_I _⟩

theorem expDiag_mem_torusU (θ : ι → ℝ) (s : ℝ) : expDiag θ s ∈ torusU ι := by
  rw [mem_torusU_iff]; exact isDiag_diagonal _

theorem continuous_expDiag (θ : ι → ℝ) : Continuous (expDiag θ) := by
  refine Continuous.subtype_mk ?_ _
  refine Continuous.matrix_diagonal (continuous_pi fun j => ?_)
  exact Complex.continuous_exp.comp
    ((continuous_ofReal.comp (continuous_id.mul continuous_const)).mul continuous_const)

theorem expDiag_zero (θ : ι → ℝ) : expDiag θ 0 = 1 := by
  apply Subtype.ext
  change diagonal (fun j => exp (((0 * θ j : ℝ) : ℂ) * I)) = 1
  simp

/-- Every compact torus element is `expDiag θ 1` for its argument vector. -/
theorem expDiag_arg (t : torusU ι) :
    expDiag (fun j => arg ((torusChar j t : unitary ℂ) : ℂ)) 1 = (t : UG ι) := by
  apply Subtype.ext
  change diagonal _ = ((t : UG ι) : Matrix ι ι ℂ)
  rw [torusU_val_eq_diagonal t]
  congr 1
  funext j
  have h := norm_mul_exp_arg_mul_I ((torusChar j t : unitary ℂ) : ℂ)
  rw [CStarRing.norm_of_mem_unitary (torusChar j t).2, ofReal_one, one_mul] at h
  simpa using h

/-- A path in `U(ι)` from `1` to any torus element, staying in the torus. -/
def torusPath (t : torusU ι) : Path (1 : UG ι) (t : UG ι) where
  toFun s := expDiag (fun j => arg ((torusChar j t : unitary ℂ) : ℂ)) s
  continuous_toFun := (continuous_expDiag _).comp continuous_subtype_val
  source' := expDiag_zero _
  target' := expDiag_arg t

instance : PathConnectedSpace (torusU ι) := by
  refine ⟨⟨1⟩, fun x y => ?_⟩
  have hj : ∀ t : torusU ι, Joined (1 : torusU ι) t := fun t =>
    ⟨{ toFun := fun s => ⟨(torusPath t) s, expDiag_mem_torusU _ _⟩
       continuous_toFun := (torusPath t).continuous.subtype_mk _
       source' := Subtype.ext (torusPath t).source
       target' := Subtype.ext (torusPath t).target }⟩
  exact (hj x).symm.trans (hj y)

/-- Every unitary is joined to `1`. -/
theorem joined_one_unitary (v : UG ι) : Joined (1 : UG ι) v := by
  obtain ⟨w, hw⟩ := exists_conj_mem_torusU v
  let t : torusU ι := ⟨_, hw⟩
  let γ : C(unitInterval, UG ι) :=
    ⟨fun s => w⁻¹ * ((torusPath t) s : UG ι) * w,
      (continuous_const.mul (torusPath t).continuous).mul continuous_const⟩
  refine ⟨⟨γ, ?_, ?_⟩⟩
  · change w⁻¹ * ((torusPath t) 0 : UG ι) * w = 1
    rw [(torusPath t).source]
    group
  · change w⁻¹ * ((torusPath t) 1 : UG ι) * w = v
    rw [(torusPath t).target]
    change w⁻¹ * (w * v * w⁻¹) * w = v
    group

instance : PathConnectedSpace (UG ι) :=
  ⟨⟨1⟩, fun x y => (joined_one_unitary x).symm.trans (joined_one_unitary y)⟩

/-- `GL_n` is path connected: the polar homotopy joins `a` to its unitary polar factor. -/
theorem joined_one_units {n : ℕ} (d : StableAdams.PolarDeformationRetraction.PolarDeformation n) (a : StableAdams.PolarDeformationRetraction.MatrixUnits n) :
    Joined (1 : StableAdams.PolarDeformationRetraction.MatrixUnits n) a := by
  have h1 : Joined a (Unitary.toUnits (d.retraction a)) :=
    ⟨{ toFun := fun s => d.homotopy (s, a)
       continuous_toFun := d.homotopy.continuous.comp (continuous_id.prodMk continuous_const)
       source' := d.at_zero a
       target' := d.at_one a }⟩
  have h2 : Joined (1 : StableAdams.PolarDeformationRetraction.MatrixUnits n) (Unitary.toUnits (d.retraction a)) := by
    have := (joined_one_unitary (ι := Fin n) (d.retraction a)).map
      (f := (Unitary.toUnits : StableAdams.PolarDeformationRetraction.U n → StableAdams.PolarDeformationRetraction.MatrixUnits n)) continuous_uLift
    rwa [map_one] at this
  exact h2.trans h1.symm

instance (n : ℕ) : PathConnectedSpace (StableAdams.PolarDeformationRetraction.MatrixUnits n) := by
  obtain ⟨W⟩ := StableAdams.PolarDeformationRetraction.wholePolarDeformation_exists.{0} n
  exact ⟨⟨1⟩, fun x y => (joined_one_units W.deformation x).symm.trans
    (joined_one_units W.deformation y)⟩

end StableAdams.ConnectiveComplexKTheory

namespace StableAdams.ConnectiveComplexKTheory

/-! ### The complex torus and the monomial group of `GL_n` -/

/-- Any subgroup carrying a restricted polar deformation onto a path-connected unitary part is
path connected. -/
theorem RestrictedPolarDeformation.pathConnectedSpace {n : ℕ} {S : Subgroup (StableAdams.PolarDeformationRetraction.MatrixUnits n)}
    (R : RestrictedPolarDeformation n S) [PathConnectedSpace (S.comap Unitary.toUnits)] :
    PathConnectedSpace S := by
  have hj : ∀ a : S, Joined (R.inclusion 1) a := fun a => by
    have h1 : Joined a (R.inclusion (R.retraction a)) :=
      ⟨{ toFun := fun s => R.homotopy (s, a)
         continuous_toFun := R.homotopy.continuous.comp (continuous_id.prodMk continuous_const)
         source' := R.at_zero a
         target' := R.at_one a }⟩
    exact ((PathConnectedSpace.joined 1 (R.retraction a)).map R.inclusion.continuous).trans h1.symm
  exact ⟨⟨R.inclusion 1⟩, fun x y => (hj x).symm.trans (hj y)⟩

instance (n : ℕ) : PathConnectedSpace (torus (Fin n)) := by
  obtain ⟨W⟩ := StableAdams.PolarDeformationRetraction.wholePolarDeformation_exists.{0} n
  have : PathConnectedSpace ((torus (Fin n)).comap Unitary.toUnits) :=
    inferInstanceAs (PathConnectedSpace (torusU (Fin n)))
  exact (torusRestriction W.deformation).pathConnectedSpace

end StableAdams.ConnectiveComplexKTheory
