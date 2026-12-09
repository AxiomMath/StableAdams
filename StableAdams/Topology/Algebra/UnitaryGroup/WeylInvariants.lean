module

public import StableAdams.LinearAlgebra.Matrix.GeneralLinearGroup.WeylGroup
public import Mathlib.RepresentationTheory.Invariants
public import Mathlib.RingTheory.MvPolynomial.Symmetric.Defs
import Mathlib.Analysis.Normed.Algebra.GelfandRadius
import Mathlib.Tactic.Linter.Style
import Mathlib.Tactic.Measurability.Init
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Torus characters, the Weyl action and Weyl-invariant polynomials

The coordinate characters `χ_j : T_ι^c → U(1)` are continuous homomorphisms, and conjugation by the
permutation matrix of `σ` (the actual Weyl action through `N_ι^c`) sends `χ_i` to `χ_{σ⁻¹ i}`.
Pulling back polynomials in the characters, the induced action on `ℚ[x_j : j ∈ ι]` is renaming of
variables; its invariants are the symmetric polynomials, a polynomial algebra on the elementary
symmetric polynomials `e_1, …, e_n` (`n = card ι`, including `n = 0`).
-/

noncomputable section

universe u

namespace StableAdams.ConnectiveComplexKTheory

open Matrix MvPolynomial

variable {ι : Type u} [Fintype ι] [DecidableEq ι]

/-! ### Coordinate characters of the compact torus -/

/-- The `j`-th coordinate character `T_ι^c → U(1)`. -/
def torusChar (j : ι) : torusU ι →* unitary ℂ :=
  (Pi.evalMonoidHom (fun _ : ι => unitary ℂ) j).comp
    (torusUContinuousMulEquiv (ι := ι)).toMulEquiv.toMonoidHom

theorem torusChar_apply (j : ι) (t : torusU ι) :
    ((torusChar j t : unitary ℂ) : ℂ) = ((t : UG ι) : Matrix ι ι ℂ) j j := rfl

theorem continuous_torusChar (j : ι) : Continuous (torusChar (ι := ι) j) :=
  (continuous_apply j).comp (torusUContinuousMulEquiv (ι := ι)).continuous_toFun

theorem torusU_val_eq_diagonal (t : torusU ι) :
    ((t : UG ι) : Matrix ι ι ℂ) = diagonal fun j => ((torusChar j t : unitary ℂ) : ℂ) :=
  (mem_torus_iff_eq_diagonal _).mp t.2

/-- The Weyl action on characters: `χ_i (P_σ t P_σ⁻¹) = χ_{σ⁻¹ i} t`. -/
theorem torusChar_conjAction (σ : Equiv.Perm ι) (t : (uLift ι).T) (i : ι) :
    torusChar i ((uLift ι).conjAction σ t) = torusChar (σ⁻¹ i) t := by
  apply Subtype.ext
  show ((((uLift ι).conjAction σ t : (uLift ι).T) : UG ι) : Matrix ι ι ℂ) i i =
    ((t : UG ι) : Matrix ι ι ℂ) (σ⁻¹ i) (σ⁻¹ i)
  have h := permUnit_conj_diagonal σ (Unitary.toUnits (t : UG ι)) t.2
  have := congrArg (fun M : Matrix ι ι ℂ => M i i) h
  simp only [diagonal_apply_eq] at this
  exact this

/-! ### The Weyl action on polynomials -/

/-- `Σ_ι` acting on `ℚ[x_j]` by renaming variables. -/
def weylPolyRep (ι : Type u) : Representation ℚ (Equiv.Perm ι) (MvPolynomial ι ℚ) where
  toFun σ := (rename σ).toLinearMap
  map_one' := by
    apply LinearMap.ext; intro p
    change rename (fun x => x) p = p
    exact congrArg (· p) (rename_id (R := ℚ) (σ := ι))
  map_mul' σ τ := by
    apply LinearMap.ext; intro p
    change rename (σ ∘ τ) p = rename σ (rename τ p)
    rw [rename_rename]

omit [Fintype ι] [DecidableEq ι] in
theorem weylPolyRep_apply (σ : Equiv.Perm ι) (p : MvPolynomial ι ℚ) :
    weylPolyRep ι σ p = rename σ p := rfl

/-! ### The invariant theorem -/

omit [Fintype ι] [DecidableEq ι] in
theorem mem_weylInvariants_iff (p : MvPolynomial ι ℚ) :
    p ∈ (weylPolyRep ι).invariants ↔ p.IsSymmetric := Iff.rfl

omit [Fintype ι] [DecidableEq ι] in
theorem weylInvariants_eq : (weylPolyRep ι).invariants =
    Subalgebra.toSubmodule (symmetricSubalgebra ι ℚ) := rfl

end StableAdams.ConnectiveComplexKTheory
