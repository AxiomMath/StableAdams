module

public import StableAdams.Geometry.RealAlgebraic.LocalContractibility.ComplexAlgebraicSet
import Mathlib.RingTheory.MvPolynomial.IrreducibleQuadratic
import Mathlib.RingTheory.WittVector.IsPoly
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.Polynomial.Basic
import Mathlib.Tactic.ReduceModChar
import StableAdams.Topology.Homotopy.StronglyLocallyContractible
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Complex algebraic sets as real algebraic sets

`complexAlgSLC_of_realAlgSLC`: strong local contractibility of real algebraic sets
(`RealAlgSLC`, arbitrary finite index type) gives that of complex algebraic sets, through the
real/imaginary coordinate homeomorphism `(Fin n → ℂ) ≃ₜ (Fin n ⊕ Fin n → ℝ)`; a complex
polynomial vanishes iff its real and imaginary parts, real polynomials in the real coordinates,
both vanish.
-/

noncomputable section

open MvPolynomial

namespace StableAdams.ConnectiveComplexKTheory.SingularLocal

/-- The zero locus of a set of real polynomials. -/
def rZero {ι : Type} (S : Set (MvPolynomial ι ℝ)) : Set (ι → ℝ) :=
  {y | ∀ p ∈ S, MvPolynomial.eval y p = 0}

/-- **Real algebraic sets are strongly locally contractible** (the real core). -/
def RealAlgSLC : Prop :=
  ∀ (ι : Type) [Fintype ι] (S : Set (MvPolynomial ι ℝ)), StronglyLocallyContractibleSpace (rZero S)

/-- Real/imaginary coordinates. -/
def reImHomeo (n : ℕ) : (Fin n → ℂ) ≃ₜ (Fin n ⊕ Fin n → ℝ) where
  toFun z := Sum.elim (fun i => (z i).re) (fun i => (z i).im)
  invFun y i := ⟨y (Sum.inl i), y (Sum.inr i)⟩
  left_inv z := by funext i; rfl
  right_inv y := by funext j; cases j <;> rfl
  continuous_toFun := by
    refine continuous_pi fun j => ?_
    cases j with
    | inl i => exact Complex.continuous_re.comp (continuous_apply i)
    | inr i => exact Complex.continuous_im.comp (continuous_apply i)
  continuous_invFun := by
    refine continuous_pi fun i => ?_
    have : (fun y : Fin n ⊕ Fin n → ℝ => (⟨y (Sum.inl i), y (Sum.inr i)⟩ : ℂ)) =
        fun y => (y (Sum.inl i) : ℂ) + (y (Sum.inr i) : ℂ) * Complex.I := by
      funext y; apply Complex.ext <;> simp
    rw [this]
    fun_prop

/-- Coefficientwise real part. -/
def reCoeff {σ : Type} (P : MvPolynomial σ ℂ) : MvPolynomial σ ℝ :=
  ∑ m ∈ P.support, monomial m (P.coeff m).re

/-- Coefficientwise imaginary part. -/
def imCoeff {σ : Type} (P : MvPolynomial σ ℂ) : MvPolynomial σ ℝ :=
  ∑ m ∈ P.support, monomial m (P.coeff m).im

lemma eval_reCoeff {σ : Type} (P : MvPolynomial σ ℂ) (y : σ → ℝ) :
    eval y (reCoeff P) = (eval (fun i => (y i : ℂ)) P).re ∧
      eval y (imCoeff P) = (eval (fun i => (y i : ℂ)) P).im := by
  have hm : ∀ m : σ →₀ ℕ, (m.prod fun i e => ((y i : ℂ)) ^ e) = ((m.prod fun i e => y i ^ e : ℝ) : ℂ) := by
    intro m; simp [Finsupp.prod]
  have hE : eval (fun i => (y i : ℂ)) P =
      ∑ m ∈ P.support, P.coeff m * ((m.prod fun i e => y i ^ e : ℝ) : ℂ) := by
    conv_lhs => rw [P.as_sum]
    rw [map_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [eval_monomial, hm m]
  rw [hE, Complex.re_sum, Complex.im_sum, reCoeff, imCoeff, map_sum, map_sum]
  refine ⟨Finset.sum_congr rfl fun m _ => ?_, Finset.sum_congr rfl fun m _ => ?_⟩
  · rw [eval_monomial, Complex.re_mul_ofReal]
  · rw [eval_monomial, Complex.im_mul_ofReal]

/-- The complex polynomial in real coordinates. -/
def realify {n : ℕ} (p : MvPolynomial (Fin n) ℂ) : MvPolynomial (Fin n ⊕ Fin n) ℂ :=
  aeval (fun i => X (Sum.inl i) + Complex.I • X (Sum.inr i)) p

lemma eval_realify {n : ℕ} (p : MvPolynomial (Fin n) ℂ) (y : Fin n ⊕ Fin n → ℝ) :
    eval (fun j => (y j : ℂ)) (realify p) = eval ((reImHomeo n).symm y) p := by
  induction p using MvPolynomial.induction_on with
  | C a => simp [realify]
  | add p q hp hq => simp only [realify, map_add] at *; rw [hp, hq]
  | mul_X p i hp =>
    simp only [realify, map_mul] at *
    rw [hp]
    refine congrArg (_ * ·) ?_
    simp only [aeval_X, map_add, eval_X]
    apply Complex.ext <;> simp [reImHomeo]

/-- The real polynomial system of a complex system. -/
def realSystem {n : ℕ} (S : Set (MvPolynomial (Fin n) ℂ)) : Set (MvPolynomial (Fin n ⊕ Fin n) ℝ) :=
  (fun p => reCoeff (realify p)) '' S ∪ (fun p => imCoeff (realify p)) '' S

lemma mem_cZero_iff {n : ℕ} (S : Set (MvPolynomial (Fin n) ℂ)) (z : Fin n → ℂ) :
    z ∈ cZero S ↔ reImHomeo n z ∈ rZero (realSystem S) := by
  have key : ∀ p, eval (reImHomeo n z) (reCoeff (realify p)) = (eval z p).re ∧
      eval (reImHomeo n z) (imCoeff (realify p)) = (eval z p).im := fun p => by
    have := eval_reCoeff (realify p) (reImHomeo n z)
    rwa [eval_realify, Homeomorph.symm_apply_apply] at this
  constructor
  · intro hz q hq
    rcases hq with ⟨p, hp, rfl⟩ | ⟨p, hp, rfl⟩
    · rw [(key p).1, hz p hp, Complex.zero_re]
    · rw [(key p).2, hz p hp, Complex.zero_im]
  · intro hz p hp
    apply Complex.ext
    · rw [← (key p).1]; exact hz _ (Or.inl ⟨p, hp, rfl⟩)
    · rw [← (key p).2]; exact hz _ (Or.inr ⟨p, hp, rfl⟩)

/-- The coordinate homeomorphism of zero loci. -/
def cZeroHomeo {n : ℕ} (S : Set (MvPolynomial (Fin n) ℂ)) : cZero S ≃ₜ rZero (realSystem S) :=
  (reImHomeo n).subtype (mem_cZero_iff S)

/-- **Real algebraic local contractibility gives complex algebraic local contractibility.** -/
theorem complexAlgSLC_of_realAlgSLC (h : RealAlgSLC) : ComplexAlgSLC := fun n S => by
  have := h (Fin n ⊕ Fin n) (realSystem S)
  exact StableAdams.EtaleHomotopyType.Artin.Homeomorph.stronglyLocallyContractibleSpace' (cZeroHomeo S)

/-- **The singular endpoint from real algebraic local contractibility.** -/
theorem analyticLocallyH1Trivial_of_realAlgSLC (h : RealAlgSLC) (k : Type) [Field k]
    (Z : CategoryTheory.Over StableAdams.AlgebraicPermutativeCategories.SpecC) [AlgebraicGeometry.IsAffine Z.left]
    [AlgebraicGeometry.LocallyOfFiniteType Z.hom] :
    StableAdams.EtaleHomotopyType.Artin.AnalyticLocallyH1Trivial k Z :=
  analyticLocallyH1Trivial_of_complexAlgSLC (complexAlgSLC_of_realAlgSLC h) k Z

end StableAdams.ConnectiveComplexKTheory.SingularLocal
