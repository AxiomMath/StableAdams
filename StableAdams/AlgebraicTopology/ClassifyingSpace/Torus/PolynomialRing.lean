module

public import StableAdams.AlgebraicTopology.SimplicialSet.Cohomology.EvenRing
public import StableAdams.AlgebraicTopology.ClassifyingSpace.Torus.CharacterMonomials
import Mathlib.Analysis.Normed.Algebra.GelfandRadius
import Mathlib.Tactic.Basify
import Mathlib.Tactic.ENatToNat
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.Measurability.Init
import Mathlib.Tactic.TypeStar
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# `H^*(B_sing Tⁿ; ℚ) ≅ ℚ[X₀, …, X_{n-1}]`

The `ℚ`-algebra homomorphism `ℚ[X_j] → ⨁ₖ H^{2k}(B_sing Tⁿ; ℚ)` sending `X_j` to the character class
`y_j = (B χ_j)^* x` is an isomorphism for every `n ≥ 0`: it sends the monomial `X^d` to the character
cup monomial of degree `2|d|`, and these form bases of the homogeneous pieces.
-/

noncomputable section

open CategoryTheory Limits MonoidalCategory HomologicalComplex Opposite Finset DirectSum
open scoped Simplicial

namespace StableAdams.ConnectiveComplexKTheory

lemma dfinsuppBasis_apply {R ι : Type*} [Semiring R] [DecidableEq ι] {M : ι → Type*}
    [∀ i, AddCommMonoid (M i)] [∀ i, Module R (M i)] {η : ι → Type*}
    (b : ∀ i, Module.Basis (η i) R (M i)) (i : ι) (x : η i) :
    DFinsupp.basis b ⟨i, x⟩ = DFinsupp.single i (b i x) := by
  apply (DFinsupp.basis b).repr.injective
  rw [Module.Basis.repr_self]
  ext ⟨j, y⟩
  simp only [DFinsupp.basis, LinearEquiv.trans_apply]
  rw [sigmaFinsuppLequivDFinsupp_symm_apply]
  simp only [DFinsupp.mapRange.linearEquiv_apply]
  by_cases hij : i = j
  · subst hij
    by_cases hxy : x = y
    · subst hxy; simp
    · simp [DFinsupp.single_apply, hxy]
  · simp [DFinsupp.single_apply, hij]

/-- The character-polynomial algebra map. -/
def charPolyAlg (n : ℕ) : MvPolynomial (Fin n) ℚ →ₐ[ℚ] EvenCoh (BT n) :=
  MvPolynomial.aeval fun j => evOf (BT n) 1 (yT n j)

lemma evOf_yT_succ (n : ℕ) (j : Fin n) :
    evOf (BT (n + 1)) 1 (yT (n + 1) j.succ) =
      evMap (singBarMap (tailHom n) (continuous_tailHom n)) (evOf (BT n) 1 (yT n j)) := by
  rw [evMap_evOf, yT_succ]

theorem prod_evOf_yT (n : ℕ) : ∀ (k : ℕ) (a : Fin n → ℕ) (h : ∑ i, a i = k),
    ∏ j, evOf (BT n) 1 (yT n j) ^ a j = evOf (BT n) k (charMono n k a h) := by
  induction n with
  | zero =>
    intro k a h
    have hk : k = 0 := by simpa using h.symm
    subst hk
    rw [Finset.univ_eq_empty, Finset.prod_empty]
    rfl
  | succ n ih =>
    intro k a h
    rw [Fin.prod_univ_succ]
    simp only [evOf_yT_succ, ← map_pow, ← map_prod]
    rw [show (∏ j : Fin n, evOf (BT n) 1 (yT n j) ^ a j.succ) =
      ∏ j : Fin n, evOf (BT n) 1 (yT n j) ^ Fin.tail a j from rfl, ih (k - a 0) (Fin.tail a)
      (sum_tail_eq h), evMap_evOf, evOf_cupPow,
      evOf_cupQ' (i := a 0) (j := k - a 0) (k := k) (by have := head_le h; omega)
        (by have := head_le h; omega)]
    rfl

theorem charPolyAlg_monomial (n : ℕ) (d : Fin n →₀ ℕ) :
    charPolyAlg n (MvPolynomial.monomial d 1) = evOf (BT n) (∑ j, d j) (charMono n _ d rfl) := by
  rw [charPolyAlg, MvPolynomial.aeval_monomial, map_one, one_mul,
    Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
  exact prod_evOf_yT n _ d rfl

/-- The index equivalence between exponent vectors and the graded monomial index. -/
def monoIndexEquiv (n : ℕ) : (Fin n →₀ ℕ) ≃ Σ k, Nat.antidiagonalTuple n k :=
  Finsupp.equivFunOnFinite.trans (Nat.sigmaAntidiagonalTupleEquivTuple n).symm

/-- The graded monomial basis of the even cohomology ring of the torus bar. -/
def evenCohBasis (n : ℕ) : Module.Basis (Σ k, Nat.antidiagonalTuple n k) ℚ (EvenCoh (BT n)) :=
  DFinsupp.basis fun k => charMonoBasis n k

theorem charPolyAlg_basisMonomials (n : ℕ) (d : Fin n →₀ ℕ) :
    charPolyAlg n (MvPolynomial.basisMonomials (Fin n) ℚ d) = evenCohBasis n (monoIndexEquiv n d) := by
  rw [MvPolynomial.coe_basisMonomials, charPolyAlg_monomial, evenCohBasis, dfinsuppBasis_apply,
    charMonoBasis_apply]
  rfl

/-- **`H^*(B_sing Tⁿ; ℚ) ≅ ℚ[X₀, …, X_{n-1}]`**, as `ℚ`-algebras, with `X_j ↦ y_j = (B χ_j)^* x`, for
every `n ≥ 0` (odd cohomology vanishes: `HQ_BT_odd_eq_zero`). -/
def torusCohomologyAlgEquiv (n : ℕ) : MvPolynomial (Fin n) ℚ ≃ₐ[ℚ] EvenCoh (BT n) :=
  AlgEquiv.ofBijective (charPolyAlg n) (by
    have hlin : (charPolyAlg n).toLinearMap =
        ((MvPolynomial.basisMonomials (Fin n) ℚ).equiv (evenCohBasis n) (monoIndexEquiv n)).toLinearMap :=
      (MvPolynomial.basisMonomials (Fin n) ℚ).ext fun d => by
        rw [LinearEquiv.coe_coe, Module.Basis.equiv_apply]
        exact charPolyAlg_basisMonomials n d
    have : Function.Bijective ((MvPolynomial.basisMonomials (Fin n) ℚ).equiv (evenCohBasis n)
        (monoIndexEquiv n)) := LinearEquiv.bijective _
    rw [← LinearEquiv.coe_coe, ← hlin] at this
    exact this)

theorem torusCohomologyAlgEquiv_X (n : ℕ) (j : Fin n) :
    torusCohomologyAlgEquiv n (MvPolynomial.X j) = evOf (BT n) 1 (yT n j) := by
  change charPolyAlg n (MvPolynomial.X j) = _
  rw [charPolyAlg, MvPolynomial.aeval_X]

end StableAdams.ConnectiveComplexKTheory
