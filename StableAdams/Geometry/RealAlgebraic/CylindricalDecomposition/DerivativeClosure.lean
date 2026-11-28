module

public import Mathlib.Algebra.Polynomial.Derivative
public import StableAdams.Geometry.RealAlgebraic.CylindricalDecomposition.FiberPolynomial
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Combinatorics.Matroid.Init
import Mathlib.MeasureTheory.Covering.Besicovitch
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.Positivity.Finset
import Mathlib.Tactic.TypeStar

@[expose] public section

/-!
# Derivative closure in the fibre variable

`derivMv Q` differentiates `Q` in `X_0`. For a quasi-monic `Q`, every iterate up to the degree is
quasi-monic. If `G` is the product of a family closed under these derivatives, every real root of
every fibre of `G` is a *simple* root of a factor of `G` (`SimpleWit`): a root of multiplicity
`m` of a member is a simple root of its `(m-1)`-st derivative, again a member.
-/

noncomputable section

open MvPolynomial Polynomial

namespace StableAdams.ConnectiveComplexKTheory.SingularLocal

variable {n : ℕ}

/-- The derivative in the fibre variable `X_0`. -/
def derivMv (Q : MvPolynomial (Fin (n + 1)) ℝ) : MvPolynomial (Fin (n + 1)) ℝ :=
  (finSuccEquiv ℝ n).symm (Polynomial.derivative (finSuccEquiv ℝ n Q))

lemma finSuccEquiv_iterate_derivMv (Q : MvPolynomial (Fin (n + 1)) ℝ) (i : ℕ) :
    finSuccEquiv ℝ n (derivMv^[i] Q) = Polynomial.derivative^[i] (finSuccEquiv ℝ n Q) := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', derivMv,
      AlgEquiv.apply_symm_apply, ih]

lemma fiber_iterate_derivMv (Q : MvPolynomial (Fin (n + 1)) ℝ) (i : ℕ) (s : Fin n → ℝ) :
    fiber (derivMv^[i] Q) s = Polynomial.derivative^[i] (fiber Q s) := by
  rw [fiber, finSuccEquiv_iterate_derivMv, fiber, Polynomial.iterate_derivative_map]

/-- Iterated derivatives of a quasi-monic polynomial, up to its degree, are quasi-monic. -/
lemma quasiMonic_iterate_derivMv {Q : MvPolynomial (Fin (n + 1)) ℝ} (hQ : QuasiMonic Q) {i : ℕ}
    (hi : i ≤ fdeg Q) : QuasiMonic (derivMv^[i] Q) := by
  set p := finSuccEquiv ℝ n Q
  have hcoeff : (Polynomial.derivative^[i] p).coeff (fdeg Q - i) =
      ((fdeg Q).descFactorial i : MvPolynomial (Fin n) ℝ) * p.leadingCoeff := by
    rw [Polynomial.coeff_iterate_derivative, Nat.sub_add_cancel hi, nsmul_eq_mul]; rfl
  have hu : IsUnit (((fdeg Q).descFactorial i : MvPolynomial (Fin n) ℝ) * p.leadingCoeff) := by
    refine IsUnit.mul ?_ hQ
    have : ((fdeg Q).descFactorial i : MvPolynomial (Fin n) ℝ) =
        MvPolynomial.C ((fdeg Q).descFactorial i : ℝ) := by simp
    rw [this]
    exact (isUnit_iff_ne_zero.2 (Nat.cast_ne_zero.2 (Nat.descFactorial_pos.2 hi).ne')).map
      MvPolynomial.C
  have hdeg : (Polynomial.derivative^[i] p).natDegree = fdeg Q - i := by
    refine le_antisymm (Polynomial.natDegree_iterate_derivative p i) ?_
    exact Polynomial.le_natDegree_of_ne_zero (by rw [hcoeff]; exact hu.ne_zero)
  rw [QuasiMonic, finSuccEquiv_iterate_derivMv, Polynomial.leadingCoeff, hdeg, hcoeff]
  exact hu

lemma fdeg_iterate_derivMv {Q : MvPolynomial (Fin (n + 1)) ℝ} (hQ : QuasiMonic Q) {i : ℕ}
    (hi : i ≤ fdeg Q) : fdeg (derivMv^[i] Q) = fdeg Q - i := by
  have h1 := (quasiMonic_iterate_derivMv hQ hi).natDegree_fiber 0
  rw [fiber_iterate_derivMv] at h1
  have h2 : (Polynomial.derivative^[i] (fiber Q 0)).natDegree = fdeg Q - i := by
    refine le_antisymm ((Polynomial.natDegree_iterate_derivative _ i).trans
      (by rw [hQ.natDegree_fiber])) ?_
    refine Polynomial.le_natDegree_of_ne_zero ?_
    have hc : (fiber Q 0).coeff (fdeg Q) = lcoef Q := by
      rw [← hQ.natDegree_fiber 0, ← Polynomial.leadingCoeff, hQ.leadingCoeff_fiber]
    rw [Polynomial.coeff_iterate_derivative, Nat.sub_add_cancel hi, hc, nsmul_eq_mul]
    exact mul_ne_zero (Nat.cast_ne_zero.2 (Nat.descFactorial_pos.2 hi).ne') hQ.lead_eq.2
  unfold fdeg at h1 ⊢
  rw [← h1, h2]

/-- Iterating the derivative lowers a root's multiplicity one step at a time. -/
lemma rootMultiplicity_iterate_derivative {p : ℝ[X]} {t : ℝ} :
    ∀ k, k < p.rootMultiplicity t →
      (Polynomial.derivative^[k] p).rootMultiplicity t = p.rootMultiplicity t - k
  | 0, _ => by simp
  | k + 1, hk => by
    have ih := rootMultiplicity_iterate_derivative (p := p) (t := t) k (by omega)
    have hroot : (Polynomial.derivative^[k] p).IsRoot t := by
      by_contra h
      have h0 := Polynomial.rootMultiplicity_eq_zero h
      rw [h0] at ih
      omega
    rw [Function.iterate_succ_apply', Polynomial.derivative_rootMultiplicity_of_root hroot, ih]
    omega

/-- **Simple root witnesses.** -/
def SimpleWit (G : MvPolynomial (Fin (n + 1)) ℝ) : Prop :=
  ∀ (s : Fin n → ℝ) (ζ : ℝ), (fiber G s).IsRoot ζ →
    ∃ Q R : MvPolynomial (Fin (n + 1)) ℝ, G = Q * R ∧ QuasiMonic Q ∧ (fiber Q s).IsRoot ζ ∧
      ¬ (Polynomial.derivative (fiber Q s)).IsRoot ζ

/-- The derivative closure of a finite family. -/
def derivClosure (F : Finset (MvPolynomial (Fin (n + 1)) ℝ)) :
    Finset (MvPolynomial (Fin (n + 1)) ℝ) :=
  F.biUnion fun P => (Finset.range (fdeg P + 1)).image fun i => derivMv^[i] P

lemma mem_derivClosure {F : Finset (MvPolynomial (Fin (n + 1)) ℝ)} {Q : MvPolynomial (Fin (n + 1)) ℝ} :
    Q ∈ derivClosure F ↔ ∃ P ∈ F, ∃ i ≤ fdeg P, Q = derivMv^[i] P := by
  simp only [derivClosure, Finset.mem_biUnion, Finset.mem_image, Finset.mem_range]
  constructor
  · rintro ⟨P, hP, i, hi, rfl⟩; exact ⟨P, hP, i, by omega, rfl⟩
  · rintro ⟨P, hP, i, hi, rfl⟩; exact ⟨P, hP, i, by omega, rfl⟩

lemma quasiMonic_of_mem_derivClosure {F : Finset (MvPolynomial (Fin (n + 1)) ℝ)}
    (hF : ∀ P ∈ F, QuasiMonic P) {Q : MvPolynomial (Fin (n + 1)) ℝ} (hQ : Q ∈ derivClosure F) :
    QuasiMonic Q := by
  obtain ⟨P, hP, i, hi, rfl⟩ := mem_derivClosure.1 hQ
  exact quasiMonic_iterate_derivMv (hF P hP) hi

lemma subset_derivClosure (F : Finset (MvPolynomial (Fin (n + 1)) ℝ)) : F ⊆ derivClosure F :=
  fun P hP => mem_derivClosure.2 ⟨P, hP, 0, Nat.zero_le _, rfl⟩

lemma fiber_prod {ι : Type*} (s : Finset ι) (F : ι → MvPolynomial (Fin (n + 1)) ℝ) (x : Fin n → ℝ) :
    fiber (∏ i ∈ s, F i) x = ∏ i ∈ s, fiber (F i) x := by
  simp [fiber, Polynomial.map_prod]

/-- **The product of a derivative-closed quasi-monic family has simple root witnesses.** -/
theorem simpleWit_prod_derivClosure (F : Finset (MvPolynomial (Fin (n + 1)) ℝ))
    (hF : ∀ P ∈ F, QuasiMonic P) : SimpleWit (∏ Q ∈ derivClosure F, Q) := by
  classical
  intro s ζ hζ
  rw [IsRoot, fiber_prod, Polynomial.eval_prod, Finset.prod_eq_zero_iff] at hζ
  obtain ⟨Q₀, hQ₀, hroot⟩ := hζ
  obtain ⟨P, hP, i, hi, rfl⟩ := mem_derivClosure.1 hQ₀
  have hQM₀ := quasiMonic_iterate_derivMv (hF P hP) hi
  set p := fiber (derivMv^[i] P) s
  have hp0 : p ≠ 0 := hQM₀.fiber_ne_zero s
  set m := p.rootMultiplicity ζ
  have hm : 0 < m := (Polynomial.rootMultiplicity_pos hp0).2 hroot
  have hmle : m ≤ fdeg P - i := by
    have h1 : m ≤ p.natDegree := by
      have : p.roots.count ζ = m := Polynomial.count_roots p
      calc m = p.roots.count ζ := this.symm
        _ ≤ Multiset.card p.roots := Multiset.count_le_card _ _
        _ ≤ p.natDegree := Polynomial.card_roots' p
    rw [hQM₀.natDegree_fiber, fdeg_iterate_derivMv (hF P hP) hi] at h1
    exact h1
  set Q := derivMv^[i + (m - 1)] P
  have hQmem : Q ∈ derivClosure F :=
    mem_derivClosure.2 ⟨P, hP, i + (m - 1), by omega, rfl⟩
  have hfib : fiber Q s = Polynomial.derivative^[m - 1] p := by
    simp only [Q, p, Function.iterate_add_apply, fiber_iterate_derivMv]
    rw [← Function.iterate_add_apply, ← Function.iterate_add_apply, add_comm]
  have hmult : (fiber Q s).rootMultiplicity ζ = 1 := by
    rw [hfib, rootMultiplicity_iterate_derivative (m - 1) (by omega)]; omega
  have hQne : fiber Q s ≠ 0 := by
    intro h; rw [h, Polynomial.rootMultiplicity_zero] at hmult; omega
  refine ⟨Q, ∏ Q' ∈ (derivClosure F).erase Q, Q', (Finset.mul_prod_erase _ id hQmem).symm,
    quasiMonic_of_mem_derivClosure hF hQmem, ?_, ?_⟩
  · exact (Polynomial.rootMultiplicity_pos hQne).1 (by rw [hmult]; exact one_pos)
  · intro hd
    have hlt := (Polynomial.one_lt_rootMultiplicity_iff_isRoot hQne).2
      ⟨(Polynomial.rootMultiplicity_pos hQne).1 (by rw [hmult]; exact one_pos), hd⟩
    omega

end StableAdams.ConnectiveComplexKTheory.SingularLocal
