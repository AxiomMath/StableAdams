module

public import StableAdams.Geometry.RealAlgebraic.CylindricalDecomposition.DistinctRoots
public import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Algebra.MvPolynomial.Nilpotent
import Mathlib.Combinatorics.Matroid.Init
import Mathlib.MeasureTheory.Covering.Besicovitch
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.Positivity.Finset
import Mathlib.Tactic.TypeStar
import Mathlib.Topology.Algebra.MvPolynomial

@[expose] public section

/-!
# Fibre polynomials, sections and delineability over base sets

For `P` in `n + 1` variables, `fiber P s : ℝ[X]` is `P` with the base coordinates `Fin.tail`
fixed to `s`, so that `eval (Fin.cons y s) P = (fiber P s).eval y`. A *quasi-monic* `P` (unit
leading coefficient in `X_0`) has fibres of constant degree and leading coefficient.

`secVal P s j` is the `j`-th smallest real root of `fiber P s` (`0` past the end). `Delin P C`:
the number of real roots is constant on `C` and every `secVal P · j` is continuous on `C`.

* `delin_of_projPoly`: a quasi-monic `P` is delineable over every preconnected `C` on which each
  projection polynomial `projPoly P k` (`k ≤ deg`) either vanishes identically or nowhere.
-/

noncomputable section

open MvPolynomial Polynomial Topology

namespace StableAdams.ConnectiveComplexKTheory.SingularLocal

variable {n : ℕ}

/-- The fibre polynomial of `P` over the base point `s`. -/
def fiber (P : MvPolynomial (Fin (n + 1)) ℝ) (s : Fin n → ℝ) : ℝ[X] :=
  (finSuccEquiv ℝ n P).map (MvPolynomial.eval s)

lemma eval_cons (P : MvPolynomial (Fin (n + 1)) ℝ) (y : ℝ) (s : Fin n → ℝ) :
    MvPolynomial.eval (Fin.cons y s) P = (fiber P s).eval y :=
  eval_eq_eval_mv_eval' s y P

lemma eval_eq_fiber (P : MvPolynomial (Fin (n + 1)) ℝ) (x : Fin (n + 1) → ℝ) :
    MvPolynomial.eval x P = (fiber P (Fin.tail x)).eval (x 0) := by
  conv_lhs => rw [← Fin.cons_self_tail x]
  exact eval_cons P _ _

lemma fiber_coeff (P : MvPolynomial (Fin (n + 1)) ℝ) (s : Fin n → ℝ) (i : ℕ) :
    (fiber P s).coeff i = MvPolynomial.eval s ((finSuccEquiv ℝ n P).coeff i) := by
  simp [fiber, Polynomial.coeff_map]

lemma continuous_fiber_coeff (P : MvPolynomial (Fin (n + 1)) ℝ) (i : ℕ) :
    Continuous fun s => (fiber P s).coeff i := by
  simp_rw [fiber_coeff]; exact MvPolynomial.continuous_eval _

/-- Unit leading coefficient in `X_0`. -/
def QuasiMonic (P : MvPolynomial (Fin (n + 1)) ℝ) : Prop :=
  IsUnit (finSuccEquiv ℝ n P).leadingCoeff

/-- The (constant) leading coefficient of a quasi-monic polynomial. -/
def lcoef (P : MvPolynomial (Fin (n + 1)) ℝ) : ℝ :=
  MvPolynomial.constantCoeff (finSuccEquiv ℝ n P).leadingCoeff

/-- The degree in `X_0`. -/
abbrev fdeg (P : MvPolynomial (Fin (n + 1)) ℝ) : ℕ := (finSuccEquiv ℝ n P).natDegree

lemma QuasiMonic.lead_eq {P : MvPolynomial (Fin (n + 1)) ℝ} (h : QuasiMonic P) :
    (finSuccEquiv ℝ n P).leadingCoeff = MvPolynomial.C (lcoef P) ∧ lcoef P ≠ 0 := by
  obtain ⟨r, hr, he⟩ := (MvPolynomial.isUnit_iff_eq_C_of_isReduced).1 h
  refine ⟨?_, ?_⟩
  · rw [lcoef, he, MvPolynomial.constantCoeff_C]
  · rw [lcoef, he, MvPolynomial.constantCoeff_C]; exact hr.ne_zero

lemma QuasiMonic.fiber_lead {P : MvPolynomial (Fin (n + 1)) ℝ} (h : QuasiMonic P) (s : Fin n → ℝ) :
    MvPolynomial.eval s (finSuccEquiv ℝ n P).leadingCoeff = lcoef P := by
  rw [h.lead_eq.1, MvPolynomial.eval_C]

lemma QuasiMonic.natDegree_fiber {P : MvPolynomial (Fin (n + 1)) ℝ} (h : QuasiMonic P)
    (s : Fin n → ℝ) : (fiber P s).natDegree = fdeg P :=
  natDegree_map_of_leadingCoeff_ne_zero _ (by rw [h.fiber_lead]; exact h.lead_eq.2)

lemma QuasiMonic.leadingCoeff_fiber {P : MvPolynomial (Fin (n + 1)) ℝ} (h : QuasiMonic P)
    (s : Fin n → ℝ) : (fiber P s).leadingCoeff = lcoef P := by
  rw [fiber, leadingCoeff_map_of_leadingCoeff_ne_zero _ (by rw [h.fiber_lead]; exact h.lead_eq.2)]
  exact h.fiber_lead s

lemma QuasiMonic.fiber_ne_zero {P : MvPolynomial (Fin (n + 1)) ℝ} (h : QuasiMonic P)
    (s : Fin n → ℝ) : fiber P s ≠ 0 := by
  intro h0
  have := h.leadingCoeff_fiber s
  rw [h0, Polynomial.leadingCoeff_zero] at this
  exact h.lead_eq.2 this.symm

lemma quasiMonic_prod {ι : Type*} (s : Finset ι) (F : ι → MvPolynomial (Fin (n + 1)) ℝ)
    (h : ∀ i ∈ s, QuasiMonic (F i)) : QuasiMonic (∏ i ∈ s, F i) := by
  rw [QuasiMonic, map_prod, Polynomial.leadingCoeff_prod]
  exact (IsUnit.prod_iff (s := s)).2 h

/-! ## Sections -/

/-- The sorted distinct real roots of the fibre. -/
def secList (P : MvPolynomial (Fin (n + 1)) ℝ) (s : Fin n → ℝ) : List ℝ :=
  (rRoots (fiber P s)).sort

/-- The `j`-th section value (`0` past the end). -/
def secVal (P : MvPolynomial (Fin (n + 1)) ℝ) (s : Fin n → ℝ) (j : ℕ) : ℝ :=
  (secList P s).getD j 0

/-- The number of sections. -/
abbrev secNum (P : MvPolynomial (Fin (n + 1)) ℝ) (s : Fin n → ℝ) : ℕ :=
  (rRoots (fiber P s)).card

lemma length_secList (P : MvPolynomial (Fin (n + 1)) ℝ) (s : Fin n → ℝ) :
    (secList P s).length = secNum P s := Finset.length_sort _

lemma secVal_eq_orderEmb (P : MvPolynomial (Fin (n + 1)) ℝ) (s : Fin n → ℝ) {r : ℕ}
    (h : secNum P s = r) (j : Fin r) :
    secVal P s j = (rRoots (fiber P s)).orderEmbOfFin h j := by
  have hj : j.1 < (secList P s).length := by rw [length_secList, h]; exact j.2
  rw [Finset.orderEmbOfFin_apply, secVal, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj,
    Option.getD_some]
  rfl

lemma secVal_strictMono (P : MvPolynomial (Fin (n + 1)) ℝ) (s : Fin n → ℝ) {j k : ℕ}
    (hjk : j < k) (hk : k < secNum P s) : secVal P s j < secVal P s k := by
  rw [secVal_eq_orderEmb P s rfl ⟨j, hjk.trans hk⟩, secVal_eq_orderEmb P s rfl ⟨k, hk⟩]
  exact (Finset.orderEmbOfFin _ _).strictMono (Fin.mk_lt_mk.2 hjk)

lemma secVal_isRoot (P : MvPolynomial (Fin (n + 1)) ℝ) (s : Fin n → ℝ) (hne : fiber P s ≠ 0)
    {j : ℕ} (hj : j < secNum P s) : (fiber P s).IsRoot (secVal P s j) := by
  rw [secVal_eq_orderEmb P s rfl ⟨j, hj⟩, ← mem_rRoots hne]
  exact Finset.orderEmbOfFin_mem _ _ _

lemma exists_secVal_of_isRoot (P : MvPolynomial (Fin (n + 1)) ℝ) (s : Fin n → ℝ)
    (hne : fiber P s ≠ 0) {y : ℝ} (hy : (fiber P s).IsRoot y) :
    ∃ j < secNum P s, secVal P s j = y := by
  have hmem : y ∈ rRoots (fiber P s) := (mem_rRoots hne).2 hy
  have : y ∈ Set.range ((rRoots (fiber P s)).orderEmbOfFin rfl) := by
    rw [Finset.range_orderEmbOfFin]; exact hmem
  obtain ⟨j, hj⟩ := this
  exact ⟨j, j.2, by rw [secVal_eq_orderEmb P s rfl j, hj]⟩

/-- **Delineability over a base set.** -/
structure Delin (P : MvPolynomial (Fin (n + 1)) ℝ) (C : Set (Fin n → ℝ)) : Prop where
  num_const : ∃ r, ∀ s ∈ C, secNum P s = r
  cont : ∀ j, ContinuousOn (fun s => secVal P s j) C

/-- Delineability from constancy of the number of distinct complex roots. -/
theorem delin_of_card {P : MvPolynomial (Fin (n + 1)) ℝ} (hQ : QuasiMonic P) {C : Set (Fin n → ℝ)}
    (hC : IsPreconnected C) (m : ℕ) (hm : ∀ s ∈ C, (cRoots (fiber P s)).card = m) : Delin P C := by
  have : PreconnectedSpace C := Subtype.preconnectedSpace hC
  obtain ⟨r, ξ, hξc, hξm, hξr⟩ := delineable (T := C) (fun a => fiber P a.1) (d := fdeg P) (k := m)
    (fun i => (continuous_fiber_coeff P i).comp continuous_subtype_val)
    (fun a => hQ.natDegree_fiber a.1) (fun a => hQ.fiber_ne_zero a.1) (fun a => hm a.1 a.2)
  -- the canonical sections agree with `ξ`
  have hnum : ∀ a : C, secNum P a.1 = r := by
    intro a
    have : rRoots (fiber P a.1) = Finset.univ.image fun j => ξ j a := by
      ext y
      rw [mem_rRoots (hQ.fiber_ne_zero a.1), hξr]
      simp
    rw [secNum, this, Finset.card_image_of_injective _ (hξm a).injective, Finset.card_univ,
      Fintype.card_fin]
  have hval : ∀ (a : C) (j : Fin r), secVal P a.1 j = ξ j a := by
    intro a j
    have h := Finset.orderEmbOfFin_unique (hnum a) (f := fun j => ξ j a)
      (fun j => (mem_rRoots (hQ.fiber_ne_zero a.1)).2 ((hξr a _).2 ⟨j, rfl⟩)) (hξm a)
    rw [secVal_eq_orderEmb P a.1 (hnum a) j, ← h]
  refine ⟨⟨r, fun s hs => hnum ⟨s, hs⟩⟩, fun j => ?_⟩
  rw [continuousOn_iff_continuous_domRestrict]
  by_cases hj : j < r
  · have : C.domRestrict (fun s => secVal P s j) = ξ ⟨j, hj⟩ := by
      funext a; exact hval a ⟨j, hj⟩
    rw [this]; exact hξc _
  · have : C.domRestrict (fun s => secVal P s j) = fun _ => 0 := by
      funext a
      simp only [Set.domRestrict_apply, secVal]
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by rw [length_secList, hnum a]; omega),
        Option.getD_none]
    rw [this]; exact continuous_const

/-! ## Projection polynomials -/

lemma eval_aeval_mv {σ τ : Type*} (g : σ → MvPolynomial τ ℝ) (s : τ → ℝ) (q : MvPolynomial σ ℝ) :
    MvPolynomial.eval s (aeval g q) = MvPolynomial.eval (fun i => MvPolynomial.eval s (g i)) q := by
  induction q using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p i hp => simp only [map_mul, hp, MvPolynomial.aeval_X, MvPolynomial.eval_X]

/-- The projection polynomials controlling the number of distinct complex roots. -/
def projPoly (P : MvPolynomial (Fin (n + 1)) ℝ) (k : ℕ) : MvPolynomial (Fin n) ℝ :=
  aeval (fun i : Fin (fdeg P) => MvPolynomial.C ((-1) ^ (i.1 + 1) / lcoef P) *
    (finSuccEquiv ℝ n P).coeff (fdeg P - (i.1 + 1))) (distG (fdeg P) k)

lemma eval_projPoly {P : MvPolynomial (Fin (n + 1)) ℝ} (hQ : QuasiMonic P) (k : ℕ)
    (s : Fin n → ℝ) :
    MvPolynomial.eval s (projPoly P k) =
      MvPolynomial.eval (vietaR (fiber P s) (fdeg P)) (distG (fdeg P) k) := by
  rw [projPoly, eval_aeval_mv]
  refine congrArg (fun v => MvPolynomial.eval v (distG (fdeg P) k)) (funext fun i => ?_)
  simp only [map_mul, MvPolynomial.coe_aeval_eq_eval, MvPolynomial.eval_C, vietaR, vieta,
    hQ.leadingCoeff_fiber, fiber_coeff]
  ring

/-- **Projection polynomials detect the number of distinct complex roots.** -/
theorem card_cRoots_fiber_iff {P : MvPolynomial (Fin (n + 1)) ℝ} (hQ : QuasiMonic P)
    (s : Fin n → ℝ) (m : ℕ) : (cRoots (fiber P s)).card = m ↔
      MvPolynomial.eval s (projPoly P m) ≠ 0 ∧
        ∀ k, m < k → MvPolynomial.eval s (projPoly P k) = 0 := by
  simp only [eval_projPoly hQ]
  exact card_cRoots_eq_iff (hQ.fiber_ne_zero s) (hQ.natDegree_fiber s) m

lemma card_cRoots_fiber_le {P : MvPolynomial (Fin (n + 1)) ℝ} (hQ : QuasiMonic P) (s : Fin n → ℝ) :
    (cRoots (fiber P s)).card ≤ fdeg P := by
  rw [← hQ.natDegree_fiber s, ← pC_natDegree]
  refine (Multiset.toFinset_card_le _).trans ?_
  exact Polynomial.card_roots' _

/-- **Delineability from the projection polynomials.** -/
theorem delin_of_projPoly {P : MvPolynomial (Fin (n + 1)) ℝ} (hQ : QuasiMonic P)
    {C : Set (Fin n → ℝ)} (hC : IsPreconnected C)
    (hz : ∀ k ≤ fdeg P, (∀ s ∈ C, MvPolynomial.eval s (projPoly P k) = 0) ∨
      (∀ s ∈ C, MvPolynomial.eval s (projPoly P k) ≠ 0)) : Delin P C := by
  by_cases hne : C.Nonempty
  · obtain ⟨s₀, hs₀⟩ := hne
    set m := (cRoots (fiber P s₀)).card
    refine delin_of_card hQ hC m fun s hs => ?_
    have h₀ := (card_cRoots_fiber_iff hQ s₀ m).1 rfl
    rw [card_cRoots_fiber_iff hQ s m]
    have hmle : m ≤ fdeg P := card_cRoots_fiber_le hQ s₀
    refine ⟨?_, fun k hk => ?_⟩
    · rcases hz m hmle with h | h
      · exact absurd (h s₀ hs₀) h₀.1
      · exact h s hs
    · by_cases hkd : k ≤ fdeg P
      · rcases hz k hkd with h | h
        · exact h s hs
        · exact absurd (h₀.2 k hk) (h s₀ hs₀)
      · -- above the degree the distinctness polynomial vanishes at every point
        have hs' := (card_cRoots_fiber_iff hQ s _).1 rfl
        exact hs'.2 k (lt_of_le_of_lt (card_cRoots_fiber_le hQ s) (not_le.1 hkd))
  · rw [Set.not_nonempty_iff_eq_empty] at hne
    subst hne
    exact ⟨⟨0, fun s hs => hs.elim⟩, fun j => continuousOn_empty _⟩

end StableAdams.ConnectiveComplexKTheory.SingularLocal
