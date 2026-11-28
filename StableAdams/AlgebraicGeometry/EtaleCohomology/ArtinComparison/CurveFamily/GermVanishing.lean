module

public import StableAdams.AlgebraicGeometry.EtaleCohomology.ArtinComparison.CurveFamily.FiberDiscWindow
public import StableAdams.AlgebraicGeometry.EtaleCohomology.ArtinComparison.SemialgebraicWindow.FiberVanishing
public import StableAdams.AlgebraicGeometry.EtaleCohomology.ArtinComparison.SemialgebraicWindow.Basic
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Tactic.Basify
import Mathlib.Tactic.ENatToNat
import Mathlib.Tactic.Lemma
import StableAdams.AlgebraicGeometry.EtaleCohomology.ArtinComparison.FiniteProjection.Proper
import StableAdams.AlgebraicGeometry.EtaleCohomology.ArtinComparison.SemialgebraicWindow.ProperBaseChange
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# No higher direct images of degree `≥ 2` for a curve family, at every base point

The relative comparison step for the curve-family
projection `σ = (x₁, …, x_m)` of a finite `G : ℂ[x₀, …, x_m] → A`, at an arbitrary base point `v` (in particular over
the image of a bad point). The window

  `K = {x | ‖x(G x₀)‖ ≤ R, Σᵢ ‖x(G xᵢ₊₁) - vᵢ‖² ≤ ε²}`

is a bounded semialgebraic window for any presentation of `A`, compact because `coordMap G` is proper. Its
fibre over `v` is the fibre disc window, which has no `H^{≥2}` once `R` is large. By proper base change
(`semi_fibre_zero`), every class of degree `n + 2` on `K` vanishes on `σ⁻¹(V) ∩ K` for an open `V ∋ v`: the germ
form of `R^{n+2}(σ|_K)_* = 0` at `v`, in the actual `ConstCoh` model.

* `nsqP`, **`eval_nsqP`**: `‖P‖²` as a real polynomial in real coordinates;
* `famQ`, **`mem_affSemiWin_famQ`**: the window inequalities;
* **`isBounded_famQ`**: boundedness from properness;
* `famFibreHomeo`: the fibre of the window is the fibre disc window;
* **`famWin_germ_zero`**.
-/

noncomputable section

open Set Topology CategoryTheory StableAdams.EtaleHomotopyType MvPolynomial

namespace StableAdams.AlgebraicPermutativeCategories.HigherKilling

open AffPt

variable {n : ℕ} {A : Type} [CommRing A] [Algebra ℂ A]

/-- `‖P‖²` as a real polynomial in the real coordinates. -/
def nsqP (P : MvPolynomial (Fin n) ℂ) : MvPolynomial (Fin (n + n)) ℝ :=
  rePartP (cpxSub P) ^ 2 + imPartP (cpxSub P) ^ 2

/-- **`nsqP` evaluates to the squared modulus.** -/
lemma eval_nsqP (q : MvPolynomial (Fin n) ℂ →ₐ[ℂ] A) (x : AffPt A) (P : MvPolynomial (Fin n) ℂ) :
    MvPolynomial.eval (ptReal q x) (nsqP P) = ‖MvPolynomial.eval (coordMap q x) P‖ ^ 2 := by
  rw [nsqP, map_add, map_pow, map_pow, eval_rePartP, eval_imPartP, eval_cpxSub, ptReal, cplxOf_realOf,
    Complex.sq_norm, Complex.normSq_apply]
  ring

variable {m : ℕ}

/-- The window inequalities. -/
def famQ (lift : A → MvPolynomial (Fin n) ℂ) (G : MvPolynomial (Fin (m + 1)) ℂ →ₐ[ℂ] A) (v : Fin m → ℂ)
    (R ε : ℝ) : Finset (MvPolynomial (Fin (n + n)) ℝ) := by
  classical
  let P₁ : MvPolynomial (Fin (n + n)) ℝ := C (R ^ 2) - nsqP (lift (G (X 0)))
  let P₂ : MvPolynomial (Fin (n + n)) ℝ := C (ε ^ 2) - ∑ i, nsqP (lift (G (X i.succ)) - C (v i))
  exact {P₁, P₂}

lemma eval_lift (q : MvPolynomial (Fin n) ℂ →ₐ[ℂ] A) (lift : A → MvPolynomial (Fin n) ℂ)
    (hlift : ∀ a, q (lift a) = a) (x : AffPt A) (a : A) :
    MvPolynomial.eval (coordMap q x) (lift a) = x a := by
  rw [← apply_q_eq_eval, hlift]

/-- **Membership in the window.** -/
theorem mem_affSemiWin_famQ (q : MvPolynomial (Fin n) ℂ →ₐ[ℂ] A) (lift : A → MvPolynomial (Fin n) ℂ)
    (hlift : ∀ a, q (lift a) = a) (G : MvPolynomial (Fin (m + 1)) ℂ →ₐ[ℂ] A) (v : Fin m → ℂ) {R ε : ℝ}
    (hR : 0 ≤ R) (x : AffPt A) :
    x ∈ affSemiWin q (famQ lift G v R ε) ↔
      ‖x (G (X 0))‖ ≤ R ∧ ∑ i, ‖x (G (X i.succ)) - v i‖ ^ 2 ≤ ε ^ 2 := by
  classical
  have h1 : MvPolynomial.eval (ptReal q x) (C (R ^ 2) - nsqP (lift (G (X 0)))) = R ^ 2 - ‖x (G (X 0))‖ ^ 2 := by
    rw [map_sub, eval_C, eval_nsqP, eval_lift q lift hlift]
  have h2 : MvPolynomial.eval (ptReal q x) (C (ε ^ 2) - ∑ i, nsqP (lift (G (X i.succ)) - C (v i))) =
      ε ^ 2 - ∑ i, ‖x (G (X i.succ)) - v i‖ ^ 2 := by
    rw [map_sub, eval_C, map_sum]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [eval_nsqP, map_sub, eval_lift q lift hlift, eval_C]
  simp only [affSemiWin, famQ, Set.mem_ofPred_eq, Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp,
    forall_eq, h1, h2, sub_nonneg]
  rw [sq_le_sq₀ (norm_nonneg _) hR]

/-- **The window is bounded**: `coordMap G` is proper. -/
theorem isBounded_famQ (q : MvPolynomial (Fin n) ℂ →ₐ[ℂ] A) (hq : Function.Surjective q)
    (S : Finset (MvPolynomial (Fin n) ℂ)) (hS : Ideal.span (S : Set (MvPolynomial (Fin n) ℂ)) = RingHom.ker q)
    (lift : A → MvPolynomial (Fin n) ℂ) (hlift : ∀ a, q (lift a) = a) (G : MvPolynomial (Fin (m + 1)) ℂ →ₐ[ℂ] A)
    (hG : (G : MvPolynomial (Fin (m + 1)) ℂ →+* A).Finite) (v : Fin m → ℂ) {R ε : ℝ} (hR : 0 ≤ R) (hε : 0 ≤ ε) :
    Bornology.IsBounded (semiWin (realSys S) (famQ lift G v R ε)) := by
  let B : Set (Fin (m + 1) → ℂ) := {z | ‖z 0‖ ≤ R ∧ ∀ i : Fin m, ‖z i.succ - v i‖ ≤ ε}
  have hBc : IsCompact B := by
    refine Metric.isCompact_of_isClosed_isBounded ?_ ?_
    · refine IsClosed.inter (s₁ := {z : Fin (m + 1) → ℂ | ‖z 0‖ ≤ R})
        (s₂ := {z : Fin (m + 1) → ℂ | ∀ i : Fin m, ‖z i.succ - v i‖ ≤ ε})
        (isClosed_le (continuous_norm.comp (_root_.continuous_apply (A := fun _ : Fin (m + 1) => ℂ) 0))
          continuous_const) ?_
      have hcl : IsClosed (⋂ i : Fin m, {z : Fin (m + 1) → ℂ | ‖z i.succ - v i‖ ≤ ε}) :=
        isClosed_iInter fun i =>
          isClosed_le (continuous_norm.comp ((_root_.continuous_apply _).sub continuous_const)) continuous_const
      have heq : {z : Fin (m + 1) → ℂ | ∀ i : Fin m, ‖z i.succ - v i‖ ≤ ε} =
          ⋂ i : Fin m, {z : Fin (m + 1) → ℂ | ‖z i.succ - v i‖ ≤ ε} := by
        ext z; simp
      exact (congrArg IsClosed heq).mpr hcl
    · refine (Metric.isBounded_closedBall (x := (0 : Fin (m + 1) → ℂ))
        (r := R + ε + ∑ i, ‖v i‖)).subset fun z hz => ?_
      rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg (by positivity)]
      intro j
      refine Fin.cases ?_ (fun i => ?_) j
      · have := hz.1
        have : 0 ≤ ε + ∑ i, ‖v i‖ := by positivity
        linarith
      · have h1 := hz.2 i
        have h2 : ‖z i.succ‖ ≤ ‖z i.succ - v i‖ + ‖v i‖ := by
          have := norm_add_le (z i.succ - v i) (v i)
          rwa [sub_add_cancel] at this
        have h3 := Finset.single_le_sum (f := fun i => ‖v i‖) (fun i _ => norm_nonneg _) (Finset.mem_univ i)
        linarith
  have hKc : IsCompact (coordMap G ⁻¹' B) := (isProperMap_coordMap (g := G) hG).isCompact_preimage hBc
  refine ((hKc.image (continuous_ptReal q)).isBounded).subset fun w hw => ?_
  have hw' : w ∈ range (ptReal q) := by rw [range_ptReal q hq S hS]; exact hw.1
  obtain ⟨x, rfl⟩ := hw'
  have hx : x ∈ affSemiWin q (famQ lift G v R ε) := hw.2
  rw [mem_affSemiWin_famQ q lift hlift G v hR] at hx
  refine ⟨x, ⟨hx.1, fun i => ?_⟩, rfl⟩
  have := Finset.single_le_sum (f := fun i => ‖x (G (X i.succ)) - v i‖ ^ 2) (fun i _ => sq_nonneg _)
    (Finset.mem_univ i)
  exact (sq_le_sq₀ (norm_nonneg _) hε).1 (this.trans hx.2)

/-- **The fibre of the window over `v` is the fibre disc window.** -/
def famFibreHomeo (q : MvPolynomial (Fin n) ℂ →ₐ[ℂ] A) (lift : A → MvPolynomial (Fin n) ℂ)
    (hlift : ∀ a, q (lift a) = a) (G : MvPolynomial (Fin (m + 1)) ℂ →ₐ[ℂ] A) (v : Fin m → ℂ) {R ε : ℝ}
    (hR : 0 ≤ R) :
    {x : TopCat.of (affSemiWin q (famQ lift G v R ε)) | x.1 ∈ cpxZero (fibreT (fun i => G (X i.succ)) v)} ≃ₜ
      fibreDiscSet G v R where
  toFun x := ⟨x.1.1, fun i => congrFun ((mem_cpxZero_fibreT _ v x.1.1).1 x.2) i,
    ((mem_affSemiWin_famQ q lift hlift G v hR x.1.1).1 x.1.2).1⟩
  invFun y := ⟨⟨y.1, (mem_affSemiWin_famQ q lift hlift G v hR y.1).2 ⟨y.2.2, by
      simp only [y.2.1, sub_self, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
        Finset.sum_const_zero]
      positivity⟩⟩, (mem_cpxZero_fibreT _ v y.1).2 (funext y.2.1)⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

/-- **Germ vanishing of `R^{n+2}` of the curve family at every base point.** For every `v` there is a radius `R₀`
such that for all `R ≥ R₀` and `ε ≥ 0`, every class of degree `n + 2` on the compact window
`K = {‖x(G x₀)‖ ≤ R, Σ ‖x(G xᵢ₊₁) - vᵢ‖² ≤ ε²}` vanishes on `σ⁻¹(V) ∩ K` for some open `V ∋ v`. -/
theorem famWin_germ_zero (k : Type) [Field k] (q : MvPolynomial (Fin n) ℂ →ₐ[ℂ] A) (hq : Function.Surjective q)
    (S : Finset (MvPolynomial (Fin n) ℂ)) (hS : Ideal.span (S : Set (MvPolynomial (Fin n) ℂ)) = RingHom.ker q)
    (lift : A → MvPolynomial (Fin n) ℂ) (hlift : ∀ a, q (lift a) = a) (G : MvPolynomial (Fin (m + 1)) ℂ →ₐ[ℂ] A)
    (hG : (G : MvPolynomial (Fin (m + 1)) ℂ →+* A).Finite) (v : Fin m → ℂ) :
    ∃ R₀ : ℝ, 0 < R₀ ∧ ∀ R, R₀ ≤ R → ∀ ε : ℝ, 0 ≤ ε → ∀ (j : ℕ)
      (c : ConstCoh.H k (TopCat.toSSet.obj (TopCat.of (affSemiWin q (famQ lift G v R ε)))) (j + 2)),
      ∃ V : Set (Fin m → ℂ), IsOpen V ∧ v ∈ V ∧
        ConstCoh.Hmap k (TopCat.toSSet.map (inclU
          ((fun x : TopCat.of (affSemiWin q (famQ lift G v R ε)) =>
            tupleEval (fun i => G (X i.succ)) x.1) ⁻¹' V))) (j + 2) c = 0 := by
  obtain ⟨R₀, hR₀, hfib⟩ := fibre_disc_two G k hG v
  refine ⟨R₀, hR₀, fun R hR ε hε j c => ?_⟩
  have hR0 : 0 ≤ R := hR₀.le.trans hR
  have hbd := isBounded_famQ q hq S hS lift hlift G hG v hR0 hε
  refine semi_fibre_zero k q hq S hS lift hlift _ hbd (fun i => G (X i.succ)) v c ?_
  exact constCoh_eq_zero_of_homeo k (famFibreHomeo q lift hlift G v hR0) (j + 2) (hfib R hR j) _

end StableAdams.AlgebraicPermutativeCategories.HigherKilling
