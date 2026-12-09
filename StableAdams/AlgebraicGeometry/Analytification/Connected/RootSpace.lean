module

public import StableAdams.Analysis.Complex.Polynomial.SimpleRootLocalHomeomorph
public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.FieldTheory.Separable
import Mathlib.Analysis.Analytic.Polynomial
import Mathlib.Analysis.Calculus.Deriv.Pi
import Mathlib.Analysis.LocallyConvex.AbsConvexOpen
import Mathlib.Analysis.Polynomial.CauchyBound
import Mathlib.RingTheory.WittVector.IsPoly
import Mathlib.Tactic.Basify
import Mathlib.Tactic.ENatToNat
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.Linter.Style
import Mathlib.Tactic.Polynomial.Basic
import Mathlib.Tactic.ReduceModChar
import Mathlib.Tactic.TypeStar
import Mathlib.Topology.Algebra.MvPolynomial
import StableAdams.Analysis.Complex.Polynomial.AnalyticRootBranch
import StableAdams.AlgebraicGeometry.Analytification.Connected.NonvanishingLocus
import StableAdams.Analysis.Complex.Polynomial.GrowthBoundOffHypersurface
import Std.Internal.Order.Automation
import Std.Tactic.BVDecide.Normalize.Prop
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Root spaces of irreducible polynomials over a generic locus are path connected

Let `Q ∈ R[T]`, `R = ℂ[y₁, …, y_d]`, be monic and irreducible, and `g ∈ R` nonzero such that `Q(y, ·)` is
separable whenever `g(y) ≠ 0`. The root space
`roots Q g = {(y, t) | Q(y, t) = 0 ∧ g(y) ≠ 0} ⊆ ℂ^d × ℂ` is **path connected**
(`pathConnectedSpace_roots`).

Proof. For a clopen `S` of the root space, the fibre `S_y` is locally given by analytic simple-root branches
(`exists_branch`, from `PrimitiveLinearCombination.exists_analytic_root_branch`), so its cardinality is locally constant
(hence constant on the path-connected generic locus) and the coefficients of `∏_{t ∈ S_y} (T - t)` are
continuous, separately holomorphic and polynomially bounded (Cauchy's root bound) on `{g ≠ 0}`; by
`MultiPolyGrowth.eq_mvpoly_of_growth` they are polynomials. This gives a monic `G ∈ R[T]` dividing `Q`
(division with remainder, the remainder vanishing on the generic locus), so `G = Q` by irreducibility and
`S` is everything. Path connectedness follows from connectedness and the path-connected graph neighbourhoods
of the branches.
-/

open Polynomial Topology Filter Set

namespace StableAdams.AlgebraicPermutativeCategories

namespace RootConnected

variable {d : ℕ}

/-- The fibre polynomial `Q(y, ·)`. -/
noncomputable def fib (Q : (MvPolynomial (Fin d) ℂ)[X]) (y : Fin d → ℂ) : ℂ[X] := Q.map (MvPolynomial.eval y)

/-- The root space over the generic locus `{g ≠ 0}`. -/
noncomputable def roots (Q : (MvPolynomial (Fin d) ℂ)[X]) (g : MvPolynomial (Fin d) ℂ) : Set ((Fin d → ℂ) × ℂ) :=
  RootLocal.RootSet (fib Q) (fun p => MvPolynomial.eval p.1 g)

variable (Q : (MvPolynomial (Fin d) ℂ)[X]) (g : MvPolynomial (Fin d) ℂ)

lemma coeff_fib (y : Fin d → ℂ) (i : ℕ) : (fib Q y).coeff i = MvPolynomial.eval y (Q.coeff i) := coeff_map _ _

lemma continuous_coeff_fib (i : ℕ) : Continuous fun y => (fib Q y).coeff i := by
  simp_rw [coeff_fib]; exact MvPolynomial.continuous_eval _

lemma mem_rootsSet {p : (Fin d → ℂ) × ℂ} : p ∈ roots Q g ↔ (fib Q p.1).eval p.2 = 0 ∧ MvPolynomial.eval p.1 g ≠ 0 :=
  Iff.rfl

lemma fibEval_eq (p : (Fin d → ℂ) × ℂ) :
    (fib Q p.1).eval p.2 = ∑ i ∈ Finset.range (Q.natDegree + 1), MvPolynomial.eval p.1 (Q.coeff i) * p.2 ^ i := by
  rw [eval_eq_sum_range' (p := fib Q p.1) (Nat.lt_succ_of_le (natDegree_map_le))]
  simp_rw [coeff_fib]

lemma analyticAt_fibEval (p₀ : (Fin d → ℂ) × ℂ) :
    AnalyticAt ℂ (fun p : (Fin d → ℂ) × ℂ => (fib Q p.1).eval p.2) p₀ := by
  have : (fun p : (Fin d → ℂ) × ℂ => (fib Q p.1).eval p.2) =
      ∑ i ∈ Finset.range (Q.natDegree + 1), fun p : (Fin d → ℂ) × ℂ =>
        MvPolynomial.eval p.1 (Q.coeff i) * p.2 ^ i := by
    funext p; rw [fibEval_eq, Finset.sum_apply]
  rw [this]
  refine Finset.analyticAt_sum _ fun i _ => ?_
  refine AnalyticAt.mul ?_ (analyticAt_snd.pow i)
  exact (AnalyticOnNhd.eval_mvPolynomial (Q.coeff i) p₀.1 (Set.mem_univ _)).comp analyticAt_fst

variable {Q g}

lemma monic_fib (hQ : Q.Monic) (y : Fin d → ℂ) : (fib Q y).Monic := hQ.map _

lemma natDegree_fib (hQ : Q.Monic) (y : Fin d → ℂ) : (fib Q y).natDegree = Q.natDegree := hQ.natDegree_map _

lemma derivative_ne_zero_of_separable {p : ℂ[X]} (hp : p.Separable) {t : ℂ} (ht : p.eval t = 0) :
    p.derivative.eval t ≠ 0 :=
  hp.eval₂_derivative_ne_zero (RingHom.id ℂ) ht

lemma card_roots_toFinset_of_separable (hQ : Q.Monic) {y : Fin d → ℂ} (hs : (fib Q y).Separable) :
    (fib Q y).roots.toFinset.card = Q.natDegree := by
  rw [Multiset.toFinset_card_of_nodup (nodup_roots hs), IsAlgClosed.card_roots_eq_natDegree, natDegree_fib hQ]

/-! ### Analytic simple-root branches -/

/-- An analytic branch of roots of `Q` through `(y₀, t₀)`, unique near `(y₀, t₀)`. -/
structure Branch (Q : (MvPolynomial (Fin d) ℂ)[X]) (y₀ : Fin d → ℂ) (t₀ : ℂ) (τ : (Fin d → ℂ) → ℂ) : Prop where
  an : AnalyticAt ℂ τ y₀
  val : τ y₀ = t₀
  root : ∀ᶠ y in 𝓝 y₀, (fib Q y).eval (τ y) = 0
  uniq : ∀ᶠ p in 𝓝 (y₀, t₀), (fib Q p.1).eval p.2 = 0 → p.2 = τ p.1

theorem exists_branch {y₀ : Fin d → ℂ} (hs : (fib Q y₀).Separable) {t₀ : ℂ} (ht : (fib Q y₀).eval t₀ = 0) :
    ∃ τ, Branch Q y₀ t₀ τ := by
  obtain ⟨τ, h1, h2, h3, h4⟩ := PrimitiveLinearCombination.exists_analytic_root_branch
    (Φ₂ := fun p : (Fin d → ℂ) × ℂ => (fib Q p.1).eval p.2) (u₀ := y₀) (t₀ := t₀)
    (analyticAt_fibEval Q _) ht ((fib Q y₀).hasDerivAt t₀) (derivative_ne_zero_of_separable hs ht)
  exact ⟨τ, ⟨h1, h2, h3, h4⟩⟩

variable (hQ : Q.Monic) (hsep : ∀ y, MvPolynomial.eval y g ≠ 0 → (fib Q y).Separable)

include hQ in
/-- **Near a generic point, the roots are exactly the branch values.** -/
theorem eventually_roots_eq {y₀ : Fin d → ℂ} (hs : (fib Q y₀).Separable) (τ : ℂ → (Fin d → ℂ) → ℂ)
    (hτ : ∀ t ∈ (fib Q y₀).roots.toFinset, Branch Q y₀ t (τ t)) :
    ∀ᶠ y in 𝓝 y₀, (∀ t ∈ (fib Q y₀).roots.toFinset, (fib Q y).eval (τ t y) = 0) ∧
      Set.InjOn (fun t => τ t y) ((fib Q y₀).roots.toFinset : Set ℂ) ∧
      (fib Q y).roots.toFinset = (fib Q y₀).roots.toFinset.image (fun t => τ t y) := by
  set Z := (fib Q y₀).roots.toFinset
  have h1 : ∀ᶠ y in 𝓝 y₀, ∀ t ∈ Z, (fib Q y).eval (τ t y) = 0 :=
    (eventually_all_finset Z).2 fun t ht => (hτ t ht).root
  have h2 : ∀ᶠ y in 𝓝 y₀, ∀ q ∈ Z ×ˢ Z, q.1 ≠ q.2 → τ q.1 y ≠ τ q.2 y := by
    refine (eventually_all_finset _).2 fun q hq => ?_
    by_cases hne : q.1 = q.2
    · exact Eventually.of_forall fun _ h => absurd hne h
    · have hc : ContinuousAt (fun y => τ q.1 y - τ q.2 y) y₀ :=
        (hτ _ (Finset.mem_product.1 hq).1).an.continuousAt.sub (hτ _ (Finset.mem_product.1 hq).2).an.continuousAt
      have hv : τ q.1 y₀ - τ q.2 y₀ ≠ 0 := by
        rw [(hτ _ (Finset.mem_product.1 hq).1).val, (hτ _ (Finset.mem_product.1 hq).2).val]
        exact sub_ne_zero.2 hne
      filter_upwards [hc.eventually_ne hv] with y hy _
      exact sub_ne_zero.1 hy
  filter_upwards [h1, h2] with y hy1 hy2
  have hinj : Set.InjOn (fun t => τ t y) (Z : Set ℂ) := fun a ha b hb hab => by
    by_contra hne
    exact hy2 (a, b) (Finset.mem_product.2 ⟨ha, hb⟩) hne hab
  refine ⟨hy1, hinj, ?_⟩
  have hsub : Z.image (fun t => τ t y) ⊆ (fib Q y).roots.toFinset := by
    intro s hs'
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.1 hs'
    rw [Multiset.mem_toFinset, mem_roots (monic_fib hQ y).ne_zero]
    exact hy1 t ht
  refine (Finset.eq_of_subset_of_card_le hsub ?_).symm
  rw [Finset.card_image_of_injOn hinj, card_roots_toFinset_of_separable hQ hs, ← natDegree_fib hQ y]
  exact (Multiset.toFinset_card_le _).trans (card_roots' _)

/-! ### Growth bounds -/

/-- Polynomial growth of a complex polynomial function. -/
theorem mv_growth (p : MvPolynomial (Fin d) ℂ) :
    ∃ D : ℝ, 0 ≤ D ∧ ∃ N : ℕ, ∀ y : Fin d → ℂ, ‖MvPolynomial.eval y p‖ ≤ D * (1 + ‖y‖) ^ N := by
  induction p using MvPolynomial.induction_on with
  | C a => exact ⟨‖a‖, norm_nonneg _, 0, fun y => by simp⟩
  | add p q hp hq =>
    obtain ⟨Dp, hDp, Np, hp⟩ := hp
    obtain ⟨Dq, hDq, Nq, hq⟩ := hq
    refine ⟨Dp + Dq, by positivity, max Np Nq, fun y => ?_⟩
    have h1 : (1 : ℝ) ≤ 1 + ‖y‖ := by linarith [norm_nonneg y]
    rw [map_add]
    refine (norm_add_le _ _).trans ?_
    have e1 := pow_le_pow_right₀ h1 (le_max_left Np Nq)
    have e2 := pow_le_pow_right₀ h1 (le_max_right Np Nq)
    nlinarith [hp y, hq y, mul_le_mul_of_nonneg_left e1 hDp, mul_le_mul_of_nonneg_left e2 hDq]
  | mul_X p i hp =>
    obtain ⟨Dp, hDp, Np, hp⟩ := hp
    refine ⟨Dp, hDp, Np + 1, fun y => ?_⟩
    rw [map_mul, MvPolynomial.eval_X, norm_mul, pow_succ, ← mul_assoc]
    have hyi : ‖y i‖ ≤ 1 + ‖y‖ := (norm_le_pi_norm y i).trans (by linarith)
    exact mul_le_mul (hp y) hyi (norm_nonneg _) (by positivity)

/-- The Cauchy-type root bound `1 + ∑_{i < m} ‖Q_i(y)‖`. -/
noncomputable def rootBound (Q : (MvPolynomial (Fin d) ℂ)[X]) (y : Fin d → ℂ) : ℝ :=
  1 + ∑ i ∈ Finset.range Q.natDegree, ‖MvPolynomial.eval y (Q.coeff i)‖

lemma one_le_rootBound (y : Fin d → ℂ) : 1 ≤ rootBound Q y :=
  le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => norm_nonneg _)

include hQ in
lemma norm_le_rootBound {y : Fin d → ℂ} {t : ℂ} (ht : (fib Q y).eval t = 0) : ‖t‖ ≤ rootBound Q y := by
  have hlt := IsRoot.norm_lt_cauchyBound (monic_fib hQ y).ne_zero ht
  have hc : (cauchyBound (fib Q y) : ℝ) ≤ rootBound Q y := by
    rw [cauchyBound, (monic_fib hQ y).leadingCoeff, nnnorm_one, div_one, NNReal.coe_add, NNReal.coe_one,
      add_comm, rootBound, natDegree_fib hQ]
    refine add_le_add_right ?_ 1
    have : (Finset.range Q.natDegree).sup (fun i => ‖(fib Q y).coeff i‖₊) ≤
        ∑ i ∈ Finset.range Q.natDegree, ‖(fib Q y).coeff i‖₊ :=
      Finset.sup_le fun i hi => Finset.single_le_sum (f := fun i => ‖(fib Q y).coeff i‖₊)
        (fun _ _ => by positivity) hi
    refine (NNReal.coe_le_coe.2 this).trans (le_of_eq ?_)
    rw [NNReal.coe_sum]
    simp_rw [coe_nnnorm, coeff_fib]
  exact (show (‖t‖ : ℝ) < cauchyBound (fib Q y) from by exact_mod_cast hlt).le.trans hc

lemma rootBound_growth : ∃ D : ℝ, 0 ≤ D ∧ ∃ N : ℕ, ∀ y : Fin d → ℂ, rootBound Q y ≤ D * (1 + ‖y‖) ^ N := by
  choose D hD N hN using fun i => mv_growth (Q.coeff i)
  refine ⟨1 + ∑ i ∈ Finset.range Q.natDegree, D i, add_nonneg zero_le_one (Finset.sum_nonneg fun i _ => hD i),
    ∑ i ∈ Finset.range Q.natDegree, N i, fun y => ?_⟩
  have h1 : (1 : ℝ) ≤ 1 + ‖y‖ := by linarith [norm_nonneg y]
  have hP : (1 : ℝ) ≤ (1 + ‖y‖) ^ ∑ i ∈ Finset.range Q.natDegree, N i := one_le_pow₀ h1
  rw [rootBound, add_mul, one_mul, Finset.sum_mul]
  refine add_le_add hP (Finset.sum_le_sum fun i hi => (hN i y).trans ?_)
  exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h1 (Finset.single_le_sum (fun _ _ => Nat.zero_le _) hi))
    (hD i)

/-! ### Coefficients of products of linear factors -/

lemma coeff_X_sub_C_mul (c : ℂ) (p : ℂ[X]) (i : ℕ) :
    ((X - C c) * p).coeff i = (if i = 0 then 0 else p.coeff (i - 1)) - c * p.coeff i := by
  rw [sub_mul, coeff_sub, coeff_C_mul]
  rcases i with _ | i
  · simp
  · simp [coeff_X_mul]

theorem differentiableAt_coeff_prod {ι E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] (J : Finset ι)
    (F : ι → E → ℂ) {y₀ : E} (hF : ∀ j ∈ J, DifferentiableAt ℂ (F j) y₀) :
    ∀ i, DifferentiableAt ℂ (fun y => (∏ j ∈ J, (X - C (F j y))).coeff i) y₀ := by
  classical
  induction J using Finset.induction_on with
  | empty => intro i; simp only [Finset.prod_empty]; exact differentiableAt_const _
  | insert a J haJ ih =>
    intro i
    have ih' := ih fun j hj => hF j (Finset.mem_insert_of_mem hj)
    simp_rw [Finset.prod_insert haJ, coeff_X_sub_C_mul]
    refine DifferentiableAt.sub ?_ ((hF a (Finset.mem_insert_self a J)).mul (ih' i))
    split_ifs
    · exact differentiableAt_const _
    · exact ih' _

/-! ### Fibres of a subset of the root space -/

open Classical in
/-- Membership of `(y, t)` in `S`. -/
def memS (S : Set (roots Q g)) (y : Fin d → ℂ) (t : ℂ) : Prop := ∃ h : (y, t) ∈ roots Q g, (⟨(y, t), h⟩ : roots Q g) ∈ S

open Classical in
/-- The fibre of `S` over `y`. -/
noncomputable def fiberSet (S : Set (roots Q g)) (y : Fin d → ℂ) : Finset ℂ :=
  (fib Q y).roots.toFinset.filter (memS S y)

/-- `∏_{t ∈ S_y} (T - t)`. -/
noncomputable def fiberPoly (S : Set (roots Q g)) (y : Fin d → ℂ) : ℂ[X] := ∏ t ∈ fiberSet S y, (X - C t)

open Classical in
lemma fiberSet_sub (S : Set (roots Q g)) (y : Fin d → ℂ) : fiberSet S y ⊆ (fib Q y).roots.toFinset :=
  Finset.filter_subset _ _

include hQ in
lemma fiberPoly_coeff_le (S : Set (roots Q g)) (y : Fin d → ℂ) (i : ℕ) :
    ‖(fiberPoly S y).coeff i‖ ≤ rootBound Q y ^ Q.natDegree * Q.natDegree.choose (Q.natDegree / 2) := by
  have hmon : (fiberPoly S y).Monic := monic_prod_of_monic _ _ fun t _ => monic_X_sub_C t
  have hdeg : (fiberPoly S y).natDegree ≤ Q.natDegree := by
    rw [fiberPoly, natDegree_finsetProd_X_sub_C_eq_card, ← natDegree_fib hQ y]
    exact (Finset.card_le_card (fiberSet_sub S y)).trans ((Multiset.toFinset_card_le _).trans (card_roots' _))
  have h4 : ∀ z ∈ ((fiberPoly S y).map (RingHom.id ℂ)).roots, ‖z‖ ≤ rootBound Q y := by
    intro z hz
    rw [Polynomial.map_id, fiberPoly, roots_prod_X_sub_C] at hz
    have hz' := fiberSet_sub S y hz
    rw [Multiset.mem_toFinset, mem_roots (monic_fib hQ y).ne_zero] at hz'
    exact norm_le_rootBound hQ hz'
  have := coeff_bdd_of_roots_le (RingHom.id ℂ) hmon (IsAlgClosed.splits _) hdeg h4 i
  rwa [Polynomial.map_id, max_eq_left (one_le_rootBound y)] at this

include hQ hsep in
/-- **Local structure of the fibres of a clopen set.** -/
theorem eventually_fiberSet {S : Set (roots Q g)} (hS : IsClopen S) {y₀ : Fin d → ℂ}
    (hy₀ : MvPolynomial.eval y₀ g ≠ 0) (τ : ℂ → (Fin d → ℂ) → ℂ)
    (hτ : ∀ t ∈ (fib Q y₀).roots.toFinset, Branch Q y₀ t (τ t)) :
    ∀ᶠ y in 𝓝 y₀, Set.InjOn (fun t => τ t y) ((fib Q y₀).roots.toFinset : Set ℂ) ∧
      fiberSet S y = (fiberSet S y₀).image (fun t => τ t y) := by
  classical
  set Z := (fib Q y₀).roots.toFinset
  obtain ⟨O, hO, hOS⟩ := isOpen_induced_iff.1 hS.isOpen
  obtain ⟨O', hO', hOS'⟩ := isOpen_induced_iff.1 hS.compl.isOpen
  have hmem0 : ∀ t ∈ Z, (y₀, t) ∈ roots Q g := fun t ht =>
    ⟨(mem_roots (monic_fib hQ y₀).ne_zero).1 (Multiset.mem_toFinset.1 ht), hy₀⟩
  -- each branch eventually stays on the side of `S` of its base point
  have hside : ∀ t ∈ Z, ∀ᶠ y in 𝓝 y₀, (memS S y₀ t → (y, τ t y) ∈ O) ∧ (¬ memS S y₀ t → (y, τ t y) ∈ O') := by
    intro t ht
    have hc : ContinuousAt (fun y => (y, τ t y)) y₀ := continuousAt_id.prodMk (hτ t ht).an.continuousAt
    have hv : (fun y => (y, τ t y)) y₀ = (y₀, t) := by simp [(hτ t ht).val]
    by_cases hm : memS S y₀ t
    · obtain ⟨h, hS'⟩ := hm
      have : (y₀, t) ∈ O := by
        have : (⟨(y₀, t), h⟩ : roots Q g) ∈ Subtype.val ⁻¹' O := hOS ▸ hS'
        exact this
      filter_upwards [hc.eventually_mem (hv ▸ hO.mem_nhds this)] with y hy
      exact ⟨fun _ => hy, fun hn => absurd ⟨h, hS'⟩ hn⟩
    · have : (y₀, t) ∈ O' := by
        have : (⟨(y₀, t), hmem0 t ht⟩ : roots Q g) ∈ Subtype.val ⁻¹' O' := hOS' ▸ fun hS' => hm ⟨_, hS'⟩
        exact this
      filter_upwards [hc.eventually_mem (hv ▸ hO'.mem_nhds this)] with y hy
      exact ⟨fun h => absurd h hm, fun _ => hy⟩
  have hg : ∀ᶠ y in 𝓝 y₀, MvPolynomial.eval y g ≠ 0 :=
    (MvPolynomial.continuous_eval g).continuousAt.eventually_ne hy₀
  filter_upwards [eventually_roots_eq hQ (hsep y₀ hy₀) τ hτ, (eventually_all_finset Z).2 hside, hg] with
    y ⟨hroot, hinj, heq⟩ hside' hgy
  refine ⟨hinj, ?_⟩
  -- membership of the branch points
  have hmemy : ∀ t ∈ Z, (memS S y (τ t y) ↔ memS S y₀ t) := by
    intro t ht
    have hr : (y, τ t y) ∈ roots Q g := ⟨hroot t ht, hgy⟩
    constructor
    · intro hm
      by_contra hn
      obtain ⟨h, hS'⟩ := hm
      have : (⟨(y, τ t y), h⟩ : roots Q g) ∈ Subtype.val ⁻¹' O' := (hside' t ht).2 hn
      rw [hOS'] at this
      exact this hS'
    · intro hm
      have : (⟨(y, τ t y), hr⟩ : roots Q g) ∈ Subtype.val ⁻¹' O := (hside' t ht).1 hm
      rw [hOS] at this
      exact ⟨hr, this⟩
  ext s
  simp only [fiberSet, Finset.mem_filter, Finset.mem_image, heq]
  constructor
  · rintro ⟨⟨t, ht, rfl⟩, hm⟩
    exact ⟨t, ⟨ht, (hmemy t ht).1 hm⟩, rfl⟩
  · rintro ⟨t, ⟨ht, hm⟩, rfl⟩
    exact ⟨⟨t, ht, rfl⟩, (hmemy t ht).2 hm⟩

include hQ hsep in
lemma exists_branches {y₀ : Fin d → ℂ} (hy₀ : MvPolynomial.eval y₀ g ≠ 0) :
    ∃ τ : ℂ → (Fin d → ℂ) → ℂ, ∀ t ∈ (fib Q y₀).roots.toFinset, Branch Q y₀ t (τ t) := by
  have hb : ∀ t ∈ (fib Q y₀).roots.toFinset, ∃ τ, Branch Q y₀ t τ := fun t ht =>
    exists_branch (hsep y₀ hy₀) ((mem_roots (monic_fib hQ y₀).ne_zero).1 (Multiset.mem_toFinset.1 ht))
  choose! τ hτ using hb
  exact ⟨τ, hτ⟩

include hQ hsep in
theorem continuousAt_card_fiberSet {S : Set (roots Q g)} (hS : IsClopen S) {y₀ : Fin d → ℂ}
    (hy₀ : MvPolynomial.eval y₀ g ≠ 0) : ContinuousAt (fun y => (fiberSet S y).card) y₀ := by
  obtain ⟨τ, hτ⟩ := exists_branches hQ hsep hy₀
  refine (continuousAt_const (y := (fiberSet S y₀).card)).congr ?_
  filter_upwards [eventually_fiberSet hQ hsep hS hy₀ τ hτ] with y ⟨hinj, heq⟩
  rw [heq]
  exact (Finset.card_image_of_injOn (hinj.mono (Finset.coe_subset.2 (fiberSet_sub S y₀)))).symm

include hQ hsep in
theorem differentiableAt_fiberPoly_coeff {S : Set (roots Q g)} (hS : IsClopen S) {y₀ : Fin d → ℂ}
    (hy₀ : MvPolynomial.eval y₀ g ≠ 0) (i : ℕ) : DifferentiableAt ℂ (fun y => (fiberPoly S y).coeff i) y₀ := by
  obtain ⟨τ, hτ⟩ := exists_branches hQ hsep hy₀
  have hd := differentiableAt_coeff_prod (fiberSet S y₀) τ
    (fun t ht => (hτ t (fiberSet_sub S y₀ ht)).an.differentiableAt) i
  refine hd.congr_of_eventuallyEq ?_
  filter_upwards [eventually_fiberSet hQ hsep hS hy₀ τ hτ] with y ⟨hinj, heq⟩
  simp only [fiberPoly, heq]
  rw [Finset.prod_image fun a ha b hb hab =>
    hinj (Finset.coe_subset.2 (fiberSet_sub S y₀) ha) (Finset.coe_subset.2 (fiberSet_sub S y₀) hb) hab]

include hQ in
lemma fib_eq_prod {y : Fin d → ℂ} (hs : (fib Q y).Separable) :
    fib Q y = ∏ t ∈ (fib Q y).roots.toFinset, (X - C t) := by
  rw [Finset.prod_eq_multiset_prod, Multiset.toFinset_val, (nodup_roots hs).dedup]
  exact (prod_multiset_X_sub_C_of_monic_of_roots_card_eq (monic_fib hQ y)
    IsAlgClosed.card_roots_eq_natDegree).symm

include hQ hsep in
/-- **No proper clopen subsets** of the root space. -/
theorem preconnectedSpace_roots (hQi : Irreducible Q) (hg : g ≠ 0) : PreconnectedSpace (roots Q g) := by
  classical
  refine preconnectedSpace_iff_clopen.2 fun S hS => ?_
  rcases S.eq_empty_or_nonempty with h | ⟨⟨⟨y₁, t₁⟩, hr₁⟩, hq₁⟩
  · exact Or.inl h
  right
  set U := GenericLocus.locus g
  have hU : IsPreconnected U := (GenericLocus.isPathConnected_polynomial_nonvanishing g hg).isConnected.isPreconnected
  have hy₁ : y₁ ∈ U := hr₁.2
  -- the fibre cardinality is constant
  set k₁ := (fiberSet S y₁).card
  have hk : ∀ y ∈ U, (fiberSet S y).card = k₁ := fun y hy =>
    hU.constant (Y := ℕ) (f := fun y => (fiberSet S y).card)
      (fun z hz => (continuousAt_card_fiberSet hQ hsep hS hz).continuousWithinAt) hy hy₁
  have ht₁ : t₁ ∈ fiberSet S y₁ := Finset.mem_filter.2
    ⟨Multiset.mem_toFinset.2 ((mem_roots (monic_fib hQ y₁).ne_zero).2 hr₁.1), hr₁, hq₁⟩
  have hk₁ : 0 < k₁ := Finset.card_pos.2 ⟨t₁, ht₁⟩
  -- the coefficients are polynomials
  obtain ⟨D, hD, N, hDN⟩ := rootBound_growth (Q := Q)
  set m := Q.natDegree
  have hyp : ∀ i, MultiPolyGrowth.Hyp g (fun y => (fiberPoly S y).coeff i) (N * m) (D ^ m * m.choose (m / 2)) := by
    intro i
    refine ⟨fun y hy => (differentiableAt_fiberPoly_coeff hQ hsep hS hy i).continuousAt.continuousWithinAt,
      fun y hy j => ?_, fun y _ => ?_⟩
    · have h := differentiableAt_fiberPoly_coeff hQ hsep hS (y₀ := Function.update y j (y j))
        (by rwa [Function.update_eq_self]) i
      exact h.comp (y j) (hasDerivAt_update y j (y j)).differentiableAt
    · refine (fiberPoly_coeff_le hQ S y i).trans ?_
      have h0 : 0 ≤ rootBound Q y := zero_le_one.trans (one_le_rootBound y)
      have := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ h0 (hDN y) m)
        (Nat.cast_nonneg (α := ℝ) (m.choose (m / 2)))
      refine this.trans (le_of_eq ?_)
      rw [mul_pow, ← pow_mul]; ring
  choose P hP using fun i => MultiPolyGrowth.eq_mvpoly_of_growth d g hg _ _ _ (hyp i)
  -- the factor `G`
  set G : (MvPolynomial (Fin d) ℂ)[X] := X ^ k₁ + ∑ i : Fin k₁, C (P i) * X ^ (i : ℕ)
  have hGm : G.Monic := monic_X_pow_add (degree_sum_fin_lt _)
  have hmonF : ∀ y, (fiberPoly S y).Monic := fun y => monic_prod_of_monic _ _ fun t _ => monic_X_sub_C t
  have hdegF : ∀ y, (fiberPoly S y).natDegree = (fiberSet S y).card := fun y =>
    natDegree_finsetProd_X_sub_C_eq_card _ _
  have hGmap : ∀ y ∈ U, G.map (MvPolynomial.eval y) = fiberPoly S y := by
    intro y hy
    ext i
    rw [coeff_map]
    simp only [G, coeff_add, coeff_X_pow, finsetSum_coeff, coeff_C_mul_X_pow, map_add]
    rcases lt_trichotomy i k₁ with hi | hi | hi
    · rw [ite_eq_right hi.ne, map_zero, zero_add, Fintype.sum_eq_single ⟨i, hi⟩ fun j hj => by
        rw [ite_eq_right]; intro h; exact hj (Fin.ext h.symm), ite_eq_left rfl]
      exact (hP i y hy).symm
    · subst hi
      rw [ite_eq_left rfl, Finset.sum_eq_zero fun j _ => by rw [ite_eq_right (Nat.ne_of_gt j.2)], map_one, map_zero,
        add_zero, ← hk y hy, ← hdegF y]
      exact (hmonF y).coeff_natDegree.symm
    · rw [ite_eq_right hi.ne', Finset.sum_eq_zero fun j _ => by rw [ite_eq_right (by have := j.2; omega)], map_zero,
        add_zero]
      exact (coeff_eq_zero_of_natDegree_lt (by rw [hdegF, hk y hy]; exact hi)).symm
  -- `G` divides `Q`
  have hrem : ∀ y ∈ U, (Q %ₘ G).map (MvPolynomial.eval y) = 0 := by
    intro y hy
    rw [map_modByMonic _ hGm, hGmap y hy]
    refine (modByMonic_eq_zero_iff_dvd (hmonF y)).2 ?_
    show fiberPoly S y ∣ fib Q y
    rw [fib_eq_prod hQ (hsep y hy)]
    exact Finset.prod_dvd_prod_of_subset _ _ _ (fiberSet_sub S y)
  have hcoef : ∀ j, (Q %ₘ G).coeff j = 0 := by
    intro j
    have h0 : (Q %ₘ G).coeff j * g = 0 := by
      refine MvPolynomial.funext fun y => ?_
      rw [map_mul, map_zero]
      by_cases hy : MvPolynomial.eval y g = 0
      · rw [hy, mul_zero]
      · have := congrArg (fun p => p.coeff j) (hrem y hy)
        simp only [coeff_map, coeff_zero] at this
        rw [this, zero_mul]
    exact (mul_eq_zero.1 h0).resolve_right hg
  have hdvd : G ∣ Q := (modByMonic_eq_zero_iff_dvd hGm).1 (Polynomial.ext fun j => by simp [hcoef j])
  obtain ⟨H, hH⟩ := hdvd
  have hGdeg : G.natDegree = k₁ := by
    rw [← hGm.natDegree_map (MvPolynomial.eval y₁), hGmap y₁ hy₁, hdegF]
  have hkm : k₁ = m := by
    rcases hQi.isUnit_or_isUnit hH with hu | hu
    · exfalso
      rw [hGm.isUnit_iff] at hu
      rw [hu, natDegree_one] at hGdeg
      omega
    · have hH0 : H ≠ 0 := fun h0 => hQ.ne_zero (by rw [hH, h0, mul_zero])
      have := natDegree_mul hGm.ne_zero hH0
      rw [← hH, natDegree_eq_zero_of_isUnit hu, add_zero, hGdeg] at this
      exact this.symm
  -- hence every point lies in `S`
  refine Set.eq_univ_of_forall fun ⟨⟨y, t⟩, hr⟩ => ?_
  have hy : y ∈ U := hr.2
  have hfull : fiberSet S y = (fib Q y).roots.toFinset :=
    Finset.eq_of_subset_of_card_le (fiberSet_sub S y)
      (by rw [hk y hy, card_roots_toFinset_of_separable hQ (hsep y hy), hkm])
  have ht : t ∈ fiberSet S y := by
    rw [hfull]; exact Multiset.mem_toFinset.2 ((mem_roots (monic_fib hQ y).ne_zero).2 hr.1)
  obtain ⟨_, hmem⟩ := (Finset.mem_filter.1 ht).2
  exact hmem

include hQ in
lemma natDegree_ne_zero (hQi : Irreducible Q) : Q.natDegree ≠ 0 := fun h =>
  hQi.not_isUnit (by rw [hQ.natDegree_eq_zero.1 h]; exact isUnit_one)

include hQ in
theorem nonempty_roots (hQi : Irreducible Q) (hg : g ≠ 0) : (roots Q g).Nonempty := by
  obtain ⟨y, hy⟩ := GenericLocus.nonempty_polynomial_nonvanishing g hg
  obtain ⟨t, ht⟩ := IsAlgClosed.exists_root (fib Q y) (by
    rw [degree_eq_natDegree (monic_fib hQ y).ne_zero, natDegree_fib hQ]
    exact_mod_cast natDegree_ne_zero hQ hQi)
  exact ⟨(y, t), ht, hy⟩

include hsep in
/-- Every point of the root space has a path-connected neighbourhood (the graph of its branch over a ball). -/
theorem exists_pathConnected_nhds (q : roots Q g) : ∃ N ∈ 𝓝 q, IsPathConnected N := by
  obtain ⟨⟨y₀, t₀⟩, hr⟩ := q
  obtain ⟨τ, hτ⟩ := exists_branch (hsep y₀ hr.2) hr.1
  have hev : ∀ᶠ y in 𝓝 y₀, AnalyticAt ℂ τ y ∧ (fib Q y).eval (τ y) = 0 ∧ MvPolynomial.eval y g ≠ 0 :=
    hτ.an.eventually_analyticAt.and (hτ.root.and ((MvPolynomial.continuous_eval g).continuousAt.eventually_ne hr.2))
  obtain ⟨r, hr0, hball⟩ := Metric.eventually_nhds_iff_ball.1 hev
  set M := (fun y => (y, τ y)) '' Metric.ball y₀ r
  have hMsub : M ⊆ roots Q g := by
    rintro _ ⟨y, hy, rfl⟩; exact ⟨(hball y hy).2.1, (hball y hy).2.2⟩
  have hMpc : IsPathConnected M :=
    ((convex_ball y₀ r).isPathConnected (Metric.nonempty_ball.2 hr0)).image'
      fun y hy => (continuousAt_id.prodMk (hball y hy).1.continuousAt).continuousWithinAt
  refine ⟨Subtype.val ⁻¹' M, ?_, ?_⟩
  · have hT : {p : (Fin d → ℂ) × ℂ | p.1 ∈ Metric.ball y₀ r} ∩
        {p | (fib Q p.1).eval p.2 = 0 → p.2 = τ p.1} ∈ 𝓝 (y₀, t₀) :=
      inter_mem ((Metric.isOpen_ball.preimage continuous_fst).mem_nhds (Set.mem_preimage.2 (Metric.mem_ball_self hr0))) hτ.uniq
    refine mem_of_superset (continuous_subtype_val.continuousAt.preimage_mem_nhds hT) ?_
    rintro ⟨⟨y, t⟩, hr'⟩ ⟨hy, hu⟩
    exact ⟨y, hy, Prod.ext rfl (hu hr'.1).symm⟩
  · rw [Topology.IsInducing.subtypeVal.isPathConnected_iff, Subtype.image_preimage_coe,
      Set.inter_eq_right.2 hMsub]
    exact hMpc

include hQ hsep in
/-- **The root space is path connected.** -/
theorem pathConnectedSpace_roots (hQi : Irreducible Q) (hg : g ≠ 0) : PathConnectedSpace (roots Q g) := by
  have := preconnectedSpace_roots hQ hsep hQi hg
  obtain ⟨q₀, hq₀⟩ := nonempty_roots hQ hQi hg
  have key : ∀ x : roots Q g, pathComponent x = Set.univ := by
    intro x
    refine IsClopen.eq_univ ⟨?_, ?_⟩ ⟨x, mem_pathComponent_self x⟩
    · refine isOpen_compl_iff.1 (isOpen_iff_mem_nhds.2 fun z hz => ?_)
      obtain ⟨N, hN, hNpc⟩ := exists_pathConnected_nhds hsep z
      refine mem_of_superset hN fun w hw hxw => hz ?_
      exact (show Joined x w from hxw).trans (hNpc.joinedIn w hw z (mem_of_mem_nhds hN)).joined
    · refine isOpen_iff_mem_nhds.2 fun z hz => ?_
      obtain ⟨N, hN, hNpc⟩ := exists_pathConnected_nhds hsep z
      refine mem_of_superset hN fun w hw => ?_
      exact (show Joined x z from hz).trans (hNpc.joinedIn z (mem_of_mem_nhds hN) w hw).joined
  exact ⟨⟨⟨q₀, hq₀⟩⟩, fun x y => by
    have : y ∈ pathComponent x := (key x).symm ▸ Set.mem_univ y
    exact this⟩

end RootConnected

end StableAdams.AlgebraicPermutativeCategories
