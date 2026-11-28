module

public import StableAdams.AlgebraicGeometry.Analytification.Connected.RootSpace
public import StableAdams.AlgebraicGeometry.Analytification.Connected.PathComponents
import Mathlib.Algebra.Order.Star.Real
import Mathlib.FieldTheory.PurelyInseparable.Exponent
import Mathlib.RingTheory.Coalgebra.IsFrobenius
import Mathlib.RingTheory.HopfAlgebra.Basic
import Mathlib.RingTheory.NoetherNormalization
import Mathlib.RingTheory.Polynomial.Resultant.Basic
import Mathlib.RingTheory.WittVector.IsPoly
import Mathlib.Tactic.Basify
import Mathlib.Tactic.ENatToNat
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.Linter.Style
import Mathlib.Tactic.Polynomial.Basic
import Mathlib.Tactic.ReduceModChar
import Mathlib.Tactic.TypeStar
import Mathlib.Topology.Algebra.MvPolynomial
import StableAdams.AlgebraicGeometry.Analytification.Connected.NonvanishingLocus
import StableAdams.AlgebraicGeometry.Analytification.Connected.PrimitiveNormalization
import StableAdams.Analysis.Complex.Polynomial.RootPath
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The complex points of an irreducible affine variety are path connected

For a finite-type complex domain `A` with Noether normalization `f : ℂ[y₁, …, y_d] → A` (finite, injective)
and projection `π = coordMap f : AffPt A → ℂ^d`:

* `exists_point_lift`: lying over for complex points along integral algebra maps (going up + `ℂ`
  algebraically closed); in particular `π` is surjective;
* `finite_fiber`, `isCompact_preimage_closedBall`: the fibres of `π` are finite and `π` is proper;
* `exists_section`: for a monic irreducible `Q` with `Q(γ) = 0`, relations `a · ξ_i = B_i(γ)` and a
  separability witness `δ`, the generic locus `{x | (a δ)(π x) ≠ 0}` is the continuous image of the root
  space `RootConnected.roots Q (a δ)`, hence path connected (`isPathConnected_generic`, from
  `RootConnected.pathConnectedSpace_roots`);
* `joined_of_separated`: if `γ` separates the point `P` within its fibre, `P` is joined to the generic locus
  (`RootPath.exists_root_path` along a ray into the generic locus, properness and the separation);
* `exists_datum`: for every point `P` there is such a presentation separating `P` (or with `P` generic), with
  `γ = σ + ∑ cᵢ r ξᵢ` from `PrimitiveLinearCombination.exists_linear_primitive_relations`, `σ` vanishing on the other
  fibre points and `r(π P) = 0`;
* **`affineDomainJoined : AffineDomainJoined`**, and the unconditional `analyticPathComponents_lft`:
  `AnalyticPathComponents Y` for every `Y` locally of finite type over `ℂ`.
-/

open Polynomial Topology Filter Set

namespace StableAdams.AlgebraicPermutativeCategories

namespace AffineCore

/-! ### Lying over for complex points -/

section LyingOver

variable {A : Type*} [CommRing A] [Algebra ℂ A] {B : Type*} [CommRing B] [Algebra ℂ B]

/-- **Lying over**: a complex point of `B` killing the kernel of an integral `ψ : B → A` extends to `A`. -/
theorem exists_point_lift (ψ : B →ₐ[ℂ] A) (hψ : ψ.toRingHom.IsIntegral) (χ : B →ₐ[ℂ] ℂ)
    (hker : ∀ b, ψ b = 0 → χ b = 0) : ∃ x : AffPt A, x.comp ψ = χ := by
  classical
  let _ : Algebra B A := ψ.toRingHom.toAlgebra
  have hint : Algebra.IsIntegral B A := ⟨hψ⟩
  set M : Ideal B := RingHom.ker (χ : B →+* ℂ)
  have hM : M.IsMaximal := RingHom.ker_isMaximal_of_surjective _ fun z => ⟨algebraMap ℂ B z, by simp⟩
  obtain ⟨N, hN, hNM⟩ := Ideal.exists_ideal_over_maximal_of_isIntegral M fun b hb =>
    RingHom.mem_ker.2 (hker b (RingHom.mem_ker.1 hb))
  have := hN
  let _ : Field (A ⧸ N) := Ideal.Quotient.field N
  have key : ∀ b, Ideal.Quotient.mk N (ψ b) = algebraMap ℂ (A ⧸ N) (χ b) := by
    intro b
    have hb : b - algebraMap ℂ B (χ b) ∈ M := by
      rw [RingHom.mem_ker, map_sub]; simp
    rw [← hNM, Ideal.mem_comap] at hb
    have := Ideal.Quotient.eq_zero_iff_mem.2 hb
    change Ideal.Quotient.mk N (ψ (b - algebraMap ℂ B (χ b))) = 0 at this
    rw [map_sub, AlgHom.commutes, map_sub, sub_eq_zero] at this
    rw [this]; rfl
  have hcomp : (algebraMap ℂ (A ⧸ N)).comp (χ : B →+* ℂ) = (Ideal.Quotient.mk N).comp (ψ : B →+* A) :=
    RingHom.ext fun b => (key b).symm
  have hint' : Algebra.IsIntegral ℂ (A ⧸ N) := by
    refine ⟨fun w => ?_⟩
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective w
    obtain ⟨P, hPm, hP⟩ := hψ a
    refine ⟨P.map (χ : B →+* ℂ), hPm.map _, ?_⟩
    rw [eval₂_map, hcomp, ← Polynomial.hom_eval₂]
    change Ideal.Quotient.mk N (eval₂ (ψ : B →+* A) a P) = 0
    rw [show eval₂ (ψ : B →+* A) a P = 0 from hP, map_zero]
  have hbij := IsAlgClosed.algebraMap_bijective_of_isIntegral (k := ℂ) (K := A ⧸ N)
  let e : ℂ ≃ₐ[ℂ] A ⧸ N := AlgEquiv.ofBijective (Algebra.ofId ℂ (A ⧸ N)) hbij
  refine ⟨e.symm.toAlgHom.comp (Ideal.Quotient.mkₐ ℂ N), AlgHom.ext fun b => ?_⟩
  change e.symm (Ideal.Quotient.mk N (ψ b)) = χ b
  rw [key]
  exact e.symm_apply_apply (χ b)

end LyingOver

/-! ### The Noether projection -/

section Proj

variable {A : Type} [CommRing A] [Algebra ℂ A] {d : ℕ}
  (f : MvPolynomial (Fin d) ℂ →ₐ[ℂ] A)

/-- Points evaluate `eval₂ f γ p` through the fibre polynomial. -/
lemma apply_eval₂ (x : AffPt A) (a : A) (p : (MvPolynomial (Fin d) ℂ)[X]) :
    x (eval₂ (f : MvPolynomial (Fin d) ℂ →+* A) a p) = (p.map (MvPolynomial.eval (AffPt.coordMap f x))).eval (x a) := by
  have h := Polynomial.hom_eval₂ p (f : MvPolynomial (Fin d) ℂ →+* A) (x : A →+* ℂ) a
  have hc : (x : A →+* ℂ).comp (f : MvPolynomial (Fin d) ℂ →+* A) = MvPolynomial.eval (AffPt.coordMap f x) :=
    RingHom.ext fun c => AffPt.apply_q_eq_eval f x c
  rw [hc] at h
  rw [eval_map]
  exact h

lemma continuous_coordMap : Continuous (AffPt.coordMap f) :=
  continuous_pi fun i => AffPt.continuous_apply (f (MvPolynomial.X i))

variable {f} (hfinj : Function.Injective f) (hffin : f.Finite)

include hfinj hffin in
/-- **The Noether projection is surjective.** -/
theorem surjective_coordMap : Function.Surjective (AffPt.coordMap f) := by
  intro y
  obtain ⟨x, hx⟩ := exists_point_lift f hffin.to_isIntegral (MvPolynomial.aeval y) fun b hb => by
    rw [hfinj (hb.trans (map_zero f).symm), map_zero]
  refine ⟨x, funext fun i => ?_⟩
  have := congrArg (fun φ : MvPolynomial (Fin d) ℂ →ₐ[ℂ] ℂ => φ (MvPolynomial.X i)) hx
  simpa [AffPt.coordMap] using this

include hffin in
/-- Integral equations of the generators. -/
lemma exists_integral_eq (a : A) :
    ∃ p : (MvPolynomial (Fin d) ℂ)[X], p.Monic ∧ eval₂ (f : MvPolynomial (Fin d) ℂ →+* A) a p = 0 :=
  hffin.to_isIntegral a

include hffin in
/-- **Finite fibres.** -/
theorem finite_fiber {n : ℕ} (q : MvPolynomial (Fin n) ℂ →ₐ[ℂ] A) (hq : Function.Surjective q) (b : Fin d → ℂ) :
    {x : AffPt A | AffPt.coordMap f x = b}.Finite := by
  choose p hpm hp using fun i : Fin n => exists_integral_eq hffin (q (MvPolynomial.X i))
  have hfin : (Set.pi Set.univ fun i => {t : ℂ | ((p i).map (MvPolynomial.eval b)).eval t = 0}).Finite :=
    Set.Finite.pi fun i => Polynomial.finite_setOfPred_isRoot ((hpm i).map _).ne_zero
  refine (hfin.preimage (AffPt.coordMap_injective q hq).injOn).subset fun x hx => ?_
  simp only [mem_ofPred_eq] at hx
  intro i _
  show ((p i).map (MvPolynomial.eval b)).eval (x (q (MvPolynomial.X i))) = 0
  rw [← hx, ← apply_eval₂, hp i, map_zero]

include hffin in
/-- **The Noether projection is proper.** -/
theorem isCompact_preimage_closedBall {n : ℕ} (q : MvPolynomial (Fin n) ℂ →ₐ[ℂ] A)
    (hq : Function.Surjective q) (b : Fin d → ℂ) (ρ : ℝ) :
    IsCompact {x : AffPt A | AffPt.coordMap f x ∈ Metric.closedBall b ρ} := by
  choose p hpm hp using fun i : Fin n => exists_integral_eq hffin (q (MvPolynomial.X i))
  have hbd : ∀ i, ∃ D : ℝ, 0 ≤ D ∧ ∀ y ∈ Metric.closedBall b ρ,
      1 + ∑ j ∈ Finset.range (p i).natDegree, ‖MvPolynomial.eval y ((p i).coeff j)‖ ≤ D := by
    intro i
    obtain ⟨D, hD⟩ := (isCompact_closedBall b ρ).exists_bound_of_continuousOn
      (f := fun y => 1 + ∑ j ∈ Finset.range (p i).natDegree, ‖MvPolynomial.eval y ((p i).coeff j)‖)
      (Continuous.continuousOn (continuous_const.fun_add (continuous_finsetSum _ fun j _ =>
        (MvPolynomial.continuous_eval _).norm)))
    refine ⟨max D 0, le_max_right _ _, fun y hy => ?_⟩
    have := hD y hy
    rw [Real.norm_eq_abs] at this
    exact (le_abs_self _).trans (this.trans (le_max_left _ _))
  choose D hD0 hD using hbd
  have hce := (AffPt.finite_type_affine_point_closed_locus q hq).1
  refine (hce.isCompact_preimage (isCompact_closedBall (0 : Fin n → ℂ) (∑ i, D i))).of_isClosed_subset
    (Metric.isClosed_closedBall.preimage (continuous_coordMap f)) fun x hx => ?_
  simp only [mem_preimage, Metric.mem_closedBall, dist_zero_right]
  refine (pi_norm_le_iff_of_nonneg (Finset.sum_nonneg fun i _ => hD0 i)).2 fun i => ?_
  have hroot : ((p i).map (MvPolynomial.eval (AffPt.coordMap f x))).eval (x (q (MvPolynomial.X i))) = 0 := by
    rw [← apply_eval₂, hp i, map_zero]
  have h1 := RootPath.norm_le_of_root ((hpm i).map _) hroot
  rw [(hpm i).natDegree_map] at h1
  simp only [coeff_map] at h1
  exact h1.trans ((hD i _ hx).trans (Finset.single_le_sum (fun j _ => hD0 j) (Finset.mem_univ i)))

end Proj

/-! ### The generic locus of a primitive presentation -/

section Generic

variable {A : Type} [CommRing A] [IsDomain A] [Algebra ℂ A] {d : ℕ}
  {f : MvPolynomial (Fin d) ℂ →ₐ[ℂ] A} (hfinj : Function.Injective f) (hffin : f.Finite)

include hfinj hffin in
/-- An irreducible `Q` with `Q(γ) = 0` divides every polynomial vanishing at `γ` (`R` is integrally closed). -/
theorem dvd_of_eval₂_eq_zero {γ : A} {Q : (MvPolynomial (Fin d) ℂ)[X]} (hQi : Irreducible Q)
    (hQ0 : eval₂ (f : MvPolynomial (Fin d) ℂ →+* A) γ Q = 0) {p : (MvPolynomial (Fin d) ℂ)[X]}
    (hp : eval₂ (f : MvPolynomial (Fin d) ℂ →+* A) γ p = 0) : Q ∣ p := by
  let _ : Algebra (MvPolynomial (Fin d) ℂ) A := (f : MvPolynomial (Fin d) ℂ →+* A).toAlgebra
  have : Module.IsTorsionFree (MvPolynomial (Fin d) ℂ) A :=
    Module.isTorsionFree_iff_algebraMap_injective.2 hfinj
  have hint : IsIntegral (MvPolynomial (Fin d) ℂ) γ := hffin.to_isIntegral γ
  obtain ⟨k, hk⟩ := minpoly.isIntegrallyClosed_dvd hint (p := Q) (by rw [aeval_def]; exact hQ0)
  rcases hQi.isUnit_or_isUnit hk with h | ⟨u, rfl⟩
  · exact absurd h (minpoly.not_isUnit _ γ)
  · rw [hk]
    exact Units.mul_right_dvd.2 (minpoly.isIntegrallyClosed_dvd hint (by rw [aeval_def]; exact hp))

omit [IsDomain A] in
/-- **A separability witness**: the resultant `δ = Res(Q, Q')` is nonzero, and `Q(y, ·)` is separable
wherever `δ(y) ≠ 0`. -/
theorem exists_disc {Q : (MvPolynomial (Fin d) ℂ)[X]} (hQm : Q.Monic) (hQi : Irreducible Q) :
    ∃ δ : MvPolynomial (Fin d) ℂ, δ ≠ 0 ∧ ∀ y, MvPolynomial.eval y δ ≠ 0 → (RootConnected.fib Q y).Separable := by
  obtain ⟨p, r, -, -, hpr⟩ := exists_mul_add_mul_eq_C_resultant Q (derivative Q) le_rfl le_rfl
    (Or.inl (RootConnected.natDegree_ne_zero hQm hQi))
  refine ⟨Q.resultant (derivative Q) Q.natDegree (derivative Q).natDegree, ?_, fun y hy => ?_⟩
  · let K := FractionRing (MvPolynomial (Fin d) ℂ)
    have hinj : Function.Injective (algebraMap (MvPolynomial (Fin d) ℂ) K) :=
      IsFractionRing.injective (MvPolynomial (Fin d) ℂ) K
    have hirr : Irreducible (Q.map (algebraMap (MvPolynomial (Fin d) ℂ) K)) :=
      (hQm.irreducible_iff_irreducible_map_fraction_map (K := K)).1 hQi
    have : CharZero K := charZero_of_injective_algebraMap hinj
    have h := resultant_ne_zero _ _ hirr.separable
    rw [derivative_map, natDegree_map_eq_of_injective hinj, natDegree_map_eq_of_injective hinj,
      resultant_map_map] at h
    exact fun h0 => h (by rw [h0, map_zero])
  · have h := congrArg (Polynomial.map (MvPolynomial.eval y)) hpr
    simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C] at h
    rw [← derivative_map] at h
    set c := MvPolynomial.eval y (Q.resultant (derivative Q) Q.natDegree (derivative Q).natDegree)
    refine ⟨C c⁻¹ * p.map (MvPolynomial.eval y), C c⁻¹ * r.map (MvPolynomial.eval y), ?_⟩
    show C c⁻¹ * p.map (MvPolynomial.eval y) * Q.map (MvPolynomial.eval y) +
      C c⁻¹ * r.map (MvPolynomial.eval y) * derivative (Q.map (MvPolynomial.eval y)) = 1
    calc _ = C c⁻¹ * (Q.map (MvPolynomial.eval y) * p.map (MvPolynomial.eval y) +
          derivative (Q.map (MvPolynomial.eval y)) * r.map (MvPolynomial.eval y)) := by ring
      _ = 1 := by rw [h, ← C_mul, inv_mul_cancel₀ hy, C_1]

variable (f) in
/-- A primitive presentation: `Q` monic irreducible with `Q(γ) = 0`, relations `a ξᵢ = Bᵢ(γ)` for the
generators `ξᵢ = q(Xᵢ)`, and a separability witness `δ`. -/
structure Pres {n : ℕ} (q : MvPolynomial (Fin n) ℂ →ₐ[ℂ] A) (γ : A) (Q : (MvPolynomial (Fin d) ℂ)[X])
    (a δ : MvPolynomial (Fin d) ℂ) : Prop where
  monic : Q.Monic
  irred : Irreducible Q
  root : eval₂ (f : MvPolynomial (Fin d) ℂ →+* A) γ Q = 0
  a_ne : a ≠ 0
  rel : ∀ i, ∃ B : (MvPolynomial (Fin d) ℂ)[X],
    f a * q (MvPolynomial.X i) = eval₂ (f : MvPolynomial (Fin d) ℂ →+* A) γ B
  δ_ne : δ ≠ 0
  sep : ∀ y, MvPolynomial.eval y δ ≠ 0 → (RootConnected.fib Q y).Separable

variable {n : ℕ} {q : MvPolynomial (Fin n) ℂ →ₐ[ℂ] A} (hq : Function.Surjective q)
  {γ : A} {Q : (MvPolynomial (Fin d) ℂ)[X]} {a δ : MvPolynomial (Fin d) ℂ}

include hfinj hffin in
/-- **Every root of the fibre polynomial is attained** (lying over along `R[T] → A`, `T ↦ γ`). -/
theorem exists_point_of_root (hP : Pres f q γ Q a δ) {y : Fin d → ℂ} {t : ℂ}
    (ht : (RootConnected.fib Q y).eval t = 0) : ∃ x : AffPt A, AffPt.coordMap f x = y ∧ x γ = t := by
  let ψ : (MvPolynomial (Fin d) ℂ)[X] →ₐ[ℂ] A := Polynomial.eval₂AlgHom f γ fun _ => Commute.all _ _
  let χ : (MvPolynomial (Fin d) ℂ)[X] →ₐ[ℂ] ℂ :=
    Polynomial.eval₂AlgHom (MvPolynomial.aeval y) t fun _ => Commute.all _ _
  have hψ : ∀ p, ψ p = eval₂ (f : MvPolynomial (Fin d) ℂ →+* A) γ p := fun p => rfl
  have hχ : ∀ p, χ p = (p.map (MvPolynomial.eval y)).eval t := fun p => by
    rw [eval_map]
    change eval₂ ((MvPolynomial.aeval y : MvPolynomial (Fin d) ℂ →ₐ[ℂ] ℂ) : MvPolynomial (Fin d) ℂ →+* ℂ) t p = _
    congr 1
  have hint : ψ.toRingHom.IsIntegral := by
    intro a'
    obtain ⟨p, hpm, hp⟩ := exists_integral_eq hffin a'
    refine ⟨p.map C, hpm.map C, ?_⟩
    rw [eval₂_map]
    have : ψ.toRingHom.comp C = (f : MvPolynomial (Fin d) ℂ →+* A) := RingHom.ext fun c => by
      change ψ (C c) = f c
      rw [hψ, eval₂_C]; rfl
    rw [this]; exact hp
  obtain ⟨x, hx⟩ := exists_point_lift ψ hint χ fun p hp => by
    obtain ⟨k, rfl⟩ := dvd_of_eval₂_eq_zero hfinj hffin hP.irred hP.root (p := p) hp
    rw [map_mul, hχ Q, show (Q.map (MvPolynomial.eval y)).eval t = 0 from ht, zero_mul]
  refine ⟨x, funext fun i => ?_, ?_⟩
  · have := congrArg (fun φ : (MvPolynomial (Fin d) ℂ)[X] →ₐ[ℂ] ℂ => φ (C (MvPolynomial.X i))) hx
    simp only [AlgHom.comp_apply, hχ, Polynomial.map_C, eval_C, MvPolynomial.eval_X] at this
    rw [hψ, eval₂_C] at this
    exact this
  · have := congrArg (fun φ : (MvPolynomial (Fin d) ℂ)[X] →ₐ[ℂ] ℂ => φ X) hx
    simp only [AlgHom.comp_apply, hχ, Polynomial.map_X, eval_X] at this
    rw [hψ, eval₂_X] at this
    exact this

omit [IsDomain A] in
/-- The coordinates of a generic point from the relations. -/
lemma coord_eq (x : AffPt A) (ha : MvPolynomial.eval (AffPt.coordMap f x) a ≠ 0) {i : Fin n}
    {B : (MvPolynomial (Fin d) ℂ)[X]} (hB : f a * q (MvPolynomial.X i) = eval₂ (f : MvPolynomial (Fin d) ℂ →+* A) γ B) :
    x (q (MvPolynomial.X i)) = (B.map (MvPolynomial.eval (AffPt.coordMap f x))).eval (x γ) /
      MvPolynomial.eval (AffPt.coordMap f x) a := by
  have h := congrArg x hB
  rw [map_mul, apply_eval₂, AffPt.apply_q_eq_eval f x] at h
  rw [eq_div_iff ha, mul_comm, h]

include hfinj hffin hq in
/-- **The generic locus is a continuous image of the root space.** -/
theorem exists_section (hP : Pres f q γ Q a δ) :
    ∃ Ψ : RootConnected.roots Q (a * δ) → AffPt A, Continuous Ψ ∧
      (∀ w, AffPt.coordMap f (Ψ w) = w.1.1 ∧ Ψ w γ = w.1.2) ∧
      ∀ x : AffPt A, MvPolynomial.eval (AffPt.coordMap f x) (a * δ) ≠ 0 → ∃ w, Ψ w = x := by
  have hex : ∀ w : RootConnected.roots Q (a * δ), ∃ x : AffPt A, AffPt.coordMap f x = w.1.1 ∧ x γ = w.1.2 :=
    fun w => exists_point_of_root hfinj hffin hP w.2.1
  choose Ψ hΨ using hex
  choose B hB using hP.rel
  have ha : ∀ y, MvPolynomial.eval y (a * δ) ≠ 0 → MvPolynomial.eval y a ≠ 0 := fun y hy h0 =>
    hy (by rw [map_mul, h0, zero_mul])
  have hcoord : ∀ w : RootConnected.roots Q (a * δ), ∀ i, Ψ w (q (MvPolynomial.X i)) =
      ((B i).map (MvPolynomial.eval w.1.1)).eval w.1.2 / MvPolynomial.eval w.1.1 a := fun w i => by
    rw [coord_eq (Ψ w) (by rw [(hΨ w).1]; exact ha _ w.2.2) (hB i), (hΨ w).1, (hΨ w).2]
  refine ⟨Ψ, ?_, hΨ, fun x hx => ?_⟩
  · refine (AffPt.continuous_iff Ψ).2 fun e => ?_
    obtain ⟨p, rfl⟩ := hq e
    have : (fun w => Ψ w (q p)) = fun w : RootConnected.roots Q (a * δ) => MvPolynomial.eval
        (fun i => ((B i).map (MvPolynomial.eval w.1.1)).eval w.1.2 / MvPolynomial.eval w.1.1 a) p := by
      funext w
      rw [AffPt.apply_q_eq_eval q,
        show AffPt.coordMap q (Ψ w) = _ from funext fun i => hcoord w i]
    rw [this]
    refine (MvPolynomial.continuous_eval p).comp (continuous_pi fun i => ?_)
    have hnum : Continuous fun z : (Fin d → ℂ) × ℂ => ((B i).map (MvPolynomial.eval z.1)).eval z.2 :=
      continuous_iff_continuousAt.2 fun z => (RootConnected.analyticAt_fibEval (B i) z).continuousAt
    exact (hnum.comp continuous_subtype_val).div
      ((MvPolynomial.continuous_eval a).comp (continuous_fst.comp continuous_subtype_val))
      fun w => ha _ w.2.2
  · have hroot : (RootConnected.fib Q (AffPt.coordMap f x)).eval (x γ) = 0 := by
      show (Q.map _).eval _ = 0
      rw [← apply_eval₂, hP.root, map_zero]
    refine ⟨⟨(AffPt.coordMap f x, x γ), hroot, hx⟩, AffPt.coordMap_injective q hq (funext fun i => ?_)⟩
    simp only [AffPt.coordMap]
    rw [hcoord, coord_eq x (ha _ hx) (hB i)]

include hfinj hffin hq in
/-- **The generic locus is path connected.** -/
theorem isPathConnected_generic (hP : Pres f q γ Q a δ) :
    IsPathConnected {x : AffPt A | MvPolynomial.eval (AffPt.coordMap f x) (a * δ) ≠ 0} := by
  obtain ⟨Ψ, hΨc, hΨ, hΨs⟩ := exists_section hfinj hffin hq hP
  have hsep : ∀ y, MvPolynomial.eval y (a * δ) ≠ 0 → (RootConnected.fib Q y).Separable := fun y hy =>
    hP.sep y fun h0 => hy (by rw [map_mul, h0, mul_zero])
  have := RootConnected.pathConnectedSpace_roots hP.monic hsep hP.irred (mul_ne_zero hP.a_ne hP.δ_ne)
  have hrange : {x : AffPt A | MvPolynomial.eval (AffPt.coordMap f x) (a * δ) ≠ 0} = Set.range Ψ := by
    ext x
    refine ⟨fun hx => hΨs x hx, ?_⟩
    rintro ⟨w, rfl⟩
    show MvPolynomial.eval (AffPt.coordMap f (Ψ w)) (a * δ) ≠ 0
    rw [(hΨ w).1]; exact w.2.2
  rw [hrange]
  exact isPathConnected_range hΨc

end Generic

/-! ### Paths from convergent curves -/

/-- A cluster point of a convergent map is its limit. -/
lemma eq_of_mapClusterPt_tendsto {X Y : Type*} [TopologicalSpace X] [T2Space X] {l : Filter Y} {u : Y → X}
    {a b : X} (ha : MapClusterPt a l u) (hb : Tendsto u l (𝓝 b)) : a = b :=
  eq_of_nhds_neBot (ClusterPt.mono ha hb)

/-- **A continuous `u : ℝ → X` converging to `p` at `+∞` joins `p` to `u 0`.** -/
theorem joined_of_tendsto {X : Type*} [TopologicalSpace X] {u : ℝ → X} (hu : Continuous u) {p : X}
    (h : Tendsto u atTop (𝓝 p)) : Joined p (u 0) := by
  classical
  let Γ : unitInterval → X := fun σ => if (σ : ℝ) = 0 then p else u ((σ : ℝ)⁻¹ - 1)
  have hΓ : Continuous Γ := by
    refine continuous_iff_continuousAt.2 fun σ₀ => ?_
    by_cases h0 : (σ₀ : ℝ) = 0
    · show Tendsto Γ (𝓝 σ₀) (𝓝 (Γ σ₀))
      have hΓ0 : Γ σ₀ = p := ite_eq_left h0
      rw [hΓ0]
      intro N hN
      obtain ⟨S, hS⟩ := eventually_atTop.1 (h.eventually_mem hN)
      have hp : p ∈ N := mem_of_mem_nhds hN
      set ε : ℝ := (max S 0 + 2)⁻¹
      have hε : 0 < ε := by positivity
      have hmem : {σ : unitInterval | (σ : ℝ) < ε} ∈ 𝓝 σ₀ :=
        (isOpen_lt continuous_subtype_val continuous_const).mem_nhds (by
          show (σ₀ : ℝ) < ε
          rw [h0]; exact hε)
      rw [Filter.mem_map]
      filter_upwards [hmem] with σ hσ
      show Γ σ ∈ N
      by_cases hσ0 : (σ : ℝ) = 0
      · simp only [Γ, ite_eq_left hσ0]; exact hp
      · simp only [Γ, ite_eq_right hσ0]
        apply hS
        have hpos : 0 < (σ : ℝ) := lt_of_le_of_ne σ.2.1 (Ne.symm hσ0)
        have := (inv_lt_inv₀ hε hpos).2 hσ
        rw [inv_inv] at this
        linarith [le_max_left S 0]
    · have hev : Γ =ᶠ[𝓝 σ₀] fun σ => u ((σ : ℝ)⁻¹ - 1) := by
        filter_upwards [(isOpen_ne_fun continuous_subtype_val continuous_const).mem_nhds h0] with σ hσ
        exact ite_eq_right hσ
      refine ContinuousAt.congr ?_ hev.symm
      exact hu.continuousAt.comp
        (((continuousAt_inv₀ h0).comp continuous_subtype_val.continuousAt).sub continuousAt_const)
  exact ⟨⟨⟨Γ, hΓ⟩, by simp [Γ], by simp [Γ]⟩⟩

/-! ### Singular points are joined to the generic locus -/

section Access

variable {A : Type} [CommRing A] [IsDomain A] [Algebra ℂ A] {d : ℕ}
  {f : MvPolynomial (Fin d) ℂ →ₐ[ℂ] A} (hfinj : Function.Injective f) (hffin : f.Finite)
  {n : ℕ} {q : MvPolynomial (Fin n) ℂ →ₐ[ℂ] A} (hq : Function.Surjective q)
  {γ : A} {Q : (MvPolynomial (Fin d) ℂ)[X]} {a δ : MvPolynomial (Fin d) ℂ}

include hfinj hffin hq in
/-- **Singular access**: if `γ` separates `P` within its fibre, `P` is joined to the generic locus. -/
theorem joined_of_separated (hP : Pres f q γ Q a δ) (P : AffPt A)
    (hsepP : ∀ y : AffPt A, AffPt.coordMap f y = AffPt.coordMap f P → y γ = P γ → y = P) :
    ∃ v : AffPt A, MvPolynomial.eval (AffPt.coordMap f v) (a * δ) ≠ 0 ∧ Joined P v := by
  have := (AffPt.finite_type_affine_point_closed_locus q hq).2.2.2.1
  set g := a * δ
  obtain ⟨Ψ, hΨc, hΨ, -⟩ := exists_section hfinj hffin hq hP
  have hg : g ≠ 0 := mul_ne_zero hP.a_ne hP.δ_ne
  set b := AffPt.coordMap f P
  obtain ⟨y₁, hy₁⟩ := GenericLocus.nonempty_polynomial_nonvanishing g hg
  set L := GenericLocus.linePoly g b y₁
  have hL : L ≠ 0 := fun h0 => hy₁ (by
    have := GenericLocus.eval_linePoly g b y₁ 1
    rwa [show GenericLocus.linePoly g b y₁ = 0 from h0, Polynomial.eval_zero, GenericLocus.line_one,
      eq_comm] at this)
  -- a punctured disc free of zeros of `L`
  obtain ⟨ρ, hρ, hball⟩ : ∃ ρ > 0, ∀ z : ℂ, z ≠ 0 → ‖z‖ < ρ → L.eval z ≠ 0 := by
    have hfin : ({z : ℂ | L.IsRoot z} \ {0}).Finite :=
      (Polynomial.finite_setOfPred_isRoot hL).subset sdiff_subset
    have hmem : ({z : ℂ | L.IsRoot z} \ {0})ᶜ ∈ 𝓝 (0 : ℂ) :=
      hfin.isClosed.isOpen_compl.mem_nhds fun h => h.2 rfl
    obtain ⟨ρ, hρ, hsub⟩ := Metric.mem_nhds_iff.1 hmem
    exact ⟨ρ, hρ, fun z hz hzρ hL0 => hsub (mem_ball_zero_iff.2 hzρ) ⟨hL0, hz⟩⟩
  -- the ray `c(s) = line b y₁ (ρ / (2 (1 + s²)))`
  set z : ℝ → ℂ := fun s => ((ρ / (2 * (1 + s ^ 2)) : ℝ) : ℂ)
  have hzpos : ∀ s : ℝ, 0 < ρ / (2 * (1 + s ^ 2)) := fun s => by positivity
  have hz0 : ∀ s, z s ≠ 0 := fun s => by
    simp only [z]; exact_mod_cast (hzpos s).ne'
  have hzρ : ∀ s, ‖z s‖ < ρ := fun s => by
    simp only [z, Complex.norm_real, Real.norm_of_nonneg (hzpos s).le]
    rw [div_lt_iff₀ (by positivity)]
    nlinarith [sq_nonneg s]
  have hzc : Continuous z :=
    Complex.continuous_ofReal.comp (continuous_const.div₀ (by fun_prop) fun s => by positivity)
  have hzt : Tendsto z atTop (𝓝 0) := by
    have h1 : Tendsto (fun s : ℝ => ρ / (2 * (1 + s ^ 2))) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (Tendsto.const_mul_atTop two_pos
        (tendsto_atTop_add_const_left _ 1 (tendsto_pow_atTop two_ne_zero)))
    have := (Complex.continuous_ofReal.tendsto 0).comp h1
    rw [Complex.ofReal_zero] at this
    exact this
  set c : ℝ → Fin d → ℂ := fun s => GenericLocus.line b y₁ (z s)
  have hcc : Continuous c := (GenericLocus.continuous_line b y₁).comp hzc
  have hct : Tendsto c atTop (𝓝 b) := by
    have := ((GenericLocus.continuous_line b y₁).tendsto 0).comp hzt
    rwa [GenericLocus.line_zero] at this
  have hcg : ∀ s, MvPolynomial.eval (c s) g ≠ 0 := fun s => by
    simp only [c]; rw [← GenericLocus.eval_linePoly]; exact hball _ (hz0 s) (hzρ s)
  have hsep : ∀ y, MvPolynomial.eval y g ≠ 0 → (RootConnected.fib Q y).Separable := fun y hy =>
    hP.sep y fun h0 => hy (by rw [map_mul, h0, mul_zero])
  -- a root branch along the ray converging to `γ(P)`
  obtain ⟨t, htc, htr, htt⟩ := RootPath.exists_root_path (φ := fun s => RootConnected.fib Q (c s))
    (φi := RootConnected.fib Q b) (m := Q.natDegree) (t₀ := P γ)
    (fun s => RootConnected.monic_fib hP.monic _) (fun s => RootConnected.natDegree_fib hP.monic _)
    (Nat.pos_of_ne_zero (RootConnected.natDegree_ne_zero hP.monic hP.irred))
    (fun i => (RootConnected.continuous_coeff_fib Q i).comp hcc) (fun s => hsep _ (hcg s))
    (fun i => ((RootConnected.continuous_coeff_fib Q i).tendsto b).comp hct)
    (RootConnected.monic_fib hP.monic _) (RootConnected.natDegree_fib hP.monic _)
    (by show (Q.map _).eval _ = 0; rw [← apply_eval₂, hP.root, map_zero])
  have hw : ∀ s, (c s, t s) ∈ RootConnected.roots Q g := fun s => ⟨htr s, hcg s⟩
  set x : ℝ → AffPt A := fun s => Ψ ⟨(c s, t s), hw s⟩
  have hxc : Continuous x := hΨc.comp ((hcc.prodMk htc).subtype_mk hw)
  have hxπ : ∀ s, AffPt.coordMap f (x s) = c s := fun s => (hΨ _).1
  have hxγ : ∀ s, x s γ = t s := fun s => (hΨ _).2
  -- convergence to `P` (properness and separation)
  have hxt : Tendsto x atTop (𝓝 P) := by
    refine (isCompact_preimage_closedBall hffin q hq b 1).tendsto_nhds_of_unique_mapClusterPt ?_
      fun y _ hy => ?_
    · filter_upwards [hct.eventually (Metric.closedBall_mem_nhds b one_pos)] with s hs
      show AffPt.coordMap f (x s) ∈ _
      rw [hxπ]; exact hs
    · have h1 : AffPt.coordMap f y = b := by
        have := hy.tendsto_comp (continuous_coordMap f).continuousAt
        rw [show AffPt.coordMap f ∘ x = c from funext hxπ] at this
        exact eq_of_mapClusterPt_tendsto this hct
      have h2 : y γ = P γ := by
        have := hy.tendsto_comp (AffPt.continuous_apply γ).continuousAt
        rw [show (fun x : AffPt A => x γ) ∘ x = t from funext hxγ] at this
        exact eq_of_mapClusterPt_tendsto this htt
      exact hsepP y h1 h2
  exact ⟨x 0, by rw [hxπ]; exact hcg 0, joined_of_tendsto hxc hxt⟩

omit [IsDomain A] in
/-- A function vanishing on the other points of a finite set and not at `P`. -/
theorem exists_separator (P : AffPt A) (F : Set (AffPt A)) (hF : F.Finite) :
    ∃ σ : A, P σ ≠ 0 ∧ ∀ y ∈ F, y ≠ P → y σ = 0 := by
  classical
  have h : ∀ y : AffPt A, y ≠ P → ∃ e : A, y e ≠ P e := fun y hy => by
    by_contra h'
    push Not at h'
    exact hy (AlgHom.ext h')
  choose! e he using h
  set T := hF.toFinset.filter (· ≠ P)
  refine ⟨∏ y ∈ T, (e y - algebraMap ℂ A (y (e y))), ?_, fun y hy hne => ?_⟩
  · rw [map_prod, Finset.prod_ne_zero_iff]
    intro z hz
    rw [map_sub, AlgHom.commutes, Algebra.algebraMap_self, RingHom.id_apply]
    exact sub_ne_zero.2 (he z (Finset.mem_filter.1 hz).2).symm
  · rw [map_prod]
    refine Finset.prod_eq_zero (i := y) (Finset.mem_filter.2 ⟨hF.mem_toFinset.2 hy, hne⟩) ?_
    rw [map_sub, AlgHom.commutes, Algebra.algebraMap_self, RingHom.id_apply, sub_self]

include hfinj hffin hq in
/-- **A presentation separating a given point** (or for which it is generic). -/
theorem exists_datum (P : AffPt A) : ∃ (γ : A) (Q : (MvPolynomial (Fin d) ℂ)[X]) (a δ : MvPolynomial (Fin d) ℂ),
    Pres f q γ Q a δ ∧ ((∀ y : AffPt A, AffPt.coordMap f y = AffPt.coordMap f P → y γ = P γ → y = P) ∨
      MvPolynomial.eval (AffPt.coordMap f P) (a * δ) ≠ 0) := by
  classical
  set b := AffPt.coordMap f P
  obtain ⟨σ, hσP, hσ⟩ := exists_separator P _ (finite_fiber hffin q hq b)
  obtain ⟨r, hr0, hrb⟩ : ∃ r : MvPolynomial (Fin d) ℂ, r ≠ 0 ∧ (d = 0 ∨ MvPolynomial.eval b r = 0) := by
    rcases Nat.eq_zero_or_pos d with hd | hd
    · exact ⟨1, one_ne_zero, Or.inl hd⟩
    · let i₀ : Fin d := ⟨0, hd⟩
      refine ⟨MvPolynomial.X i₀ - MvPolynomial.C (b i₀), fun h0 => ?_, Or.inr (by simp)⟩
      have := congrArg (MvPolynomial.eval (Function.update b i₀ (b i₀ + 1))) h0
      simp at this
  let ξ : Option (Fin n) → A := fun o => o.elim σ fun i => f r * q (MvPolynomial.X i)
  obtain ⟨c, hc0, -, Q, hQm, hQi, hQ0, a₀, ha₀, hrel⟩ :=
    PrimitiveLinearCombination.exists_linear_primitive_relations (f : MvPolynomial (Fin d) ℂ →+* A) hffin hfinj
      (fun c => f.commutes c) Finset.univ ξ (Finset.mem_univ none)
  set γ := ∑ j ∈ Finset.univ, algebraMap ℂ A (c j) * ξ j
  obtain ⟨δ, hδ, hsep⟩ := exists_disc hQm hQi
  refine ⟨γ, Q, a₀ * r, δ, ⟨hQm, hQi, hQ0, mul_ne_zero ha₀ hr0, fun i => ?_, hδ, hsep⟩, ?_⟩
  · obtain ⟨B, hB⟩ := hrel (some i) (Finset.mem_univ _)
    exact ⟨B, by rw [map_mul, mul_assoc]; exact hB⟩
  · rcases hrb with hd | hrb
    · right
      subst hd
      obtain ⟨y₀, hy₀⟩ := GenericLocus.nonempty_polynomial_nonvanishing (a₀ * r * δ)
        (mul_ne_zero (mul_ne_zero ha₀ hr0) hδ)
      rwa [Subsingleton.elim b y₀]
    · left
      intro y hy hyγ
      have hval : ∀ x : AffPt A, AffPt.coordMap f x = b → x γ = x σ := fun x hx => by
        have : x γ = ∑ j, c j * x (ξ j) := by
          simp only [γ, map_sum, map_mul, AlgHom.commutes, Algebra.algebraMap_self, RingHom.id_apply]
        rw [this, Fintype.sum_option]
        simp only [ξ, Option.elim, hc0, one_mul, map_mul, AffPt.apply_q_eq_eval f x r, hx, hrb, zero_mul,
          mul_zero, Finset.sum_const_zero, add_zero]
      by_contra hne
      have h1 := hσ y hy hne
      have h2 : y σ = P σ := by rw [← hval y hy, ← hval P rfl, hyγ]
      exact hσP (h2 ▸ h1)

end Access

/-! ### The affine-domain core and the unconditional statement -/

/-- **The complex points of an irreducible affine variety are path connected.** -/
theorem affineDomainJoined : AffineDomainJoined := by
  intro A _ _ _ _ x y
  obtain ⟨d, f, hfinj, hffin⟩ := exists_finite_inj_algHom_of_fg ℂ A
  obtain ⟨n, q, hq⟩ := Algebra.FiniteType.iff_quotient_mvPolynomial''.1 ‹_›
  have key : ∀ P : AffPt A, ∃ g : MvPolynomial (Fin d) ℂ, g ≠ 0 ∧
      IsPathConnected {x : AffPt A | MvPolynomial.eval (AffPt.coordMap f x) g ≠ 0} ∧
      ∃ v, MvPolynomial.eval (AffPt.coordMap f v) g ≠ 0 ∧ Joined P v := by
    intro P
    obtain ⟨γ, Q, a, δ, hP, hor⟩ := exists_datum hfinj hffin hq P
    refine ⟨a * δ, mul_ne_zero hP.a_ne hP.δ_ne, isPathConnected_generic hfinj hffin hq hP, ?_⟩
    rcases hor with hs | hg
    · exact joined_of_separated hfinj hffin hq hP P hs
    · exact ⟨P, hg, Joined.refl P⟩
  obtain ⟨gx, hgx, hVx, vx, hvx, hxv⟩ := key x
  obtain ⟨gy, hgy, hVy, vy, hvy, hyv⟩ := key y
  obtain ⟨y₀, hy₀⟩ := GenericLocus.nonempty_polynomial_nonvanishing (gx * gy) (mul_ne_zero hgx hgy)
  obtain ⟨w, hw⟩ := surjective_coordMap hfinj hffin y₀
  have hwx : MvPolynomial.eval (AffPt.coordMap f w) gx ≠ 0 := fun h0 =>
    hy₀ (by rw [map_mul, ← hw, h0, zero_mul])
  have hwy : MvPolynomial.eval (AffPt.coordMap f w) gy ≠ 0 := fun h0 =>
    hy₀ (by rw [map_mul, ← hw, h0, mul_zero])
  exact hxv.trans ((hVx.joinedIn vx hvx w hwx).joined.trans
    ((hVy.joinedIn vy hvy w hwy).joined.symm.trans hyv.symm))

/-- **The predicate for every locally finite-type complex scheme** (local Noetherianity is automatic over the
Noetherian base `Spec ℂ`). -/
theorem analyticPathComponents_lft (Y : CategoryTheory.Over SpecC) [AlgebraicGeometry.LocallyOfFiniteType Y.hom] :
    AnalyticPathComponents Y := by
  have : AlgebraicGeometry.IsLocallyNoetherian Y.left :=
    AlgebraicGeometry.LocallyOfFiniteType.isLocallyNoetherian Y.hom
  exact analyticPathComponents_of_affineCore affineDomainJoined Y

end AffineCore

end StableAdams.AlgebraicPermutativeCategories
