module

public import StableAdams.AlgebraicGeometry.Analytification.ComplexPoints.EvaluationTopology
public import Mathlib.RingTheory.FiniteType
public import StableAdams.AlgebraicGeometry.EtaleCohomology.ArtinComparison.SemialgebraicWindow.SubcomplexTriangulation
import Mathlib.Algebra.Order.Star.Real
import Mathlib.RingTheory.MvPolynomial.IrreducibleQuadratic
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.RingTheory.SimpleRing.Principal
import Mathlib.RingTheory.WittVector.IsPoly
import Mathlib.Tactic.Basify
import Mathlib.Tactic.ENatToNat
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.Linter.Style
import Mathlib.Tactic.Polynomial.Basic
import Mathlib.Tactic.ReduceModChar
import Mathlib.Tactic.TypeStar
import Mathlib.Topology.Algebra.MvPolynomial
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Complex points of a closed pair as a real algebraic pair, in nested windows

The actual point space
`AffPt A = Hom_ℂ(A, ℂ)` of a finite-type `ℂ`-algebra, with a closed subset cut out by finitely many elements of `A`,
is transported to a real algebraic pair in `ℝ^{n+n}`, with an outer window around a point (a closed
ball in the real coordinates) and a smaller open inner window.

For a surjective presentation `q : ℂ[x₁, …, x_n] → A` and a finite `S` spanning `ker q`, the map
`ptReal q : x ↦ (Re x(q xᵢ), Im x(q xᵢ))ᵢ` is an embedding onto the real zero set of the real and imaginary parts of
`S` (after the substitution `xᵢ = y_i + √-1 y_{n+i}`).

* `cplxOf`, `realOf`, `realOfHomeo`: `ℝ^{n+n} ≃ₜ ℂ^n`;
* `rePartP`, `imPartP`, `eval_rePartP`, `eval_imPartP`, `cpxSub`, `eval_cpxSub`, `realSys`, **`mem_zeroSetF_realSys`**;
* `ptReal`, **`isEmbedding_ptReal`**, **`range_ptReal`**, `ptReal_mem_cpxZero`;
* `affWin`, `affBall`, `isOpen_affBall`, `affBall_subset_affWin`: the outer and inner windows;
* **`exists_realModel`**: every finite-type `ℂ`-algebra has a surjective presentation `q`, a finite
  `S` spanning `ker q` and a set-theoretic section of `q`.
-/

noncomputable section

open Set Topology CategoryTheory MvPolynomial

namespace StableAdams.AlgebraicPermutativeCategories.HigherKilling

variable {n : ℕ}

/-- Complex coordinates of a real `(n+n)`-vector. -/
def cplxOf (w : Fin (n + n) → ℝ) : Fin n → ℂ := fun i => ⟨w (Fin.castAdd n i), w (Fin.natAdd n i)⟩

/-- Real coordinates of a complex `n`-vector. -/
def realOf (z : Fin n → ℂ) : Fin (n + n) → ℝ := Fin.append (fun i => (z i).re) (fun i => (z i).im)

lemma cplxOf_realOf (z : Fin n → ℂ) : cplxOf (realOf z) = z := by
  funext i
  apply Complex.ext
  · show Fin.append (fun i => (z i).re) (fun i => (z i).im) (Fin.castAdd n i) = _
    rw [Fin.append_left]
  · show Fin.append (fun i => (z i).re) (fun i => (z i).im) (Fin.natAdd n i) = _
    rw [Fin.append_right]

lemma realOf_cplxOf (w : Fin (n + n) → ℝ) : realOf (cplxOf w) = w := by
  funext j
  refine Fin.addCases (fun i => ?_) (fun i => ?_) j
  · show Fin.append _ _ (Fin.castAdd n i) = _
    rw [Fin.append_left]
    rfl
  · show Fin.append _ _ (Fin.natAdd n i) = _
    rw [Fin.append_right]
    rfl

lemma continuous_realOf : Continuous (realOf : (Fin n → ℂ) → Fin (n + n) → ℝ) := by
  refine continuous_pi fun j => ?_
  refine Fin.addCases (fun i => ?_) (fun i => ?_) j
  · simp only [realOf, Fin.append_left]
    exact Complex.continuous_re.comp (continuous_apply i)
  · simp only [realOf, Fin.append_right]
    exact Complex.continuous_im.comp (continuous_apply i)

lemma continuous_cplxOf : Continuous (cplxOf : (Fin (n + n) → ℝ) → Fin n → ℂ) := by
  refine continuous_pi fun i => ?_
  have : (fun w : Fin (n + n) → ℝ => cplxOf w i) =
      fun w => (w (Fin.castAdd n i) : ℂ) + (w (Fin.natAdd n i) : ℂ) * Complex.I := by
    funext w; apply Complex.ext <;> simp [cplxOf]
  rw [this]
  exact (Complex.continuous_ofReal.comp (continuous_apply _)).add
    ((Complex.continuous_ofReal.comp (continuous_apply _)).mul continuous_const)

/-- `ℂ^n ≃ₜ ℝ^{n+n}`. -/
def realOfHomeo : (Fin n → ℂ) ≃ₜ (Fin (n + n) → ℝ) where
  toFun := realOf
  invFun := cplxOf
  left_inv := cplxOf_realOf
  right_inv := realOf_cplxOf
  continuous_toFun := continuous_realOf
  continuous_invFun := continuous_cplxOf

section Parts

variable {σ : Type}

/-- The real part of a complex polynomial, coefficientwise. -/
def rePartP (Q : MvPolynomial σ ℂ) : MvPolynomial σ ℝ := ∑ d ∈ Q.support, monomial d (Q.coeff d).re

/-- The imaginary part of a complex polynomial, coefficientwise. -/
def imPartP (Q : MvPolynomial σ ℂ) : MvPolynomial σ ℝ := ∑ d ∈ Q.support, monomial d (Q.coeff d).im

lemma ofReal_monomial_eval (w : σ → ℝ) (d : σ →₀ ℕ) :
    (d.prod fun i k => ((w i : ℂ)) ^ k) = ((d.prod fun i k => w i ^ k : ℝ) : ℂ) := by
  simp [Finsupp.prod, Complex.ofReal_prod, Complex.ofReal_pow]

lemma eval_rePartP (w : σ → ℝ) (Q : MvPolynomial σ ℂ) :
    eval w (rePartP Q) = (eval (fun i => (w i : ℂ)) Q).re := by
  conv_rhs => rw [Q.as_sum]
  rw [rePartP, map_sum, map_sum, Complex.re_sum]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [eval_monomial, eval_monomial, ofReal_monomial_eval, Complex.re_mul_ofReal]

lemma eval_imPartP (w : σ → ℝ) (Q : MvPolynomial σ ℂ) :
    eval w (imPartP Q) = (eval (fun i => (w i : ℂ)) Q).im := by
  conv_rhs => rw [Q.as_sum]
  rw [imPartP, map_sum, map_sum, Complex.im_sum]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [eval_monomial, eval_monomial, ofReal_monomial_eval, Complex.im_mul_ofReal]

end Parts

/-- The substitution `xᵢ ↦ y_i + √-1 y_{n+i}`. -/
def cpxSub : MvPolynomial (Fin n) ℂ →ₐ[ℂ] MvPolynomial (Fin (n + n)) ℂ :=
  aeval fun i => X (Fin.castAdd n i) + C Complex.I * X (Fin.natAdd n i)

lemma eval_cpxSub (w : Fin (n + n) → ℝ) (p : MvPolynomial (Fin n) ℂ) :
    eval (fun j => (w j : ℂ)) (cpxSub p) = eval (cplxOf w) p := by
  have h : (aeval (fun j => (w j : ℂ))).comp cpxSub = aeval (cplxOf w) := by
    apply MvPolynomial.algHom_ext
    intro i
    simp only [cpxSub, AlgHom.comp_apply, aeval_X, map_add, map_mul, aeval_C]
    apply Complex.ext <;> simp [cplxOf]
  rw [← coe_aeval_eq_eval, ← coe_aeval_eq_eval, ← h]
  rfl

/-- The real system: real and imaginary parts of the substituted polynomials. -/
def realSys (S : Finset (MvPolynomial (Fin n) ℂ)) : Finset (MvPolynomial (Fin (n + n)) ℝ) := by
  classical exact S.image (fun p => rePartP (cpxSub p)) ∪ S.image (fun p => imPartP (cpxSub p))

/-- **The real zero set of the real system is the complex zero set, in real coordinates.** -/
theorem mem_zeroSetF_realSys (S : Finset (MvPolynomial (Fin n) ℂ)) (w : Fin (n + n) → ℝ) :
    w ∈ zeroSetF (realSys S) ↔ ∀ p ∈ S, eval (cplxOf w) p = 0 := by
  classical
  simp only [zeroSetF, realSys, Set.mem_ofPred_eq, Finset.mem_union, Finset.mem_image]
  constructor
  · intro h p hp
    have h1 := h _ (Or.inl ⟨p, hp, rfl⟩)
    have h2 := h _ (Or.inr ⟨p, hp, rfl⟩)
    rw [eval_rePartP, eval_cpxSub] at h1
    rw [eval_imPartP, eval_cpxSub] at h2
    exact Complex.ext h1 h2
  · rintro h P (⟨p, hp, rfl⟩ | ⟨p, hp, rfl⟩)
    · rw [eval_rePartP, eval_cpxSub, h p hp, Complex.zero_re]
    · rw [eval_imPartP, eval_cpxSub, h p hp, Complex.zero_im]

lemma realSys_mono {S S' : Finset (MvPolynomial (Fin n) ℂ)} (h : S ⊆ S') : realSys S ⊆ realSys S' := by
  classical
  exact Finset.union_subset_union (Finset.image_subset_image h) (Finset.image_subset_image h)

/-- An embedding with prescribed range is a homeomorphism onto it. -/
def embHomeo {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {f : X → Y} (hf : IsEmbedding f)
    {S : Set Y} (h : range f = S) : X ≃ₜ S :=
  hf.toHomeomorph.trans (Homeomorph.setCongr h)

lemma embHomeo_apply {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {f : X → Y} (hf : IsEmbedding f)
    {S : Set Y} (h : range f = S) (x : X) : (embHomeo hf h x : Y) = f x := rfl

variable {A : Type} [CommRing A] [Algebra ℂ A]

/-- Real coordinates of a complex point through a presentation. -/
def ptReal (q : MvPolynomial (Fin n) ℂ →ₐ[ℂ] A) (x : AffPt A) : Fin (n + n) → ℝ :=
  realOf (AffPt.coordMap q x)

/-- **The real coordinate map is an embedding.** -/
theorem isEmbedding_ptReal (q : MvPolynomial (Fin n) ℂ →ₐ[ℂ] A) (hq : Function.Surjective q) :
    IsEmbedding (ptReal q) :=
  realOfHomeo.isEmbedding.comp (AffPt.finite_type_affine_point_closed_locus q hq).1.isEmbedding

/-- **Its range is the real zero set of the real system of a spanning set of the kernel.** -/
theorem range_ptReal (q : MvPolynomial (Fin n) ℂ →ₐ[ℂ] A) (hq : Function.Surjective q)
    (S : Finset (MvPolynomial (Fin n) ℂ)) (hS : Ideal.span (S : Set (MvPolynomial (Fin n) ℂ)) = RingHom.ker q) :
    range (ptReal q) = zeroSetF (realSys S) := by
  have hr := (AffPt.finite_type_affine_point_closed_locus q hq).2.1
  ext w
  rw [mem_zeroSetF_realSys]
  constructor
  · rintro ⟨x, rfl⟩ p hp
    rw [ptReal, cplxOf_realOf]
    exact AffPt.coordMap_mem q x p (hS ▸ Ideal.subset_span hp)
  · intro h
    have hz : cplxOf w ∈ AffPt.zeroLocus q := by
      intro p hp
      rw [← hS] at hp
      refine Submodule.span_induction (fun p hp => h p hp) (by simp) (fun a b _ _ ha hb => ?_)
        (fun a b _ hb => ?_) hp
      · rw [map_add, ha, hb, add_zero]
      · rw [smul_eq_mul, map_mul, hb, mul_zero]
    rw [← hr] at hz
    obtain ⟨x, hx⟩ := hz
    exact ⟨x, by rw [ptReal, hx, realOf_cplxOf]⟩

/-- The closed set of points killing `T ⊆ A`. -/
def cpxZero (T : Finset A) : Set (AffPt A) := {x | ∀ a ∈ T, x a = 0}

/-- **Points of the closed subset are the real zero set of the enlarged system.** -/
theorem ptReal_mem_cpxZero (q : MvPolynomial (Fin n) ℂ →ₐ[ℂ] A) (T : Finset A) (lift : A → MvPolynomial (Fin n) ℂ)
    (hlift : ∀ a, q (lift a) = a) (S : Finset (MvPolynomial (Fin n) ℂ))
    (hS : Ideal.span (S : Set (MvPolynomial (Fin n) ℂ)) = RingHom.ker q) (x : AffPt A) :
    x ∈ cpxZero T ↔ ptReal q x ∈ zeroSetF (realSys (S ∪ T.image lift)) := by
  classical
  rw [mem_zeroSetF_realSys, ptReal, cplxOf_realOf]
  constructor
  · intro hx p hp
    rcases Finset.mem_union.1 hp with hp | hp
    · exact AffPt.coordMap_mem q x p (hS ▸ Ideal.subset_span hp)
    · obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hp
      rw [← AffPt.apply_q_eq_eval, hlift, hx a ha]
  · intro h a ha
    have := h (lift a) (Finset.mem_union_right _ (Finset.mem_image_of_mem _ ha))
    rwa [← AffPt.apply_q_eq_eval, hlift] at this

/-- The compact outer window `{x | ‖ptReal x - ptReal χ‖₂ ≤ R}`. -/
def affWin (q : MvPolynomial (Fin n) ℂ →ₐ[ℂ] A) (χ : AffPt A) (R : ℝ) : Set (AffPt A) :=
  {x | 0 ≤ eval (ptReal q x) (ballPoly (ptReal q χ) R)}

/-- The open inner window `{x | ‖ptReal x - ptReal χ‖₂ < r}`. -/
def affBall (q : MvPolynomial (Fin n) ℂ →ₐ[ℂ] A) (χ : AffPt A) (r : ℝ) : Set (AffPt A) :=
  {x | 0 < eval (ptReal q x) (ballPoly (ptReal q χ) r)}

lemma continuous_ptReal (q : MvPolynomial (Fin n) ℂ →ₐ[ℂ] A) : Continuous (ptReal q) :=
  continuous_realOf.comp (continuous_pi fun i => AffPt.continuous_apply (q (X i)))

lemma isOpen_affBall (q : MvPolynomial (Fin n) ℂ →ₐ[ℂ] A) (χ : AffPt A) (r : ℝ) : IsOpen (affBall q χ r) :=
  isOpen_lt continuous_const ((MvPolynomial.continuous_eval _).comp (continuous_ptReal q))

lemma affBall_subset_affWin (q : MvPolynomial (Fin n) ℂ →ₐ[ℂ] A) (χ : AffPt A) {r R : ℝ} (h0 : 0 ≤ r)
    (hr : r ≤ R) : affBall q χ r ⊆ affWin q χ R := by
  intro x hx
  simp only [affBall, affWin, Set.mem_ofPred_eq, eval_ballPoly] at hx ⊢
  nlinarith

lemma mem_affBall_center (q : MvPolynomial (Fin n) ℂ →ₐ[ℂ] A) (χ : AffPt A) {r : ℝ} (hr : 0 < r) :
    χ ∈ affBall q χ r := by
  simp only [affBall, Set.mem_ofPred_eq, eval_ballPoly, sub_self]
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, Finset.sum_const_zero, sub_zero]
  positivity

/-- **Existence of the real model data for any finite-type `ℂ`-algebra.** -/
theorem exists_realModel [Algebra.FiniteType ℂ A] :
    ∃ (n : ℕ) (q : MvPolynomial (Fin n) ℂ →ₐ[ℂ] A) (_ : Function.Surjective q)
      (S : Finset (MvPolynomial (Fin n) ℂ)) (lift : A → MvPolynomial (Fin n) ℂ),
      Ideal.span (S : Set (MvPolynomial (Fin n) ℂ)) = RingHom.ker q ∧ ∀ a, q (lift a) = a := by
  classical
  obtain ⟨n, q, hq⟩ := Algebra.FiniteType.iff_quotient_mvPolynomial''.1 (inferInstance : Algebra.FiniteType ℂ A)
  obtain ⟨S, hS⟩ := (IsNoetherian.noetherian (RingHom.ker (q : MvPolynomial (Fin n) ℂ →+* A)) :
    (RingHom.ker (q : MvPolynomial (Fin n) ℂ →+* A)).FG)
  exact ⟨n, q, hq, S, fun a => (hq a).choose, hS, fun a => (hq a).choose_spec⟩

end StableAdams.AlgebraicPermutativeCategories.HigherKilling
