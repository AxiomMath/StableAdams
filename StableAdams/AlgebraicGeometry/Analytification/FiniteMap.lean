module

public import StableAdams.AlgebraicGeometry.Analytification.ComplexPoints.EvaluationTopology
public import Mathlib.Algebra.Polynomial.Degree.Defs
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.RingTheory.Finiteness.Defs
import Mathlib.Analysis.Polynomial.CauchyBound
import Mathlib.RingTheory.SimpleRing.Principal
import Mathlib.RingTheory.WittVector.IsPoly
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.ReduceModChar
import Mathlib.Topology.Compactness.CompactlyGeneratedSpace
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Complex points of finite algebra maps

Let `φ : A →ₐ[ℂ] B` be a finite map of complex algebras (`φ.toRingHom.Finite`), and
`res = AffPt.comap φ : AffPt B → AffPt A` the restriction of complex points, for the evaluation
topology.

* `finite_fibre`: every fibre of `res` is finite. A point `χ` over `ψ` is determined by its values
  on finitely many module generators `bᵢ`. Each `χ(bᵢ)` is a root of the monic polynomial `Pᵢ^ψ`,
  where `Pᵢ(bᵢ) = 0` is an integral equation.
* `isCompact_preimage`: preimages of compact sets are compact. The values `χ(b)` are bounded
  uniformly over a compact set of `ψ` by Cauchy's root bound. The image of the preimage in `ℂ^B`
  is closed and contained in a product of closed balls.
* **`isProperMap_comap`**, **`isClosedMap_comap`**: if `AffPt A` is Hausdorff and locally compact
  (e.g. `A` of finite type), `res` is proper, hence closed.
-/

noncomputable section

open Polynomial Topology NNReal

namespace StableAdams.EtaleHomotopyType

namespace Artin

open StableAdams.AlgebraicPermutativeCategories

variable {A B : Type} [CommRing A] [Algebra ℂ A] [CommRing B] [Algebra ℂ B] (φ : A →ₐ[ℂ] B)

/-- The value of a point at an element integral over `A` is a root of the transported integral
equation. -/
lemma eval_map_eq_zero (χ : AffPt B) {b : B} {P : A[X]} (hP : eval₂ φ.toRingHom b P = 0) :
    (P.map ((AffPt.comap φ χ : A →ₐ[ℂ] ℂ) : A →+* ℂ)).eval (χ b) = 0 := by
  rw [eval_map]
  have := congrArg (χ : B →+* ℂ) hP
  rw [Polynomial.hom_eval₂, map_zero] at this
  exact this

/-- The Cauchy-type bound `1 + ∑ ‖coeffs‖` of the transported integral equation. -/
def rootBound (P : A[X]) (ψ : AffPt A) : ℝ :=
  1 + ∑ i ∈ Finset.range P.natDegree, ‖ψ (P.coeff i)‖

lemma continuous_rootBound (P : A[X]) : Continuous (rootBound P) :=
  continuous_const.add (g := fun ψ : AffPt A => ∑ i ∈ Finset.range P.natDegree, ‖ψ (P.coeff i)‖)
    (continuous_finsetSum _ fun i _ => (AffPt.continuous_apply (P.coeff i)).norm)

/-- **Roots of monic transported polynomials are bounded by `rootBound`.** -/
lemma norm_le_rootBound {P : A[X]} (hP : P.Monic) (ψ : AffPt A) {t : ℂ}
    (ht : (P.map ((ψ : A →ₐ[ℂ] ℂ) : A →+* ℂ)).eval t = 0) : ‖t‖ ≤ rootBound P ψ := by
  set pm := P.map ((ψ : A →ₐ[ℂ] ℂ) : A →+* ℂ) with hpm
  have hm : pm.Monic := hP.map _
  have hlt := Polynomial.IsRoot.norm_lt_cauchyBound hm.ne_zero ht
  have hlt' : ‖t‖ < (cauchyBound pm : ℝ) := by
    rw [← coe_nnnorm]
    exact_mod_cast hlt
  refine hlt'.le.trans ?_
  have hs : (Finset.range pm.natDegree).sup (fun i => ‖pm.coeff i‖₊) ≤
      ∑ i ∈ Finset.range pm.natDegree, ‖pm.coeff i‖₊ :=
    Finset.sup_le fun i hi => Finset.single_le_sum (f := fun j => ‖pm.coeff j‖₊)
      (fun _ _ => zero_le) hi
  have hs' := NNReal.coe_le_coe.2 hs
  rw [NNReal.coe_sum] at hs'
  rw [cauchyBound, hm.leadingCoeff, nnnorm_one, div_one, NNReal.coe_add, NNReal.coe_one,
    rootBound, hP.natDegree_map, add_comm (1 : ℝ)] at *

  refine add_le_add_left (hs'.trans_eq (Finset.sum_congr rfl fun i _ => ?_)) 1
  rw [coe_nnnorm, hpm, coeff_map]
  rfl

variable {φ}

/-- Integral equations and module generators of a finite map. -/
structure FinData (φ : A →ₐ[ℂ] B) where
  /-- Module generators. -/
  s : Finset B
  /-- Coefficients expressing every element in terms of the generators. -/
  coef : B → B → A
  spec : ∀ b, b = ∑ i ∈ s, φ (coef b i) * i
  /-- Integral equations of the generators. -/
  P : B → A[X]
  monic : ∀ i, (P i).Monic
  root : ∀ i ∈ s, eval₂ φ.toRingHom i (P i) = 0

/-- **The data of a finite map.** -/
lemma nonempty_finData (hφ : φ.toRingHom.Finite) : Nonempty (FinData φ) := by
  let := φ.toRingHom.toAlgebra
  have hfin : Module.Finite A B := hφ
  obtain ⟨s, hs⟩ := hfin.fg_top
  have hint := RingHom.Finite.to_isIntegral hφ
  have hmem : ∀ b : B, ∃ c : B → A, ∑ i ∈ s, c i • i = b := fun b => by
    have : b ∈ Submodule.span A (s : Set B) := hs ▸ Submodule.mem_top
    obtain ⟨c, hc⟩ := (Submodule.mem_span_finset).1 this
    exact ⟨c, hc.2⟩
  choose coef hcoef using hmem
  have hP : ∀ i : B, ∃ P : A[X], P.Monic ∧ eval₂ φ.toRingHom i P = 0 := fun i => hint i
  choose P hPm hPr using hP
  refine ⟨⟨s, coef, fun b => ?_, P, hPm, fun i _ => hPr i⟩⟩
  conv_lhs => rw [← hcoef b]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Algebra.smul_def]
  rfl

variable (D : FinData φ)

lemma apply_eq (χ : AffPt B) (b : B) :
    χ b = ∑ i ∈ D.s, AffPt.comap φ χ (D.coef b i) * χ i := by
  conv_lhs => rw [D.spec b]
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_mul]
  rfl

include D in
/-- Finite fibres, from the data. -/
theorem finite_fibre_of (ψ : AffPt A) : (AffPt.comap φ ⁻¹' {ψ}).Finite := by
  let ev : AffPt B → (D.s → ℂ) := fun χ i => χ i
  have hinj : Set.InjOn ev (AffPt.comap φ ⁻¹' {ψ}) := by
    intro χ hχ χ' hχ' h
    ext b
    rw [apply_eq D χ b, apply_eq D χ' b, Set.mem_preimage, Set.mem_singleton_iff] at *
    rw [hχ, hχ']
    refine Finset.sum_congr rfl fun i hi => ?_
    congr 1
    exact congrFun h ⟨i, hi⟩
  refine Set.Finite.of_finite_image ?_ hinj
  refine (Set.Finite.pi (t := fun i : D.s =>
    {t : ℂ | ((D.P i).map ((ψ : A →ₐ[ℂ] ℂ) : A →+* ℂ)).IsRoot t})
      fun i => Polynomial.finite_setOfPred_isRoot ((D.monic i).map _).ne_zero).subset ?_
  rintro _ ⟨χ, hχ, rfl⟩ i _
  have := eval_map_eq_zero φ χ (D.root i i.2)
  rw [Set.mem_preimage, Set.mem_singleton_iff] at hχ
  rw [hχ] at this
  exact this

/-- The set of complex algebra homomorphisms in `ℂ^B` is closed. -/
lemma isClosed_range_eval : IsClosed (Set.range (AffPt.eval : AffPt B → B → ℂ)) := by
  have : Set.range (AffPt.eval : AffPt B → B → ℂ) =
      {f | f 1 = 1} ∩ (⋂ x : B, ⋂ y : B, {f | f (x * y) = f x * f y}) ∩
        (⋂ x : B, ⋂ y : B, {f | f (x + y) = f x + f y}) ∩
          (⋂ c : ℂ, {f | f (algebraMap ℂ B c) = c}) := by
    ext f
    simp only [Set.mem_range, Set.mem_inter_iff, Set.mem_iInter, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨χ, rfl⟩
      exact ⟨⟨⟨map_one χ, fun x y => map_mul χ x y⟩, fun x y => map_add χ x y⟩,
        fun c => χ.commutes c⟩
    · rintro ⟨⟨⟨h1, hm⟩, ha⟩, hc⟩
      have hz : f 0 = 0 := by
        have := ha 0 0
        simp only [add_zero] at this
        exact left_eq_add.1 this
      let χ : B →ₐ[ℂ] ℂ :=
        { toFun := f, map_one' := h1, map_mul' := hm, map_zero' := hz, map_add' := ha,
          commutes' := hc }
      exact ⟨χ, rfl⟩
  rw [this]
  refine ((IsClosed.inter (IsClosed.inter (isClosed_eq (continuous_apply 1) continuous_const) ?_)
    ?_).inter ?_)
  · exact isClosed_iInter fun x => isClosed_iInter fun y =>
      isClosed_eq (continuous_apply _) ((continuous_apply x).mul (continuous_apply y))
  · exact isClosed_iInter fun x => isClosed_iInter fun y =>
      isClosed_eq (continuous_apply _) ((continuous_apply x).add (continuous_apply y))
  · exact isClosed_iInter fun c => isClosed_eq (continuous_apply _) continuous_const

include D in
/-- Compact preimages, from the data. -/
theorem isCompact_preimage_of {K : Set (AffPt A)} (hK : IsCompact K) :
    IsCompact (AffPt.comap φ ⁻¹' K) := by
  have hC : ∀ a : A, ∃ C : ℝ, ∀ ψ ∈ K, ‖ψ a‖ ≤ C := fun a =>
    hK.exists_bound_of_continuousOn (AffPt.continuous_apply a).continuousOn |>.imp
      fun C h ψ hψ => by simpa using h ψ hψ
  choose C hC using hC
  have hR : ∀ i : B, ∃ R : ℝ, ∀ ψ ∈ K, rootBound (D.P i) ψ ≤ R := fun i =>
    hK.exists_bound_of_continuousOn (continuous_rootBound (D.P i)).continuousOn |>.imp
      fun R h ψ hψ => (Real.le_norm_self _).trans (h ψ hψ)
  choose R hR using hR
  let M : B → ℝ := fun b => ∑ i ∈ D.s, C (D.coef b i) * R i
  rw [AffPt.isEmbedding_eval.isCompact_iff]
  refine (isCompact_univ_pi fun b => isCompact_closedBall (0 : ℂ) (M b)).of_isClosed_subset ?_ ?_
  · have hKe : IsClosed (AffPt.eval '' K) :=
      (hK.image AffPt.isEmbedding_eval.continuous).isClosed
    let r : (B → ℂ) → (A → ℂ) := fun f a => f (φ a)
    have hr : Continuous r := continuous_pi fun a => continuous_apply (φ a)
    have : AffPt.eval '' (AffPt.comap φ ⁻¹' K) =
        Set.range (AffPt.eval : AffPt B → B → ℂ) ∩ r ⁻¹' (AffPt.eval '' K) := by
      ext f
      constructor
      · rintro ⟨χ, hχ, rfl⟩
        exact ⟨⟨χ, rfl⟩, ⟨_, hχ, rfl⟩⟩
      · rintro ⟨⟨χ, rfl⟩, ⟨ψ, hψ, he⟩⟩
        refine ⟨χ, ?_, rfl⟩
        have : ψ = AffPt.comap φ χ := AffPt.eval_injective he
        rw [Set.mem_preimage, ← this]
        exact hψ
    rw [this]
    exact isClosed_range_eval.inter (hKe.preimage hr)
  · rintro _ ⟨χ, hχ, rfl⟩ b _
    rw [Metric.mem_closedBall, dist_zero_right]
    change ‖χ b‖ ≤ M b
    rw [apply_eq D χ b]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i hi => ?_)
    rw [norm_mul]
    have h1 : ‖AffPt.comap φ χ (D.coef b i)‖ ≤ C (D.coef b i) := hC _ _ hχ
    have h2 : ‖χ i‖ ≤ R i :=
      (norm_le_rootBound (D.monic i) _ (eval_map_eq_zero φ χ (D.root i hi))).trans (hR i _ hχ)
    exact mul_le_mul h1 h2 (norm_nonneg _) ((norm_nonneg _).trans h1)

variable (hφ : φ.toRingHom.Finite)
include hφ

/-- **Finite fibres.** -/
theorem finite_fibre (ψ : AffPt A) : (AffPt.comap φ ⁻¹' {ψ}).Finite :=
  finite_fibre_of (nonempty_finData hφ).some ψ

/-- **Preimages of compact sets are compact.** -/
theorem isCompact_preimage {K : Set (AffPt A)} (hK : IsCompact K) :
    IsCompact (AffPt.comap φ ⁻¹' K) :=
  isCompact_preimage_of (nonempty_finData hφ).some hK

variable [T2Space (AffPt A)] [WeaklyLocallyCompactSpace (AffPt A)]

/-- **The restriction of complex points along a finite map is proper.** -/
theorem isProperMap_comap : IsProperMap (AffPt.comap φ) :=
  isProperMap_iff_isCompact_preimage.2 ⟨AffPt.continuous_comap φ, fun _ hK => isCompact_preimage hφ hK⟩

/-- **The restriction of complex points along a finite map is closed.** -/
theorem isClosedMap_comap : IsClosedMap (AffPt.comap φ) := (isProperMap_comap hφ).isClosedMap

end Artin

end StableAdams.EtaleHomotopyType
