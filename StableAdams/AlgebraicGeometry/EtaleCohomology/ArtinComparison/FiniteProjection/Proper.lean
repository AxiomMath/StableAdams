module

public import StableAdams.AlgebraicGeometry.Analytification.ComplexPoints.EvaluationTopology
public import Mathlib.RingTheory.FiniteType
import Mathlib.Analysis.Polynomial.CauchyBound
import Mathlib.RingTheory.Finiteness.ModuleFinitePresentation
import Mathlib.RingTheory.SimpleRing.Principal
import Mathlib.RingTheory.TotallySplit
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.Linter.HaveILetI
import Mathlib.Topology.Algebra.MvPolynomial
import Mathlib.Topology.Compactness.CompactlyGeneratedSpace
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Analytic properness of finite projections

The analytic side of Noether projections.

For a finite `g : ℂ[x₁, …, x_d] → S` and a complex point `χ` of `S`, every `a ∈ S` satisfies a monic equation over
`ℂ[x]`, so `χ a` is a root of that equation specialized at the coordinates `z = (χ (g xᵢ))ᵢ`. Hence:

* `root_of_eval₂`: `χ a` is a root of the specialized polynomial;
* `norm_le_of_monic`: Cauchy's bound `‖χ a‖ ≤ 1 + ∑ₖ ‖cₖ(z)‖`;
* **`finite_fibre_coordMap`**: the coordinate map `AffPt S → ℂᵈ` has finite fibres;
* **`isCompact_preimage_coordMap`**: compact sets have compact preimages;
* **`isProperMap_coordMap`**: the coordinate map is proper (closed with compact fibres).
-/

noncomputable section

open Polynomial

namespace StableAdams.AlgebraicPermutativeCategories.HigherKilling

open AffPt

variable {S : Type} [CommRing S] [Algebra ℂ S] {d : ℕ} (g : MvPolynomial (Fin d) ℂ →ₐ[ℂ] S)

lemma root_of_eval₂ (χ : AffPt S) {a : S} {p : (MvPolynomial (Fin d) ℂ)[X]}
    (hp : p.eval₂ (g : MvPolynomial (Fin d) ℂ →+* S) a = 0) :
    (p.map (MvPolynomial.eval (coordMap g χ))).IsRoot (χ a) := by
  have hχg : (χ : S →+* ℂ).comp (g : MvPolynomial (Fin d) ℂ →+* S) =
      MvPolynomial.eval (coordMap g χ) :=
    RingHom.ext fun r => apply_q_eq_eval g χ r
  have h := congrArg (χ : S →+* ℂ) hp
  rw [Polynomial.hom_eval₂, map_zero, hχg] at h
  rw [IsRoot.def, eval_map]
  exact h

lemma norm_le_of_monic (χ : AffPt S) {a : S} {p : (MvPolynomial (Fin d) ℂ)[X]} (hpm : p.Monic)
    (hp : p.eval₂ (g : MvPolynomial (Fin d) ℂ →+* S) a = 0) :
    ‖χ a‖ ≤ 1 + ∑ k ∈ Finset.range p.natDegree, ‖MvPolynomial.eval (coordMap g χ) (p.coeff k)‖ := by
  set z := coordMap g χ
  set pz := p.map (MvPolynomial.eval z)
  have hpzm : pz.Monic := hpm.map _
  have hlt := (root_of_eval₂ g χ hp).norm_lt_cauchyBound hpzm.ne_zero
  have hdeg : pz.natDegree = p.natDegree := hpm.natDegree_map _
  have hsup : (Finset.sup (Finset.range p.natDegree) fun k => ‖pz.coeff k‖₊) ≤
      ∑ k ∈ Finset.range p.natDegree, ‖pz.coeff k‖₊ :=
    Finset.sup_le fun k hk => Finset.single_le_sum (f := fun k => ‖pz.coeff k‖₊)
      (fun _ _ => zero_le) hk
  have hcb : Polynomial.cauchyBound pz =
      (Finset.sup (Finset.range pz.natDegree) fun k => ‖pz.coeff k‖₊) / ‖pz.leadingCoeff‖₊ + 1 := rfl
  rw [hcb, hpzm.leadingCoeff, nnnorm_one, div_one, hdeg] at hlt
  have h1 : ‖χ a‖₊ < (∑ k ∈ Finset.range p.natDegree, ‖pz.coeff k‖₊) + 1 :=
    lt_of_lt_of_le hlt (by gcongr)
  have h2 : ‖χ a‖ < (∑ k ∈ Finset.range p.natDegree, ‖pz.coeff k‖) + 1 := by
    have := (NNReal.coe_lt_coe.2 h1)
    simpa [NNReal.coe_sum] using this
  have h3 : ∀ k, pz.coeff k = MvPolynomial.eval z (p.coeff k) := fun k => coeff_map _ _
  simp only [h3] at h2
  linarith

variable {g}

lemma continuous_coordMap : Continuous (coordMap g) :=
  continuous_pi fun i => AffPt.continuous_apply (g (MvPolynomial.X i))

lemma finiteType_of_finite (hg : (g : MvPolynomial (Fin d) ℂ →+* S).Finite) : Algebra.FiniteType ℂ S := by
  have h1 : (algebraMap ℂ (MvPolynomial (Fin d) ℂ)).FiniteType :=
    RingHom.finiteType_algebraMap.2 inferInstance
  have h2 := hg.finiteType.comp h1
  have heq : (g : MvPolynomial (Fin d) ℂ →+* S).comp (algebraMap ℂ (MvPolynomial (Fin d) ℂ)) =
      algebraMap ℂ S := g.comp_algebraMap
  rw [heq] at h2
  exact RingHom.finiteType_algebraMap.1 h2

/-- **Finite fibres.** -/
theorem finite_fibre_coordMap (hg : (g : MvPolynomial (Fin d) ℂ →+* S).Finite) (z : Fin d → ℂ) :
    {χ : AffPt S | coordMap g χ = z}.Finite := by
  haveI := finiteType_of_finite hg
  obtain ⟨n, q, hq⟩ := Algebra.FiniteType.iff_quotient_mvPolynomial''.1 this
  have hint : ∀ i : Fin n, ∃ P : (MvPolynomial (Fin d) ℂ)[X], P.Monic ∧
      P.eval₂ (g : MvPolynomial (Fin d) ℂ →+* S) (q (MvPolynomial.X i)) = 0 :=
    fun i => hg.to_isIntegral (q (MvPolynomial.X i))
  choose P hPm hP using hint
  let R : Fin n → Set ℂ := fun i => ((P i).map (MvPolynomial.eval z)).roots.toFinset
  have hfin : (Set.univ.pi R).Finite := Set.Finite.pi fun i => (Finset.finite_toSet _)
  refine (hfin.preimage (coordMap_injective q hq).injOn).subset fun χ hχ => ?_
  simp only [Set.mem_ofPred_eq] at hχ
  intro i _
  simp only [R, Finset.mem_coe, Multiset.mem_toFinset]
  rw [mem_roots ((hPm i).map _).ne_zero]
  have := root_of_eval₂ g χ (hP i)
  rwa [hχ] at this

/-- **Compact preimages.** -/
theorem isCompact_preimage_coordMap (hg : (g : MvPolynomial (Fin d) ℂ →+* S).Finite)
    {K : Set (Fin d → ℂ)} (hK : IsCompact K) : IsCompact (coordMap g ⁻¹' K) := by
  haveI := finiteType_of_finite hg
  obtain ⟨n, q, hq⟩ := Algebra.FiniteType.iff_quotient_mvPolynomial''.1 this
  have hint : ∀ i : Fin n, ∃ P : (MvPolynomial (Fin d) ℂ)[X], P.Monic ∧
      P.eval₂ (g : MvPolynomial (Fin d) ℂ →+* S) (q (MvPolynomial.X i)) = 0 :=
    fun i => hg.to_isIntegral (q (MvPolynomial.X i))
  choose P hPm hP using hint
  have hce := (finite_type_affine_point_closed_locus q hq).1
  -- uniform bounds on `K`
  have hbd : ∀ i : Fin n, ∃ M : ℝ, ∀ z ∈ K,
      1 + ∑ k ∈ Finset.range (P i).natDegree, ‖MvPolynomial.eval z ((P i).coeff k)‖ ≤ M := by
    intro i
    have hc : Continuous fun z : Fin d → ℂ =>
        1 + ∑ k ∈ Finset.range (P i).natDegree, ‖MvPolynomial.eval z ((P i).coeff k)‖ :=
      continuous_const.fun_add (continuous_finsetSum _ fun k _ =>
        (MvPolynomial.continuous_eval _).norm)
    obtain ⟨M, hM⟩ := (hK.image hc).isBounded.subset_closedBall 0
    exact ⟨M, fun z hz => by
      have := hM ⟨z, hz, rfl⟩
      rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs] at this
      exact (le_abs_self _).trans this⟩
  choose M hM using hbd
  let A := coordMap g ⁻¹' K
  have hAc : IsClosed A := hK.isClosed.preimage continuous_coordMap
  have himg : IsCompact (coordMap q '' A) := by
    refine Metric.isCompact_of_isClosed_isBounded (hce.isClosedMap A hAc) ?_
    refine (Metric.isBounded_iff_subset_closedBall 0).2 ⟨∑ i, max (M i) 0, ?_⟩
    rintro _ ⟨χ, hχ, rfl⟩
    rw [Metric.mem_closedBall, dist_zero_right]
    refine (pi_norm_le_iff_of_nonneg (Finset.sum_nonneg fun i _ => le_max_right _ _)).2 fun i => ?_
    have h1 := norm_le_of_monic g χ (hPm i) (hP i)
    have h2 := hM i _ hχ
    calc ‖coordMap q χ i‖ ≤ M i := h1.trans h2
      _ ≤ max (M i) 0 := le_max_left _ _
      _ ≤ ∑ j, max (M j) 0 := Finset.single_le_sum (f := fun j => max (M j) 0)
          (fun j _ => le_max_right _ _) (Finset.mem_univ i)
  have hpre : A = coordMap q ⁻¹' (coordMap q '' A) :=
    (Set.preimage_image_eq A (coordMap_injective q hq)).symm
  rw [show coordMap g ⁻¹' K = A from rfl, hpre]
  exact hce.isCompact_preimage himg

/-- **The analytic coordinate map of a finite `ℂ[x]`-algebra is proper.** -/
theorem isProperMap_coordMap (hg : (g : MvPolynomial (Fin d) ℂ →+* S).Finite) :
    IsProperMap (coordMap g) :=
  isProperMap_iff_isCompact_preimage.2 ⟨continuous_coordMap, fun _ hK => isCompact_preimage_coordMap hg hK⟩

end StableAdams.AlgebraicPermutativeCategories.HigherKilling
