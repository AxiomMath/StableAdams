/-
Copyright (c) 2026 AxiomMath. All rights reserved.
-/
module

public import StableAdams.Analysis.Complex.Polynomial.SimpleRootLocalHomeomorph
public import Mathlib.FieldTheory.Separable
public import Mathlib.RingTheory.Polynomial.Resultant.Basic
public import Mathlib.Topology.Compactness.CompactlyCoherentSpace
public import Mathlib.Topology.Covering.Basic
public import StableAdams.AlgebraicGeometry.EtaleCohomology.ArtinComparison.FiniteProjection.Multisection
public import StableAdams.AlgebraicGeometry.EtaleCohomology.ArtinComparison.FiniteProjection.HypersurfaceMultisection
public import StableAdams.AlgebraicGeometry.EtaleCohomology.Effacement.CurveFamily.LocalizedBase.NoetherPosition
import Mathlib.Tactic.Basify
import Mathlib.Tactic.ENatToNat
import Mathlib.Topology.Algebra.MvPolynomial
import Mathlib.Topology.Compactness.CompactlyGeneratedSpace
import StableAdams.Analysis.Complex.Polynomial.RootPath
import Std.Internal.Order.Automation
import Std.Tactic.BVDecide.Normalize.Prop
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Hypersurface multisections without Noether position

Let `K ∈ ℂ[x₀, y]` be a hypersurface that need not be monic in the curve coordinate `x₀`. This file
proves the multisection property of `K` over the base open where its `x₀`-leading coefficient and
its `x₀`-discriminant do not vanish.

* **`isCoveringMap_rootSet`**: the roots of a separable monic continuous family of constant degree over a Hausdorff
  compactly coherent base form a covering. It uses `RootLocal.continuous_eval`, `RootLocal.isLocalHomeomorph_rootFst`
  and `RootPath.norm_le_of_root`;
* `discX K = Res_{x₀}(K, ∂K/∂x₀) ∈ ℂ[y]`, and **`separable_of_eval`**: where `lc_{x₀}(K) · discX K ≠ 0`, the
  specialization `K(-, y)` is separable;
* **`isCoveringMap_hyperD_of_sep`**: over an open `O` of the base on which `K(-, y)` has nonzero leading coefficient
  and is separable, the multisection of `K` is a covering with finite fibres;
* **`hyperD_disc_data`**: in particular over `O = {lc_{x₀}(K) · discX K ≠ 0}`.

No coordinate change is made, and `x₀` and the base are those of the family.
-/

noncomputable section

open Polynomial Topology Set StableAdams.AlgebraicPermutativeCategories StableAdams.AlgebraicPermutativeCategories.HigherKilling

namespace StableAdams.EtaleHomotopyType.ConstructibleEffacement

section roots

variable {B : Type} [TopologicalSpace B] {d : ℕ} {φ : B → ℂ[X]}

/-- **The roots of a separable monic family form a covering.** -/
theorem isCoveringMap_rootSet [T2Space B] [CompactlyCoherentSpace B] (hmon : ∀ s, (φ s).Monic)
    (hdeg : ∀ s, (φ s).natDegree = d) (hcoef : ∀ i, Continuous fun s => (φ s).coeff i)
    (hsep : ∀ s, (φ s).Separable) :
    IsCoveringMap fun q : RootLocal.RootSet φ (fun _ => (1 : ℂ)) => q.1.1 := by
  have hroot : RootLocal.RootSet φ (fun _ => (1 : ℂ)) = {q : B × ℂ | (φ q.1).eval q.2 = 0} := by
    ext q; simp [RootLocal.RootSet]
  have hclosed : IsClosed (RootLocal.RootSet φ (fun _ => (1 : ℂ))) := by
    rw [hroot]
    exact isClosed_eq (RootLocal.continuous_eval hdeg hcoef) continuous_const
  have hcont : Continuous fun q : RootLocal.RootSet φ (fun _ => (1 : ℂ)) => q.1.1 :=
    continuous_fst.comp continuous_subtype_val
  have hproper : IsProperMap fun q : RootLocal.RootSet φ (fun _ => (1 : ℂ)) => q.1.1 := by
    refine isProperMap_iff_isCompact_preimage.2 ⟨hcont, fun K hK => ?_⟩
    obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn (f := fun s => 1 + ∑ i ∈ Finset.range d, ‖(φ s).coeff i‖)
      (Continuous.continuousOn (by fun_prop))
    let K' : Set (B × ℂ) := (K ×ˢ Metric.closedBall 0 M) ∩ RootLocal.RootSet φ (fun _ => (1 : ℂ))
    have hK' : IsCompact K' := (hK.prod (isCompact_closedBall _ _)).inter_right hclosed
    have : (fun q : RootLocal.RootSet φ (fun _ => (1 : ℂ)) => q.1.1) ⁻¹' K = Subtype.val ⁻¹' K' := by
      ext ⟨⟨s, t⟩, hq⟩
      simp only [mem_preimage, K', mem_inter_iff, mem_prod, Metric.mem_closedBall, dist_zero_right]
      refine ⟨fun hs => ⟨⟨hs, ?_⟩, hq⟩, fun h => h.1.1⟩
      have h1 := RootPath.norm_le_of_root (hmon s) hq.1
      rw [hdeg] at h1
      exact h1.trans ((le_abs_self _).trans (by simpa using hM s hs))
    rw [this]
    exact hclosed.isClosedEmbedding_subtypeVal.isCompact_preimage hK'
  refine isCoveringMap_iff_isCoveringMapOn_univ.2 (hproper.isClosedMap.isCoveringMapOn_of_isLocalHomeomorphOn
    (fun s _ => ?_) ?_)
  · refine Set.Finite.of_finite_image (f := fun q : RootLocal.RootSet φ (fun _ => (1 : ℂ)) => q.1.2) ?_ ?_
    · refine ((φ s).roots.toFinset.finite_toSet).subset ?_
      rintro _ ⟨⟨⟨s', t⟩, hq⟩, hs, rfl⟩
      simp only [mem_preimage, mem_singleton_iff] at hs
      subst hs
      exact Multiset.mem_toFinset.2 ((mem_roots (hmon _).ne_zero).2 hq.1)
    · rintro ⟨⟨s₁, t₁⟩, h₁⟩ hs₁ ⟨⟨s₂, t₂⟩, h₂⟩ hs₂ he
      simp only [mem_preimage, mem_singleton_iff] at hs₁ hs₂
      simp only at he
      subst hs₁ hs₂ he
      rfl
  · have := RootLocal.isLocalHomeomorph_rootFst (h := fun _ => (1 : ℂ)) hmon hdeg hcoef continuous_const
      (fun q hq => (hsep q.1).eval₂_derivative_ne_zero (RingHom.id ℂ) hq.1)
    exact this.isLocalHomeomorphOn

omit [TopologicalSpace B] in
/-- The fibres of the root projection are finite. -/
theorem finite_fibre_rootSet (hmon : ∀ s, (φ s).Monic) (v : B) :
    ((fun q : RootLocal.RootSet φ (fun _ => (1 : ℂ)) => q.1.1) ⁻¹' {v}).Finite := by
  refine Set.Finite.of_finite_image (f := fun q : RootLocal.RootSet φ (fun _ => (1 : ℂ)) => q.1.2) ?_ ?_
  · refine ((φ v).roots.toFinset.finite_toSet).subset ?_
    rintro _ ⟨⟨⟨s', t⟩, hq⟩, hs, rfl⟩
    simp only [mem_preimage, mem_singleton_iff] at hs
    subst hs
    exact Multiset.mem_toFinset.2 ((mem_roots (hmon _).ne_zero).2 hq.1)
  · rintro ⟨⟨s₁, t₁⟩, h₁⟩ hs₁ ⟨⟨s₂, t₂⟩, h₂⟩ hs₂ he
    simp only [mem_preimage, mem_singleton_iff] at hs₁ hs₂
    simp only at he
    subst hs₁ hs₂ he
    rfl

end roots

variable {m' : ℕ}

/-- The `x₀`-discriminant (resultant with the `x₀`-derivative), a base polynomial. -/
def discX (K : MvPolynomial (Fin (m' + 1)) ℂ) : MvPolynomial (Fin m') ℂ :=
  resultant (MvPolynomial.finSuccEquiv ℂ m' K) (derivative (MvPolynomial.finSuccEquiv ℂ m' K))

/-- **Where `lc_{x₀}(K) · discX K ≠ 0`, the specialization of `K` is separable.** -/
theorem separable_of_eval (K : MvPolynomial (Fin (m' + 1)) ℂ) (y : Fin m' → ℂ)
    (hlc : MvPolynomial.eval y (lcX K) ≠ 0) (hdisc : MvPolynomial.eval y (discX K) ≠ 0) :
    ((MvPolynomial.finSuccEquiv ℂ m' K).map (MvPolynomial.eval y)).Separable := by
  set P := MvPolynomial.finSuccEquiv ℂ m' K
  set ev := MvPolynomial.eval y
  have hdf : (P.map ev).natDegree = P.natDegree := natDegree_map_of_leadingCoeff_ne_zero ev hlc
  have hF0 : P.map ev ≠ 0 := fun h => hlc (by
    rw [← leadingCoeff_map_of_leadingCoeff_ne_zero ev hlc, h, leadingCoeff_zero])
  obtain ⟨k, hk⟩ : ∃ k, (derivative P).natDegree = ((derivative P).map ev).natDegree + k :=
    Nat.exists_eq_add_of_le natDegree_map_le
  have hc : (P.map ev).coeff P.natDegree ≠ 0 := by
    rw [← hdf]; exact leadingCoeff_ne_zero.2 hF0
  have hres : resultant (P.map ev) (derivative (P.map ev)) ≠ 0 := by
    intro h0
    apply hdisc
    change ev (resultant P (derivative P) P.natDegree (derivative P).natDegree) = 0
    rw [← resultant_map_map, hk, resultant_add_right_deg _ _ _ _ k le_rfl, ← derivative_map, ← hdf, h0,
      mul_zero]
  have := (resultant_eq_zero_iff (f := P.map ev) (g := derivative (P.map ev))).not.1 hres
  exact not_not.1 fun hcop => this ⟨Or.inl hF0, hcop⟩

/-- **Over a base open where `K(-, y)` has nonzero leading coefficient and is separable, the multisection of `K` is a
covering with finite fibres.** -/
theorem isCoveringMap_hyperD_of_sep (K : MvPolynomial (Fin (m' + 1)) ℂ) {O : Set (Fin m' → ℂ)} (hO : IsOpen O)
    (hgood : ∀ y ∈ O, MvPolynomial.eval y (lcX K) ≠ 0 ∧
      ((MvPolynomial.finSuccEquiv ℂ m' K).map (MvPolynomial.eval y)).Separable) :
    IsCoveringMap (fun x : restrictBase (hyperD K) O => x.1.1) ∧
      ∀ o, ((fun x : restrictBase (hyperD K) O => x.1.1) ⁻¹' {o}).Finite := by
  have : LocallyCompactSpace O := hO.locallyCompactSpace
  let φ : O → ℂ[X] := fun s =>
    C (MvPolynomial.eval s.1 (lcX K))⁻¹ * (MvPolynomial.finSuccEquiv ℂ m' K).map (MvPolynomial.eval s.1)
  have hlc : ∀ s : O, ((MvPolynomial.finSuccEquiv ℂ m' K).map (MvPolynomial.eval s.1)).leadingCoeff =
      MvPolynomial.eval s.1 (lcX K) := fun s => leadingCoeff_map_of_leadingCoeff_ne_zero _ (hgood s.1 s.2).1
  have hmon : ∀ s, (φ s).Monic := fun s => by
    rw [Monic, leadingCoeff_mul, leadingCoeff_C, hlc, inv_mul_cancel₀ (hgood s.1 s.2).1]
  have hdeg : ∀ s, (φ s).natDegree = degX K := fun s => by
    rw [natDegree_C_mul (inv_ne_zero (hgood s.1 s.2).1)]
    exact natDegree_map_of_leadingCoeff_ne_zero _ (hgood s.1 s.2).1
  have hcoef : ∀ i, Continuous fun s => (φ s).coeff i := fun i => by
    simp only [φ, coeff_C_mul, Polynomial.coeff_map]
    refine Continuous.mul ?_ ?_
    · exact ((MvPolynomial.continuous_eval _).comp continuous_subtype_val).inv₀ fun s => (hgood s.1 s.2).1
    · exact (MvPolynomial.continuous_eval _).comp continuous_subtype_val
  have hsep : ∀ s, (φ s).Separable := fun s =>
    (hgood s.1 s.2).2.unit_mul (isUnit_C.2 (inv_ne_zero (hgood s.1 s.2).1).isUnit)
  have hset : restrictBase (hyperD K) O = RootLocal.RootSet φ (fun _ => (1 : ℂ)) := by
    ext q
    change MvPolynomial.eval (Fin.cons q.2 q.1.1 : Fin (m' + 1) → ℂ) K = 0 ↔ (φ q.1).eval q.2 = 0 ∧ (1 : ℂ) ≠ 0
    rw [MvPolynomial.eval_eq_eval_mv_eval']
    simp only [φ, eval_mul, eval_C, mul_eq_zero, inv_eq_zero, ne_eq, one_ne_zero, not_false_eq_true, and_true,
      (hgood q.1.1 q.1.2).1, false_or]
  rw [hset]
  exact ⟨isCoveringMap_rootSet hmon hdeg hcoef hsep, finite_fibre_rootSet hmon⟩

/-- **The multisection of `K` is a covering with finite fibres over `{lc_{x₀}(K) · discX K ≠ 0}`.** -/
theorem hyperD_disc_data (K : MvPolynomial (Fin (m' + 1)) ℂ) :
    IsOpen {y : Fin m' → ℂ | MvPolynomial.eval y (lcX K * discX K) ≠ 0} ∧
      IsCoveringMap (fun x : restrictBase (hyperD K)
        {y : Fin m' → ℂ | MvPolynomial.eval y (lcX K * discX K) ≠ 0} => x.1.1) ∧
      ∀ o, ((fun x : restrictBase (hyperD K)
        {y : Fin m' → ℂ | MvPolynomial.eval y (lcX K * discX K) ≠ 0} => x.1.1) ⁻¹' {o}).Finite := by
  have hO : IsOpen {y : Fin m' → ℂ | MvPolynomial.eval y (lcX K * discX K) ≠ 0} :=
    isOpen_ne_fun (MvPolynomial.continuous_eval _) continuous_const
  refine ⟨hO, isCoveringMap_hyperD_of_sep K hO fun y hy => ?_⟩
  have hy' : MvPolynomial.eval y (lcX K) * MvPolynomial.eval y (discX K) ≠ 0 := by
    simpa only [Set.mem_ofPred_eq, map_mul] using hy
  exact ⟨left_ne_zero_of_mul hy', separable_of_eval K y (left_ne_zero_of_mul hy') (right_ne_zero_of_mul hy')⟩

end StableAdams.EtaleHomotopyType.ConstructibleEffacement
