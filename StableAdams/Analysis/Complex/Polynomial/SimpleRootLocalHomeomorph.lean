module

public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Analysis.CStarAlgebra.Classes
public import Mathlib.RingTheory.SimpleRing.Principal
public import Mathlib.Topology.IsLocalHomeomorph
import Mathlib.RingTheory.WittVector.IsPoly
import Mathlib.Tactic.ReduceModChar
import Mathlib.Tactic.TypeStar
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Simple roots of continuous families of monic complex polynomials

For a topological space `B`, a family `φ : B → ℂ[X]` of monic polynomials of fixed degree `d` with continuous
coefficients, and a continuous `h : B × ℂ → ℂ`, let
`RootSet φ h = {(b, t) | φ_b(t) = 0 ∧ h(b, t) ≠ 0} ⊆ B × ℂ`.

* `exists_root_norm_pow_le`: a monic complex polynomial `p` of positive degree has a root `r` with
  `‖t - r‖ ^ deg p ≤ ‖p(t)‖` (it splits);
* `isOpenMap_rootFst`: hence the projection `RootSet φ h → B` is open (roots move continuously in the
  coarse sense);
* `eval_sub_eval_eq`, `divDiff_self`: the divided difference, continuous in all variables, equal to the
  derivative on the diagonal;
* **`isLocalHomeomorph_rootFst`**: if `φ_b'(t) ≠ 0` at every point of `RootSet φ h`, the projection is a local
  homeomorphism.
-/

open Polynomial Topology Filter Set

namespace StableAdams.AlgebraicPermutativeCategories

namespace RootLocal

/-- **A root near any point**: `‖t - r‖ ^ deg p ≤ ‖p(t)‖` for some root `r`. -/
theorem exists_root_norm_pow_le {p : ℂ[X]} (hp : p.Monic) (hd : 0 < p.natDegree) (t : ℂ) :
    ∃ r ∈ p.roots, ‖t - r‖ ^ p.natDegree ≤ ‖p.eval t‖ := by
  have hcard : Multiset.card p.roots = p.natDegree := IsAlgClosed.card_roots_eq_natDegree
  have hprod : (p.roots.map fun a => X - C a).prod = p :=
    prod_multiset_X_sub_C_of_monic_of_roots_card_eq hp hcard
  have heval : p.eval t = (p.roots.map fun a => t - a).prod := by
    conv_lhs => rw [← hprod]
    rw [eval_multiset_prod, Multiset.map_map]
    congr 1
    refine Multiset.map_congr rfl fun a _ => ?_
    simp
  have hne : p.roots.toFinset.Nonempty := by
    rw [Multiset.toFinset_nonempty, ← Multiset.card_pos, hcard]; exact hd
  obtain ⟨r, hr, hmin⟩ := p.roots.toFinset.exists_min_image (fun a => ‖t - a‖₊) hne
  refine ⟨r, Multiset.mem_toFinset.1 hr, ?_⟩
  have hle : ‖t - r‖₊ ^ Multiset.card (p.roots.map fun a => ‖t - a‖₊) ≤
      (p.roots.map fun a => ‖t - a‖₊).prod :=
    Multiset.pow_card_le_prod fun x hx => by
      obtain ⟨a, ha, rfl⟩ := Multiset.mem_map.1 hx
      exact hmin a (Multiset.mem_toFinset.2 ha)
  rw [Multiset.card_map, hcard] at hle
  have hn : ‖p.eval t‖₊ = (p.roots.map fun a => ‖t - a‖₊).prod := by
    rw [heval]
    have := map_multiset_prod (nnnormHom : ℂ →*₀ NNReal) (p.roots.map fun a => t - a)
    rw [Multiset.map_map] at this
    exact this
  rw [← hn] at hle
  exact_mod_cast hle

variable {B : Type*} [TopologicalSpace B] (φ : B → ℂ[X]) (d : ℕ) (h : B × ℂ → ℂ)

/-- The root space `{(b, t) | φ_b(t) = 0 ∧ h(b, t) ≠ 0}`. -/
def RootSet : Set (B × ℂ) := {p | (φ p.1).eval p.2 = 0 ∧ h p ≠ 0}

variable {φ d}

theorem continuous_eval (hdeg : ∀ b, (φ b).natDegree = d) (hcoef : ∀ i, Continuous fun b => (φ b).coeff i) :
    Continuous fun p : B × ℂ => (φ p.1).eval p.2 := by
  have : (fun p : B × ℂ => (φ p.1).eval p.2) =
      fun p => ∑ i ∈ Finset.range (d + 1), (φ p.1).coeff i * p.2 ^ i := by
    funext p
    exact eval_eq_sum_range' (by rw [hdeg]; omega) _
  rw [this]
  exact continuous_finsetSum _ fun i _ => ((hcoef i).comp continuous_fst).mul (continuous_snd.pow i)

variable {h}

/-- **The projection of the root space is open.** -/
theorem isOpenMap_rootFst (hmon : ∀ b, (φ b).Monic) (hdeg : ∀ b, (φ b).natDegree = d)
    (hcoef : ∀ i, Continuous fun b => (φ b).coeff i) (hh : Continuous h) :
    IsOpenMap fun q : RootSet φ h => q.1.1 := by
  intro V hV
  rw [isOpen_iff_mem_nhds]
  rintro b ⟨q, hqV, rfl⟩
  obtain ⟨W, hW, hWV⟩ := isOpen_induced_iff.1 hV
  have hqV' : q ∈ Subtype.val ⁻¹' W := hWV.symm ▸ hqV
  have hqW : q.1 ∈ W ∩ {p | h p ≠ 0} := ⟨hqV', q.2.2⟩
  have hW' : IsOpen (W ∩ {p | h p ≠ 0}) := hW.inter (isOpen_ne_fun hh continuous_const)
  obtain ⟨O, hO, T, hT, hOT⟩ := mem_nhds_prod_iff.1 (hW'.mem_nhds (show (q.1.1, q.1.2) ∈ _ from hqW))
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 hT
  have hd : 0 < d := by
    rcases Nat.eq_zero_or_pos d with h0 | h0
    · exfalso
      have h1 : φ q.1.1 = 1 := Polynomial.eq_one_of_monic_natDegree_zero (hmon _) (by rw [hdeg, h0])
      have := q.2.1
      rw [h1, eval_one] at this
      exact one_ne_zero this
    · exact h0
  have hc : Continuous fun b => (φ b).eval q.1.2 :=
    (continuous_eval hdeg hcoef).comp (continuous_id.prodMk continuous_const)
  have hO' : {b | ‖(φ b).eval q.1.2‖ < ε ^ d} ∈ 𝓝 q.1.1 := by
    refine (isOpen_lt (continuous_norm.comp hc) continuous_const).mem_nhds ?_
    change ‖(φ q.1.1).eval q.1.2‖ < ε ^ d
    rw [q.2.1, norm_zero]
    exact pow_pos hε d
  refine mem_of_superset (inter_mem hO hO') fun b hb => ?_
  obtain ⟨r, hr, hle⟩ := exists_root_norm_pow_le (hmon b) (by rw [hdeg]; exact hd) q.1.2
  rw [hdeg] at hle
  have hrt : ‖q.1.2 - r‖ < ε := lt_of_pow_lt_pow_left₀ d hε.le (hle.trans_lt hb.2)
  have hmem : (b, r) ∈ W ∩ {p | h p ≠ 0} := hOT ⟨hb.1, hball (by
    rw [Metric.mem_ball, dist_eq_norm, norm_sub_rev]; exact hrt)⟩
  have hroot : (φ b).eval r = 0 := (mem_roots (hmon b).ne_zero).1 hr
  refine ⟨⟨(b, r), hroot, hmem.2⟩, ?_, rfl⟩
  rw [← hWV]
  exact hmem.1

/-! ### The divided difference -/

variable (φ d) in
/-- The divided difference `(φ_b(x) - φ_b(y)) / (x - y)`, as a polynomial expression. -/
def divDiff (b : B) (x y : ℂ) : ℂ :=
  ∑ i ∈ Finset.range (d + 1), (φ b).coeff i * ∑ j ∈ Finset.range i, x ^ j * y ^ (i - 1 - j)

theorem eval_sub_eval_eq (hdeg : ∀ b, (φ b).natDegree = d) (b : B) (x y : ℂ) :
    (φ b).eval x - (φ b).eval y = divDiff φ d b x y * (x - y) := by
  rw [eval_eq_sum_range' (n := d + 1) (by rw [hdeg]; omega), eval_eq_sum_range' (n := d + 1) (by rw [hdeg]; omega),
    ← Finset.sum_sub_distrib, divDiff, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [mul_assoc, (Commute.all x y).geom_sum₂_mul, mul_sub]

theorem divDiff_self (hdeg : ∀ b, (φ b).natDegree = d) (b : B) (t : ℂ) :
    divDiff φ d b t t = (φ b).derivative.eval t := by
  rw [derivative_eval, sum_over_range' _ (fun n => by simp) (d + 1) (by rw [hdeg]; omega), divDiff]
  refine Finset.sum_congr rfl fun i _ => ?_
  have : ∑ j ∈ Finset.range i, t ^ j * t ^ (i - 1 - j) = (i : ℂ) * t ^ (i - 1) := by
    rw [Finset.sum_congr rfl fun j hj => by
      rw [← pow_add, show j + (i - 1 - j) = i - 1 by have := Finset.mem_range.1 hj; omega]]
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  rw [this, mul_assoc]

theorem continuous_divDiff (hcoef : ∀ i, Continuous fun b => (φ b).coeff i) :
    Continuous fun q : B × ℂ × ℂ => divDiff φ d q.1 q.2.1 q.2.2 :=
  continuous_finsetSum _ fun i _ => ((hcoef i).comp continuous_fst).mul
    (continuous_finsetSum _ fun j _ => ((continuous_fst.comp continuous_snd).pow j).mul
      ((continuous_snd.comp continuous_snd).pow _))

/-- **Local injectivity near a simple root.** -/
theorem exists_nhds_root_unique (hdeg : ∀ b, (φ b).natDegree = d)
    (hcoef : ∀ i, Continuous fun b => (φ b).coeff i) {b₀ : B} {t₀ : ℂ}
    (hder : (φ b₀).derivative.eval t₀ ≠ 0) :
    ∃ O : Set B, IsOpen O ∧ b₀ ∈ O ∧ ∃ ε > 0, ∀ b ∈ O, ∀ x ∈ Metric.ball t₀ ε, ∀ y ∈ Metric.ball t₀ ε,
      (φ b).eval x = 0 → (φ b).eval y = 0 → x = y := by
  have hopen : IsOpen {q : B × ℂ × ℂ | divDiff φ d q.1 q.2.1 q.2.2 ≠ 0} :=
    isOpen_ne_fun (continuous_divDiff hcoef) continuous_const
  have hmem : (b₀, t₀, t₀) ∈ {q : B × ℂ × ℂ | divDiff φ d q.1 q.2.1 q.2.2 ≠ 0} := by
    change divDiff φ d b₀ t₀ t₀ ≠ 0
    rw [divDiff_self hdeg]; exact hder
  obtain ⟨O₁, hO₁, T, hT, hOT⟩ := mem_nhds_prod_iff.1 (hopen.mem_nhds hmem)
  obtain ⟨A₁, hA₁, A₂, hA₂, hA⟩ := mem_nhds_prod_iff.1 (show T ∈ 𝓝 (t₀, t₀) from hT)
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 (inter_mem hA₁ hA₂)
  obtain ⟨O, hOsub, hO, hbO⟩ := mem_nhds_iff.1 hO₁
  refine ⟨O, hO, hbO, ε, hε, fun b hb x hx y hy hx0 hy0 => ?_⟩
  have hne : divDiff φ d b x y ≠ 0 :=
    @hOT (b, x, y) (show (b, x, y) ∈ O₁ ×ˢ T from ⟨hOsub hb, hA ⟨(hball hx).1, (hball hy).2⟩⟩)
  have := eval_sub_eval_eq hdeg b x y
  rw [hx0, hy0, sub_zero, eq_comm, mul_eq_zero] at this
  exact sub_eq_zero.1 (this.resolve_left hne)

/-- **The projection of the root space is a local homeomorphism at simple roots.** -/
theorem isLocalHomeomorph_rootFst (hmon : ∀ b, (φ b).Monic) (hdeg : ∀ b, (φ b).natDegree = d)
    (hcoef : ∀ i, Continuous fun b => (φ b).coeff i) (hh : Continuous h)
    (hder : ∀ q ∈ RootSet φ h, (φ q.1).derivative.eval q.2 ≠ 0) :
    IsLocalHomeomorph fun q : RootSet φ h => q.1.1 := by
  refine isLocalHomeomorph_iff_isOpenEmbedding_restrict.2 fun q => ?_
  obtain ⟨O, hO, hbO, ε, hε, huniq⟩ := exists_nhds_root_unique hdeg hcoef (hder q.1 q.2)
  let U : Set (RootSet φ h) := {q' | q'.1.1 ∈ O ∧ q'.1.2 ∈ Metric.ball q.1.2 ε}
  have hU : IsOpen U :=
    (hO.preimage (continuous_fst.comp continuous_subtype_val)).inter
      (Metric.isOpen_ball.preimage (continuous_snd.comp continuous_subtype_val))
  refine ⟨U, hU.mem_nhds ⟨hbO, Metric.mem_ball_self hε⟩, ?_⟩
  refine IsOpenEmbedding.of_continuous_injective_isOpenMap
    ((continuous_fst.comp continuous_subtype_val).comp continuous_subtype_val) ?_
    ((isOpenMap_rootFst hmon hdeg hcoef hh).comp hU.isOpenMap_subtype_val)
  rintro ⟨⟨⟨b₁, t₁⟩, h₁⟩, hU₁⟩ ⟨⟨⟨b₂, t₂⟩, h₂⟩, hU₂⟩ he
  change b₁ = b₂ at he
  subst he
  have ht : t₁ = t₂ := huniq b₁ hU₁.1 t₁ hU₁.2 t₂ hU₂.2 h₁.1 h₂.1
  subst ht
  rfl

end RootLocal

end StableAdams.AlgebraicPermutativeCategories
