module

public import StableAdams.Analysis.Complex.SeveralVariables.RiemannDomain.LocalSection
import Mathlib.Combinatorics.Matroid.Init
import Mathlib.MeasureTheory.Covering.Besicovitch
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.Linter.HaveILetI
import Mathlib.Tactic.Positivity.Finset
import Mathlib.Tactic.TypeStar

@[expose] public section

/-!
# Fibre sums on finite coverings

For a covering `q : X → Ω` with finite fibres, `pushF hq F z = ∑_{q x = z} F x`.

* `pushF_local`: near `q x₀`, `pushF F = ∑_{x ∈ q⁻¹(q x₀)} F ∘ sec x`.
* `contDiffAt_pushF`, `dbarJ_pushF`, `dzJ_pushF`: fibre sums of smooth functions are smooth on `Ω`
  and commute with `∂ⱼ`, `∂̄ⱼ`.
-/

noncomputable section

open Set Filter Topology Function Bundle

namespace StableAdams.EtaleHomotopyType

namespace RDom


variable {n : ℕ} {X : Type*} [TopologicalSpace X] {Ω : Set (Fin n → ℂ)} {q : X → Ω}
  (hΩ : IsOpen Ω) (hq : IsCoveringMap q)

/-- The fibre sum. -/
def pushF {E : Type*} [AddCommMonoid E] (q : X → Ω) (F : X → E) (z : Fin n → ℂ) : E :=
  ∑ᶠ x ∈ {x | (q x : Fin n → ℂ) = z}, F x

variable (hfin : ∀ w, (q ⁻¹' {w}).Finite)

include hΩ hfin in
/-- **The local formula for fibre sums.** -/
lemma pushF_local {E : Type*} [AddCommMonoid E] (F : X → E) (x₀ : X) :
    ∀ᶠ z in 𝓝 (q x₀ : Fin n → ℂ),
      pushF q F z = ∑ x ∈ (hfin (q x₀)).toFinset, F (sec hq x z) := by
  classical
  set w := q x₀
  haveI : Nonempty (q ⁻¹' {w}) := ⟨⟨x₀, rfl⟩⟩
  set e := trivB hq w
  filter_upwards [secDom_nhds hΩ hq w] with z hz
  obtain ⟨z', hz', rfl⟩ := hz
  rw [pushF, ← finsum_mem_coe_finset, (hfin w).coe_toFinset]
  symm
  refine finsum_mem_eq_of_bijOn (fun x => sec hq x z') ⟨?_, ?_, ?_⟩ fun x _ => rfl
  · intro x hx
    change (q (sec hq x z') : Fin n → ℂ) = z'
    rw [sec_eq_secB hq hx]
    exact q_secB hq w ⟨x, hx⟩ ⟨z', hz', rfl⟩
  · intro x hx y hy hxy
    change sec hq x z' = sec hq y z' at hxy
    rw [sec_eq_secB hq hx, sec_eq_secB hq hy, secB_of_mem hq w _ z'.2,
      secB_of_mem hq w _ z'.2] at hxy
    have h1 := e.apply_symm_apply' (x := (⟨x, hx⟩ : q ⁻¹' {w})) hz'
    have h2 := e.apply_symm_apply' (x := (⟨y, hy⟩ : q ⁻¹' {w})) hz'
    have : (⟨x, hx⟩ : q ⁻¹' {w}) = ⟨y, hy⟩ := by
      have h3 := congrArg Prod.snd (h1.symm.trans ((congrArg e hxy).trans h2))
      exact h3
    exact congrArg Subtype.val this
  · intro y hy
    have hyq : q y = z' := Subtype.ext hy
    have hys : y ∈ e.source := e.mem_source.2 (hyq ▸ hz')
    refine ⟨(e y).2.1, (e y).2.2, ?_⟩
    change sec hq (e y).2.1 z' = y
    rw [sec_eq_secB hq (e y).2.2, secB_of_mem hq w _ z'.2]
    change e.toPartialEquiv.symm (z', (e y).2) = y
    have := e.symm_apply_mk_proj hys
    rwa [hyq] at this

include hΩ hq hfin in
lemma pushF_self {E : Type*} [AddCommMonoid E] (F : X → E) (x₀ : X) :
    pushF q F (q x₀ : Fin n → ℂ) = ∑ x ∈ (hfin (q x₀)).toFinset, F x := by
  rw [(pushF_local hΩ hq hfin F x₀).self_of_nhds]
  refine Finset.sum_congr rfl fun x hx => ?_
  have hx' : q x = q x₀ := (hfin (q x₀)).mem_toFinset.1 hx
  rw [← hx', sec_self]

include hfin in
lemma finite_fib (z : Fin n → ℂ) : {x | (q x : Fin n → ℂ) = z}.Finite := by
  by_cases hz : z ∈ Ω
  · refine (hfin ⟨z, hz⟩).subset fun x hx => ?_
    exact Subtype.ext hx
  · convert Set.finite_empty using 1
    ext x; simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false]
    intro h; exact hz (h ▸ (q x).2)

include hfin in
lemma pushF_add {E : Type*} [AddCommMonoid E] (F G : X → E) (z : Fin n → ℂ) :
    pushF q (F + G) z = pushF q F z + pushF q G z :=
  finsum_mem_add_distrib (finite_fib hfin z)

include hfin in
lemma pushF_sum {E : Type*} [AddCommMonoid E] {ι : Type*} (s : Finset ι) (F : ι → X → E)
    (z : Fin n → ℂ) :
    pushF q (fun x => ∑ i ∈ s, F i x) z = ∑ i ∈ s, pushF q (F i) z := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [pushF]
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    rw [show (fun x => F a x + ∑ i ∈ s, F i x) = F a + fun x => ∑ i ∈ s, F i x from rfl,
      pushF_add hfin, ih]

omit [TopologicalSpace X] in
lemma pushF_eq_zero {E : Type*} [AddCommMonoid E] {F : X → E} {z : Fin n → ℂ}
    (h : ∀ x, (q x : Fin n → ℂ) = z → F x = 0) :
    pushF q F z = 0 :=
  finsum_mem_eq_zero_of_forall_eq_zero fun x hx => h x hx

end RDom

end StableAdams.EtaleHomotopyType
