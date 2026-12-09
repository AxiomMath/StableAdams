module

public import Mathlib.Analysis.CStarAlgebra.Classes
public import StableAdams.Analysis.Complex.RiemannSurface.HolomorphicSheaf
import Mathlib.Data.Nat.Factorial.DoubleFactorial
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.Linter.Style
import Mathlib.Tactic.TypeStar
import StableAdams.Analysis.Complex.RiemannSurface.Finiteness.H1FiniteDimensional
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Uniform finiteness of holomorphic Čech `H¹` on compact Riemann surfaces

* `LocalSubsheaf.isCobdry_of_inter`: `H¹(U) → H¹(V ∩ U)` is injective when `V` covers `X`;
* `LocalSubsheaf.isCocycle_comp`: pullback of cocycles along a refinement map;
* `H1Span V n`: holomorphic `H¹` of the cover `V` is spanned by `n` classes;
* `h1Span_of_leray`: spanning passes from a Leray-type cover to a refinement;
* `exists_comb_isCobdry`: more than `n` cocycles in an `n`-spanned `H¹` have a nontrivial linear
  combination which is a coboundary;
* **`h1_dim_bound`**: on a compact Riemann surface there is one `n` such that for *every* finite open
  cover, any `N > n` holomorphic cocycles admit a nontrivial combination which is a coboundary.
-/

noncomputable section

open Set Topology Filter
open scoped Manifold ContDiff

namespace StableAdams.EtaleHomotopyType

namespace Artin

namespace LocalSubsheaf

variable {X : Type*} [TopologicalSpace X] (S : LocalSubsheaf X)

/-- **Injectivity of `H¹` under intersection with a cover.** -/
theorem isCobdry_of_inter {I J : Type} (V : I → Set X) (U : J → Set X) (hVo : ∀ i, IsOpen (V i))
    (hUo : ∀ s, IsOpen (U s)) (hV : ∀ x, ∃ i, x ∈ V i) {ζ : J → J → X → ℂ} (hζ : S.IsCocycle U ζ)
    (hcb : S.IsCobdry (fun p : I × J => V p.1 ∩ U p.2) fun p q => ζ p.2 q.2) : S.IsCobdry U ζ := by
  obtain ⟨h, hhP, hh⟩ := hcb
  choose lx hlx using hV
  have hdiag : ∀ t x, x ∈ U t → ζ t t x = 0 := fun t x hx => by
    have := hζ.2 t t t x ⟨⟨hx, hx⟩, hx⟩
    linear_combination -this
  have hindep : ∀ t i j x, x ∈ V i ∩ V j ∩ U t → h (i, t) x = h (j, t) x := fun t i j x hx => by
    have : ζ t t x = h (j, t) x - h (i, t) x := hh (i, t) (j, t) x ⟨⟨hx.1.1, hx.2⟩, ⟨hx.1.2, hx.2⟩⟩
    rw [hdiag t x hx.2] at this
    linear_combination this
  refine ⟨fun t x => h (lx x, t) x, fun t => ?_, fun s t x hx => ?_⟩
  · have hset : U t = ⋃ i, V i ∩ U t := by
      ext x
      simp only [mem_iUnion]
      exact ⟨fun hx => ⟨lx x, hlx x, hx⟩, fun ⟨i, hi⟩ => hi.2⟩
    rw [hset]
    refine S.glue (fun i => (hVo i).inter (hUo t)) fun i => ?_
    refine S.congr (hhP (i, t)) fun x hx => ?_
    exact hindep t i (lx x) x ⟨⟨hx.1, hlx x⟩, hx.2⟩
  · exact hh (lx x, s) (lx x, t) x ⟨⟨hlx x, hx.1⟩, ⟨hlx x, hx.2⟩⟩

/-- Pullback of cocycles along a refinement map. -/
lemma isCocycle_comp {I J : Type} {V : I → Set X} {W : J → Set X} (τ : J → I)
    (hτ : ∀ j, W j ⊆ V (τ j)) {ξ : I → I → X → ℂ} (hξ : S.IsCocycle V ξ) :
    S.IsCocycle W fun j k => ξ (τ j) (τ k) :=
  ⟨fun j k => S.mono (hξ.1 (τ j) (τ k)) (inter_subset_inter (hτ j) (hτ k)),
    fun j k l x hx => hξ.2 _ _ _ x ⟨⟨hτ j hx.1.1, hτ k hx.1.2⟩, hτ l hx.2⟩⟩

end LocalSubsheaf

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]

/-- **Holomorphic `H¹` of the cover `V` is spanned by `n` classes.** -/
def H1Span {ι : Type} (V : ι → Set X) (n : ℕ) : Prop :=
  ∃ b : Fin n → ι → ι → X → ℂ, (∀ m, (holoSheafM X).IsCocycle V (b m)) ∧
    ∀ ζ, (holoSheafM X).IsCocycle V ζ → ∃ t : Fin n → ℂ,
      (holoSheafM X).IsCobdry V fun j k x => ζ j k x - ∑ m, t m * b m j k x

lemma mdiffOn_lincomb {N : ℕ} (c : Fin N → ℂ) {f : Fin N → X → ℂ} {s : Set X}
    (hf : ∀ k, MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) (f k) s) :
    MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) (fun x => ∑ k, c k * f k x) s := by
  have h := MDifferentiableOn.sum (t := Finset.univ) (fun k _ => (hf k).const_smul (c k))
  refine h.congr fun x _ => ?_
  simp [Finset.sum_apply, smul_eq_mul]

/-- Linear combinations of holomorphic cocycles are cocycles. -/
lemma isCocycle_lincomb {ι : Type} {V : ι → Set X} {N : ℕ} (c : Fin N → ℂ)
    {ζ : Fin N → ι → ι → X → ℂ} (hζ : ∀ k, (holoSheafM X).IsCocycle V (ζ k)) :
    (holoSheafM X).IsCocycle V fun i j x => ∑ k, c k * ζ k i j x := by
  refine ⟨fun i j => mdiffOn_lincomb c fun k => (hζ k).1 i j, fun i j l x hx => ?_⟩
  simp only [← Finset.sum_add_distrib, ← mul_add]
  exact Finset.sum_congr rfl fun k _ => by rw [(hζ k).2 i j l x hx]

/-- **Spanning passes to refinements** of a cover whose members are Leray for the refinement. -/
theorem h1Span_of_leray {I J : Type} (V : I → Set X) (W : J → Set X) (hVo : ∀ i, IsOpen (V i))
    (hWo : ∀ j, IsOpen (W j)) (τ : J → I) (hτ : ∀ j, W j ⊆ V (τ j)) (hcov : ∀ i, V i ⊆ ⋃ j, W j)
    (hH : ∀ i, (holoSheafM X).H1Zero fun j => V i ∩ W j) {n : ℕ} (hV : H1Span V n) :
    H1Span W n := by
  obtain ⟨b, hb, hsp⟩ := hV
  refine ⟨fun m j k => b m (τ j) (τ k), fun m => (holoSheafM X).isCocycle_comp τ hτ (hb m),
    fun ζ hζ => ?_⟩
  obtain ⟨ξ, η, hξ, hηP, hrel⟩ := (holoSheafM X).leray_surj V W hVo hWo τ hτ hcov hH ζ hζ
  obtain ⟨t, g, hgP, hg⟩ := hsp ξ hξ
  refine ⟨t, fun j => g (τ j) + η j, fun j => ((hgP (τ j)).mono (hτ j)).add (hηP j),
    fun j k x hx => ?_⟩
  have h1 := hg (τ j) (τ k) x ⟨hτ j hx.1, hτ k hx.2⟩
  show ζ j k x - ∑ m, t m * b m (τ j) (τ k) x = (g (τ k) + η k) x - (g (τ j) + η j) x
  rw [hrel j k x hx]
  simp only [Pi.add_apply]
  linear_combination h1

/-- **Dependence**: more than `n` cocycles in an `n`-spanned `H¹` have a nontrivial linear combination
which is a coboundary. -/
theorem exists_comb_isCobdry {ι : Type} {V : ι → Set X} {n : ℕ} (hV : H1Span V n) {N : ℕ}
    (hN : n < N) (ζ : Fin N → ι → ι → X → ℂ) (hζ : ∀ k, (holoSheafM X).IsCocycle V (ζ k)) :
    ∃ c : Fin N → ℂ, c ≠ 0 ∧ (holoSheafM X).IsCobdry V fun i j x => ∑ k, c k * ζ k i j x := by
  obtain ⟨b, -, hsp⟩ := hV
  choose t g hgP hg using fun k => hsp (ζ k) (hζ k)
  have hnli : ¬ LinearIndependent ℂ t := fun hli => by
    have := hli.fintype_card_le_finrank
    simp only [Fintype.card_fin, Module.finrank_fin_fun] at this
    omega
  obtain ⟨c, hc0, k₀, hk₀⟩ := Fintype.not_linearIndependent_iff.1 hnli
  have hcm : ∀ m, ∑ k, c k * t k m = 0 := fun m => by
    have := congrFun hc0 m
    simpa [Finset.sum_apply, smul_eq_mul] using this
  refine ⟨c, fun h => hk₀ (by rw [h]; rfl), fun i x => ∑ k, c k * g k i x,
    fun i => mdiffOn_lincomb c fun k => hgP k i, fun i j x hx => ?_⟩
  have key : ∀ k, ζ k i j x = g k j x - g k i x + ∑ m, t k m * b m i j x := fun k => by
    have := hg k i j x hx
    linear_combination this
  simp only [key, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
  have hz : ∑ k, ∑ m, c k * (t k m * b m i j x) = 0 := by
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun m _ => ?_
    have : ∑ k, c k * (t k m * b m i j x) = (∑ k, c k * t k m) * b m i j x := by
      rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun k _ => by ring
    rw [this, hcm m, zero_mul]
  rw [hz, add_zero, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun k _ => by ring

/-- **Uniform finiteness of holomorphic `H¹` on a compact Riemann surface**: one bound `n` works
for every finite open cover. -/
theorem h1_dim_bound (X : Type) [TopologicalSpace X] [T2Space X] [ChartedSpace ℂ X]
    [IsManifold 𝓘(ℂ) 1 X] [CompactSpace X] :
    ∃ n : ℕ, ∀ (σ : Type) [Fintype σ] (U : σ → Set X), (∀ s, IsOpen (U s)) → ⋃ s, U s = univ →
      ∀ N : ℕ, n < N → ∀ ζ : Fin N → σ → σ → X → ℂ, (∀ k, (holoSheafM X).IsCocycle U (ζ k)) →
        ∃ c : Fin N → ℂ, c ≠ 0 ∧ (holoSheafM X).IsCobdry U fun s t x => ∑ k, c k * ζ k s t x := by
  obtain ⟨ι, hι, V, hVo, hVcov, hLer, n, b, hb, hsp⟩ := finite_H1_compact X
  refine ⟨n, fun σ _ U hUo hUcov N hN ζ hζ => ?_⟩
  have hU : ∀ x, ∃ s, x ∈ U s := fun x => mem_iUnion.1 (hUcov ▸ mem_univ x)
  have hVx : ∀ x, ∃ i, x ∈ V i := fun x => mem_iUnion.1 (hVcov ▸ mem_univ x)
  let W : ι × σ → Set X := fun p => V p.1 ∩ U p.2
  have hWo : ∀ p, IsOpen (W p) := fun p => (hVo p.1).inter (hUo p.2)
  have hcov : ∀ i, V i ⊆ ⋃ p, W p := fun i x hx => by
    obtain ⟨s, hs⟩ := hU x
    exact mem_iUnion.2 ⟨(i, s), hx, hs⟩
  have hH : ∀ i, (holoSheafM X).H1Zero fun p => V i ∩ W p := fun i =>
    hLer i (ι × σ) (fun p => V i ∩ W p) (fun p => (hVo i).inter (hWo p)) (by
      ext x
      simp only [mem_iUnion]
      constructor
      · rintro ⟨p, hp⟩; exact hp.1
      · intro hx
        obtain ⟨s, hs⟩ := hU x
        exact ⟨(i, s), hx, hx, hs⟩)
  have hW : H1Span W n :=
    h1Span_of_leray V W hVo hWo Prod.fst (fun p => inter_subset_left) hcov hH ⟨b, hb, hsp⟩
  obtain ⟨c, hc, hcb⟩ := exists_comb_isCobdry hW hN (fun k p q => ζ k p.2 q.2)
    fun k => (holoSheafM X).isCocycle_comp Prod.snd (fun p => inter_subset_right) (hζ k)
  exact ⟨c, hc, (holoSheafM X).isCobdry_of_inter V U hVo hUo hVx (isCocycle_lincomb c hζ) hcb⟩

end Artin

end StableAdams.EtaleHomotopyType
