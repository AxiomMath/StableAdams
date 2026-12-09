module

public import Mathlib.LinearAlgebra.Matrix.Adjugate
public import Mathlib.Analysis.CStarAlgebra.Classes
public import Mathlib.RingTheory.Finiteness.Defs
public import StableAdams.Geometry.ComplexAnalytic.RiemannExistence.PuncturedLine.ModerateAlgebraOverBase
import Mathlib.RingTheory.Etale.Weakly
import Mathlib.RingTheory.Finiteness.ModuleFinitePresentation
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.RingTheory.SimpleRing.Principal
import Mathlib.RingTheory.TotallySplit
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.Linter.HaveILetI
import Mathlib.Topology.Algebra.Module.Cardinality
import StableAdams.Geometry.ComplexAnalytic.RiemannExistence.PuncturedLine.FiberInterpolation
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Finiteness of `B = modAlg S p` over `A = ℂ[t, 1/∏(t - s)]`

Choose a fibre `F₀` (of the constant cardinality `d`) and Lagrange elements `L i ∈ B` for it. With the
Gram matrix `G = (Tr(L_i L_j)) ∈ M_d(A)`, the vector `β(b) = (Tr(b L_j))` and `δ = det G`,
the proof shows `δ · b = ∑_i (adj G · β(b))_i L_i` in `B` for every `b ∈ B`. Pointwise this is
`Nᵀ adj(N Nᵀ) N = det(N Nᵀ)` (`adj_identity`). `δ` does not vanish at `F₀`; since `B` consists of
continuous functions,
multiplication by `δ` is injective, and **`finite_modAlg`**: `B` is a finite `A`-module.
-/

noncomputable section

open Set Topology Filter Polynomial Matrix

namespace StableAdams.EtaleHomotopyType

namespace Artin

variable {S : Finset ℂ} {E : Type} [TopologicalSpace E] {p : E → ((↑S : Set ℂ)ᶜ : Set ℂ)}

lemma adj_identity {d : ℕ} (N : Matrix (Fin d) (Fin d) ℂ) :
    Nᵀ * adjugate (N * Nᵀ) * N = (N * Nᵀ).det • (1 : Matrix (Fin d) (Fin d) ℂ) := by
  rw [adjugate_mul_distrib, ← Matrix.mul_assoc, Matrix.mul_assoc _ (adjugate N), adjugate_mul,
    mul_adjugate]
  simp only [Matrix.mul_smul, Matrix.mul_one, smul_smul, det_mul, det_transpose]

/-- Evaluation of `A` at a point of `E`. -/
def evA (e : E) : AS S →+* ℂ := (evB (S := S) (p := p) e).toRingHom.comp (φB S p).toRingHom

lemma evA_apply (e : E) (α : AS S) : evA (p := p) e α = ((φB S p α : modAlg S p) : E → ℂ) e := rfl

lemma sum_fibre_eq {F : Finset E} {d : ℕ} (σ : Fin d ≃ F) (f : E → ℂ) :
    ∑ x ∈ F, f x = ∑ k, f (σ k) := by
  rw [← Finset.sum_coe_sort F f]
  exact (Equiv.sum_comp σ (fun x : F => f x)).symm

variable (hp : IsCoveringMap p) (hfin : ∀ y, (p ⁻¹' {y}).Finite)

include hp hfin in
/-- **Finiteness** of the algebra of moderate holomorphic functions over `ℂ[t, 1/∏(t - s)]`. -/
theorem finite_modAlg :
    letI := (φB S p).toRingHom.toAlgebra
    Module.Finite (AS S) (modAlg S p) := by
  classical
  letI := (φB S p).toRingHom.toAlgebra
  obtain ⟨d, hd⟩ := card_fibre_const hp hfin
  by_cases hE : IsEmpty E
  · haveI : Subsingleton (modAlg S p) := ⟨fun a b => Subtype.ext (funext fun e => hE.elim e)⟩
    exact Module.Finite.of_finite
  obtain ⟨e₀⟩ := not_isEmpty_iff.1 hE
  set F₀ := (hfin (p e₀)).toFinset
  have hF₀ : ∀ y ∈ F₀, ∀ z ∈ F₀, p y = p z := by
    intro y hy z hz
    rw [Set.Finite.mem_toFinset, mem_preimage, mem_singleton_iff] at hy hz
    rw [hy, hz]
  let σ₀ : Fin d ≃ F₀ := (F₀.equivFinOfCardEq (hd _)).symm
  have hL : ∀ i : Fin d, ∃ L : modAlg S p, (L : E → ℂ) (σ₀ i) = 1 ∧
      ∀ y ∈ F₀, y ≠ σ₀ i → (L : E → ℂ) y = 0 := fun i =>
    exists_lagrange hp hfin F₀ hF₀ (σ₀ i).2
  choose L hL1 hL0 using hL
  have htr : ∀ c : modAlg S p, ∃ α : AS S, ((φB S p α : modAlg S p) : E → ℂ) = trB hfin (c : E → ℂ) :=
    fun c => exists_trB_eq hfin hp c
  choose τ hτ using htr
  let G : Matrix (Fin d) (Fin d) (AS S) := Matrix.of fun i j => τ (L i * L j)
  let β : modAlg S p → Fin d → AS S := fun b j => τ (b * L j)
  set δ := G.det
  -- pointwise data on a fibre
  have hpt : ∀ e : E, ∃ (σ : Fin d ≃ (hfin (p e)).toFinset) (k₀ : Fin d), (σ k₀ : E) = e := by
    intro e
    let σ : Fin d ≃ (hfin (p e)).toFinset := ((hfin (p e)).toFinset.equivFinOfCardEq (hd _)).symm
    refine ⟨σ, σ.symm ⟨e, by simp⟩, by simp⟩
  have hev_tr : ∀ (e : E) (c : modAlg S p) (σ : Fin d ≃ (hfin (p e)).toFinset),
      evA (p := p) e (τ c) = ∑ k, (c : E → ℂ) (σ k) := by
    intro e c σ
    rw [evA_apply, hτ c]
    exact sum_fibre_eq σ _
  -- the Gram identity
  have key : ∀ b : modAlg S p,
      φB S p δ * b = ∑ i, φB S p ((adjugate G *ᵥ β b) i) * L i := by
    intro b
    apply Subtype.ext
    funext e
    obtain ⟨σ, k₀, hk₀⟩ := hpt e
    let N : Matrix (Fin d) (Fin d) ℂ := Matrix.of fun i k => (L i : E → ℂ) (σ k)
    let β' : Fin d → ℂ := fun k => (b : E → ℂ) (σ k)
    have hG : G.map (evA (p := p) e) = N * Nᵀ := by
      ext i j
      simp only [Matrix.map_apply, G, Matrix.of_apply, Matrix.mul_apply, Matrix.transpose_apply, N]
      rw [hev_tr e _ σ]
      simp [Subalgebra.coe_mul]
    have hβ : (evA (p := p) e) ∘ β b = N *ᵥ β' := by
      funext j
      simp only [Function.comp_apply, β, Matrix.mulVec, dotProduct, N, β', Matrix.of_apply]
      rw [hev_tr e _ σ]
      refine Finset.sum_congr rfl fun k _ => ?_
      simp [Subalgebra.coe_mul, mul_comm]
    have hdet : evA (p := p) e δ = (N * Nᵀ).det := by
      rw [← hG, RingHom.map_det]; rfl
    have hadj : ∀ i, evA (p := p) e ((adjugate G *ᵥ β b) i) = (adjugate (N * Nᵀ) *ᵥ (N *ᵥ β')) i := by
      intro i
      rw [RingHom.map_mulVec (evA (p := p) e), ← hβ, ← hG]
      have hm := RingHom.map_adjugate (evA (p := p) e) G
      simp only [RingHom.mapMatrix_apply] at hm
      rw [hm]
    -- evaluate both sides
    have hL' : ∀ i, (L i : E → ℂ) e = N i k₀ := fun i => by simp [N, hk₀]
    have hb' : (b : E → ℂ) e = β' k₀ := by simp [β', hk₀]
    have lhs : ((φB S p δ * b : modAlg S p) : E → ℂ) e = (N * Nᵀ).det * β' k₀ := by
      rw [Subalgebra.coe_mul, Pi.mul_apply, ← evA_apply, hdet, hb']
    have rhs : ((∑ i, φB S p ((adjugate G *ᵥ β b) i) * L i : modAlg S p) : E → ℂ) e =
        ∑ i, (adjugate (N * Nᵀ) *ᵥ (N *ᵥ β')) i * N i k₀ := by
      rw [show ((∑ i, φB S p ((adjugate G *ᵥ β b) i) * L i : modAlg S p) : E → ℂ) =
          ∑ i, ((φB S p ((adjugate G *ᵥ β b) i) * L i : modAlg S p) : E → ℂ) from
          map_sum (modAlg S p).val _ _, Finset.sum_apply]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Subalgebra.coe_mul, Pi.mul_apply, ← evA_apply, hadj, hL']
    rw [lhs, rhs]
    have h1 : ∑ i, (adjugate (N * Nᵀ) *ᵥ (N *ᵥ β')) i * N i k₀ =
        (Nᵀ *ᵥ (adjugate (N * Nᵀ) *ᵥ (N *ᵥ β'))) k₀ := by
      simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply]
      exact Finset.sum_congr rfl fun i _ => mul_comm _ _
    rw [h1, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, adj_identity, Matrix.smul_mulVec,
      Matrix.one_mulVec, Pi.smul_apply, smul_eq_mul]
  -- `δ` is a rational function not vanishing at `p e₀`
  obtain ⟨⟨a, ⟨_, n, rfl⟩⟩, hδa⟩ := IsLocalization.mk'_surjective (Submonoid.powers (gS S)) δ
  have hδval : ∀ e, ((φB S p δ : modAlg S p) : E → ℂ) e = a.eval (p e : ℂ) / (gS S).eval (p e : ℂ) ^ n := by
    intro e
    rw [← hδa]
    exact φB_mk' a n e
  have hδ₀ : ((φB S p δ : modAlg S p) : E → ℂ) e₀ = 1 := by
    have hN : (Matrix.of fun i k => (L i : E → ℂ) (σ₀ k) : Matrix (Fin d) (Fin d) ℂ) = 1 := by
      ext i k
      simp only [Matrix.of_apply, Matrix.one_apply]
      split_ifs with hik
      · subst hik; exact hL1 i
      · refine hL0 i _ (σ₀ k).2 fun h => hik ?_
        exact (σ₀.injective (Subtype.ext h)).symm
    have h1 : evA (p := p) e₀ δ = 1 := by
      rw [show evA (p := p) e₀ δ = (G.map (evA (p := p) e₀)).det by rw [RingHom.map_det]; rfl]
      have : G.map (evA (p := p) e₀) = (Matrix.of fun i k => (L i : E → ℂ) (σ₀ k)) *
          (Matrix.of fun i k => (L i : E → ℂ) (σ₀ k))ᵀ := by
        ext i j
        simp only [Matrix.map_apply, G, Matrix.of_apply, Matrix.mul_apply, Matrix.transpose_apply]
        rw [hev_tr e₀ _ σ₀]
        simp [Subalgebra.coe_mul]
      rw [this, hN, Matrix.transpose_one, Matrix.one_mul, Matrix.det_one]
    exact h1
  have ha0 : a ≠ 0 := by
    intro ha
    have := hδval e₀
    rw [hδ₀, ha, eval_zero, zero_div] at this
    exact one_ne_zero this
  -- injectivity of multiplication by `δ`
  have hinj : ∀ b : modAlg S p, φB S p δ * b = 0 → b = 0 := by
    intro b hb0
    apply Subtype.ext
    funext e
    by_contra hbe
    have hbc : Continuous (b : E → ℂ) := continuous_of_isHoloCov hp b.2.1
    have hW : IsOpen {y : E | (b : E → ℂ) y ≠ 0} := isOpen_ne_fun hbc continuous_const
    have hpW : IsOpen ((fun y : E => (p y : ℂ)) '' {y : E | (b : E → ℂ) y ≠ 0}) := by
      rw [show (fun y : E => (p y : ℂ)) '' {y : E | (b : E → ℂ) y ≠ 0} =
          Subtype.val '' (p '' {y : E | (b : E → ℂ) y ≠ 0}) by rw [image_image]]
      exact (isOpen_compl_finset S).isOpenMap_subtype_val _ (hp.isOpenMap _ hW)
    have hroots : (a.rootSet ℂ).Countable := (a.rootSet_finite ℂ).countable
    obtain ⟨_, ⟨y, hy, rfl⟩, hyz⟩ := (hroots.dense_compl ℂ).inter_open_nonempty _ hpW ⟨_, e, hbe, rfl⟩
    have hy0 := congrArg (fun c : modAlg S p => (c : E → ℂ) y) hb0
    simp only [Subalgebra.coe_mul, Pi.mul_apply, ZeroMemClass.coe_zero, Pi.zero_apply] at hy0
    rw [hδval y] at hy0
    have hane : a.eval (p y : ℂ) ≠ 0 := fun h0 => hyz ((mem_rootSet_of_ne ha0).2 (by simpa using h0))
    have hgne : (gS S).eval (p y : ℂ) ^ n ≠ 0 := pow_ne_zero _ (eval_gS_ne_zero (p y).2)
    exact hy (mul_eq_zero.1 hy0 |>.resolve_left (div_ne_zero hane hgne))
  -- finiteness
  let P : Submodule (AS S) (modAlg S p) := Submodule.span (AS S) (Set.range L)
  have : IsNoetherian (AS S) P := isNoetherian_of_fg_of_noetherian P (Submodule.fg_span (Set.finite_range L))
  let μ : modAlg S p →ₗ[AS S] P :=
    { toFun := fun b => ⟨φB S p δ * b, by
        rw [key b]
        refine Submodule.sum_mem _ fun i _ => ?_
        exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)⟩
      map_add' := fun x y => Subtype.ext (mul_add _ _ _)
      map_smul' := fun c x => Subtype.ext (by
        change φB S p δ * (φB S p c * x) = φB S p c * (φB S p δ * x)
        ring) }
  refine Module.Finite.of_injective μ fun x y hxy => ?_
  have h := congrArg Subtype.val hxy
  change φB S p δ * x = φB S p δ * y at h
  have := hinj (x - y) (by rw [mul_sub, h, sub_self])
  exact sub_eq_zero.1 this

end Artin

end StableAdams.EtaleHomotopyType
