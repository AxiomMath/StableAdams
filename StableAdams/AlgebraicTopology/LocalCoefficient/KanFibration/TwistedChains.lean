module

public import StableAdams.AlgebraicTopology.LocalCoefficient.KanFibration.Transport
import Mathlib.Tactic.Basify
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar
import StableAdams.AlgebraicTopology.GammaSpace.FinitePointedSet.Basic
import Std.Internal.Order.Automation
import Std.Tactic.BVDecide.Normalize.Prop
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Normalized twisted chains of a Kan fibration

For a Kan fibration `p : X ⟶ Y`, a commutative ring `R` and `b : ℕ`,
`twistedChains p R b : ChainComplex (ModuleCat R) ℕ` is in degree `a`
`⨁_{σ ∈ Y_a^nd} H_b(p⁻¹(σ(0)); R)` with differential

`d(σ ⊗ h) = ∑ⱼ (-1)ʲ [δⱼ σ] ⊗ cⱼ(h)`,

where `[τ] ⊗ -` is the summand inclusion when `τ` is nondegenerate and `0` otherwise
(normalization), `c₀` is the transport along the edge `σ|[0,1]` (`faceCoef_zero`) and `cⱼ`,
`j > 0`, is the identity at the initial vertex `σ(0) = (δⱼ σ)(0)` (`faceCoef_succ`).

The coefficient of the `f`-face is always the transport inside `σ` from the vertex `0` to the
vertex `f(0)`; `d² = 0` follows from the cancellation of transports, the simplicial identities,
and the vanishing of the alternating face sum on a degenerate simplex (`sum_pullAt_degenerate`).
-/

open CategoryTheory Limits Simplicial HomotopicalAlgebra Opposite

universe u

namespace StableAdams.ArithmeticFractureSquare

namespace SimplicialModel

open SSet SSet.modelCategoryQuillen StableAdams.GammaSpaceHomotopyTheory.KanQuillen

/-! ### A combinatorial identity -/

/-- The alternating double sum over the composites of two face maps vanishes. -/
lemma alternating_double_sum {M : Type*} [AddCommGroup M] {n : ℕ}
    (F : (⦋n⦌ ⟶ ⦋n + 2⦌) → M) :
    ∑ i : Fin (n + 3), ∑ j : Fin (n + 2),
      ((-1 : ℤ) ^ (i : ℕ) * (-1) ^ (j : ℕ)) • F (SimplexCategory.δ j ≫ SimplexCategory.δ i) = 0 := by
  rw [← Finset.sum_product']
  let P := Fin (n + 3) × Fin (n + 2)
  let S : Finset P := Finset.univ.filter fun ij : P => (ij.1 : ℕ) ≤ (ij.2 : ℕ)
  rw [Finset.univ_product_univ, ← Finset.sum_add_sum_compl S, ← eq_neg_iff_add_eq_zero,
    ← Finset.sum_neg_distrib]
  let φ : ∀ ij : P, ij ∈ S → P := fun ij hij =>
    (ij.2.succ, Fin.castLT ij.1 (lt_of_le_of_lt (Finset.mem_filter.mp hij).2 ij.2.is_lt))
  apply Finset.sum_bij φ
  · intro ij hij
    simp only [S, φ, Finset.compl_filter, Finset.mem_filter, Finset.mem_univ, true_and,
      Fin.val_succ, Fin.val_castLT, not_le] at hij ⊢
    omega
  · rintro ⟨i, j⟩ hij ⟨i', j'⟩ hij' h
    dsimp only [φ] at h
    rw [Prod.mk.injEq, Fin.succ_inj] at h
    obtain ⟨h1, h2⟩ := h
    have h3 := congrArg Fin.val h2
    simp only [Fin.val_castLT] at h3
    exact Prod.ext (Fin.ext h3) h1
  · rintro ⟨i', j'⟩ hij'
    simp only [S, Finset.compl_filter, Finset.mem_filter, Finset.mem_univ, true_and,
      not_le] at hij'
    have hi' : i' ≠ 0 := by
      rintro rfl
      simp at hij'
    refine ⟨(Fin.castSucc j', i'.pred hi'), ?_, ?_⟩
    · simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, Fin.val_castSucc,
        Fin.val_pred]
      omega
    · simp only [φ, Fin.succ_pred, Fin.castLT_castSucc]
  · rintro ⟨i, j⟩ hij
    have hij' : (i : ℕ) ≤ j := (Finset.mem_filter.mp hij).2
    have hi : (i : ℕ) < n + 2 := lt_of_le_of_lt hij' j.is_lt
    have hle : Fin.castLT i hi ≤ j := by
      rw [Fin.le_iff_val_le_val]; exact hij'
    have e : SimplexCategory.δ j ≫ SimplexCategory.δ i =
        SimplexCategory.δ (Fin.castLT i hi) ≫ SimplexCategory.δ j.succ := by
      rw [SimplexCategory.δ_comp_δ hle, Fin.castSucc_castLT]
    simp only [φ, Fin.val_succ, Fin.val_castLT]
    rw [e, ← neg_smul, pow_succ]
    congr 1
    ring

variable (R : Type u) [CommRing R] (b : ℕ)

/-! ### The modules of twisted chains -/

section Chains

variable {X Y : SSet.{u}} (p : X ⟶ Y) [Fibration p]

/-- The coefficient module `H_b(p⁻¹(σ(0)); R)` of a simplex `σ`. -/
noncomputable abbrev Coef {a : ℕ} (σ : Y _⦋a⦌) : ModuleCat.{u} R :=
  NH R b (fibre p (vertex0 σ) : SSet.{u})

open Classical in
/-- The twisted chains in degree `a`: `⨁_{σ ∈ Y_a^nd} H_b(p⁻¹(σ(0)); R)`. -/
noncomputable abbrev TwC (a : ℕ) : Type u :=
  DirectSum (Y.nonDegenerate a) fun σ => Coef R b p σ.1

open Classical in
/-- `[τ] ⊗ -`: the summand inclusion for a nondegenerate `τ`, zero for a degenerate one. -/
noncomputable def gen {a : ℕ} (τ : Y _⦋a⦌) : Coef R b p τ →ₗ[R] TwC R b p a :=
  if hτ : τ ∈ Y.nonDegenerate a then
    DirectSum.lof R (Y.nonDegenerate a) (fun σ => Coef R b p σ.1) ⟨τ, hτ⟩
  else 0

omit [Fibration p] in
open Classical in
lemma gen_of_mem {a : ℕ} (τ : Y _⦋a⦌) (hτ : τ ∈ Y.nonDegenerate a) :
    gen R b p τ = DirectSum.lof R (Y.nonDegenerate a) (fun σ => Coef R b p σ.1) ⟨τ, hτ⟩ :=
  dite_eq_left hτ

omit [Fibration p] in
lemma gen_of_notMem {a : ℕ} (τ : Y _⦋a⦌) (hτ : τ ∉ Y.nonDegenerate a) : gen R b p τ = 0 :=
  dite_eq_right hτ

lemma vertex0_map {m a : ℕ} (σ : Y _⦋a⦌) (f : ⦋m⦌ ⟶ ⦋a⦌) :
    (charMap σ).app _ ((SSet.stdSimplex.map f).app _ (v0 m)) = vertex0 (Y.map f.op σ) :=
  (charMap_map_app σ f (v0 m)).symm

/-- The `f`-face of `σ` with coefficient: `h ↦ [f^*σ] ⊗ T_σ(j, f(0)) h`, for `h` in the fibre over
the vertex `y = σ̂(j)`. -/
noncomputable def pullAt {a m : ℕ} (σ : Y _⦋a⦌) (j : (Δ[a] : SSet.{u}) _⦋0⦌) (y : Y _⦋0⦌)
    (hy : (charMap σ).app _ j = y) (f : ⦋m⦌ ⟶ ⦋a⦌) :
    NH R b (fibre p y : SSet.{u}) →ₗ[R] TwC R b p m :=
  gen R b p (Y.map f.op σ) ∘ₗ
    (simplexTransport R b p σ j ((SSet.stdSimplex.map f).app _ (v0 m)) y _ hy
      (vertex0_map σ f)).hom.hom

lemma pullAt_apply {a m : ℕ} (σ : Y _⦋a⦌) (j : (Δ[a] : SSet.{u}) _⦋0⦌) (y : Y _⦋0⦌)
    (hy : (charMap σ).app _ j = y) (f : ⦋m⦌ ⟶ ⦋a⦌) (h : NH R b (fibre p y : SSet.{u})) :
    pullAt R b p σ j y hy f h = gen R b p (Y.map f.op σ)
      ((simplexTransport R b p σ j ((SSet.stdSimplex.map f).app _ (v0 m)) y _ hy
        (vertex0_map σ f)).hom.hom h) := rfl

/-- `gen` composed with a transport only depends on the simplex up to equality. -/
lemma gen_transport_congr {a m : ℕ} (σ : Y _⦋a⦌) (j k : (Δ[a] : SSet.{u}) _⦋0⦌) (y : Y _⦋0⦌)
    (hy : (charMap σ).app _ j = y) (τ τ' : Y _⦋m⦌) (hτ : τ = τ')
    (hk : (charMap σ).app _ k = vertex0 τ) (hk' : (charMap σ).app _ k = vertex0 τ')
    (h : NH R b (fibre p y : SSet.{u})) :
    gen R b p τ ((simplexTransport R b p σ j k y _ hy hk).hom.hom h) =
      gen R b p τ' ((simplexTransport R b p σ j k y _ hy hk').hom.hom h) := by
  subst hτ; rfl

lemma pullAt_congr {a m : ℕ} (σ : Y _⦋a⦌) (j : (Δ[a] : SSet.{u}) _⦋0⦌) (y : Y _⦋0⦌)
    (hy : (charMap σ).app _ j = y) {f f' : ⦋m⦌ ⟶ ⦋a⦌} (hf : f = f') :
    pullAt R b p σ j y hy f = pullAt R b p σ j y hy f' := by
  subst hf; rfl

/-- **Faces of faces**: `pullAt` along `g` from `f^*σ`, after the transport `T_σ(j, f(i))`, is
`pullAt` along `g ≫ f` from `σ`. -/
lemma pullAt_transport {a m k : ℕ} (σ : Y _⦋a⦌) (j : (Δ[a] : SSet.{u}) _⦋0⦌) (y : Y _⦋0⦌)
    (hy : (charMap σ).app _ j = y) (f : ⦋m⦌ ⟶ ⦋a⦌) (i : (Δ[m] : SSet.{u}) _⦋0⦌) (y' : Y _⦋0⦌)
    (hi : (charMap (Y.map f.op σ)).app _ i = y') (g : ⦋k⦌ ⟶ ⦋m⦌)
    (h : NH R b (fibre p y : SSet.{u})) :
    pullAt R b p (Y.map f.op σ) i y' hi g
        ((simplexTransport R b p σ j ((SSet.stdSimplex.map f).app _ i) y y' hy
          ((charMap_map_app σ f i).symm.trans hi)).hom.hom h) =
      pullAt R b p σ j y hy (g ≫ f) h := by
  rw [pullAt_apply, pullAt_apply, ← ModuleCat.comp_apply, ← Iso.trans_hom,
    simplexTransport_pull, simplexTransport_trans]
  refine gen_transport_congr R b p σ j _ y hy _ _ ?_ _ _ h
  rw [op_comp, Functor.map_comp_apply]

/-- `pullAt` along a non-injective map vanishes (the face is degenerate). -/
lemma pullAt_eq_zero_of_not_injective {a m : ℕ} (σ : Y _⦋a⦌) (j : (Δ[a] : SSet.{u}) _⦋0⦌)
    (y : Y _⦋0⦌) (hy : (charMap σ).app _ j = y) (f : ⦋m⦌ ⟶ ⦋a⦌)
    (hf : ¬ Function.Injective f.toOrderHom) : pullAt R b p σ j y hy f = 0 := by
  rw [pullAt, gen_of_notMem, LinearMap.zero_comp]
  rw [← mem_degenerate_iff_notMem_nonDegenerate]
  obtain _ | m := m
  · exact (hf fun x y _ => Subsingleton.elim x y).elim
  · obtain ⟨i, θ, rfl⟩ := SimplexCategory.eq_σ_comp_of_not_injective f hf
    rw [op_comp, Functor.map_comp_apply]
    exact Y.σ_mem_degenerate i _

lemma not_injective_δ_comp_σ {n : ℕ} (k : Fin (n + 1)) (i : Fin (n + 2))
    (h₁ : i ≠ k.castSucc) (h₂ : i ≠ k.succ) :
    ¬ Function.Injective (SimplexCategory.δ i ≫ SimplexCategory.σ k).toOrderHom := by
  intro hinj
  obtain ⟨x, hx⟩ := Fin.exists_succAbove_eq (Ne.symm h₁)
  obtain ⟨z, hz⟩ := Fin.exists_succAbove_eq (Ne.symm h₂)
  have hxz : x ≠ z := by
    rintro rfl
    rw [hx] at hz
    exact Fin.castSucc_lt_succ.ne hz
  apply hxz
  apply hinj
  change k.predAbove (i.succAbove x) = k.predAbove (i.succAbove z)
  rw [hx, hz, Fin.predAbove_castSucc_self, Fin.predAbove_succ_self]

/-- **The alternating face sum of a degenerate simplex vanishes** in the normalized twisted
chains. -/
lemma sum_pullAt_degenerate {n : ℕ} (τ : Y _⦋n + 1⦌) (hτ : τ ∈ Y.degenerate (n + 1))
    (j : (Δ[n + 1] : SSet.{u}) _⦋0⦌) (y : Y _⦋0⦌) (hy : (charMap τ).app _ j = y)
    (h : NH R b (fibre p y : SSet.{u})) :
    ∑ i : Fin (n + 2), (-1 : ℤ) ^ (i : ℕ) • pullAt R b p τ j y hy (SimplexCategory.δ i) h = 0 := by
  rw [degenerate_eq_iUnion_range_σ, Set.mem_iUnion] at hτ
  obtain ⟨k, ρ, rfl⟩ := hτ
  have hy₀ : (charMap ρ).app _ ((SSet.stdSimplex.map (SimplexCategory.σ k)).app _ j) = y :=
    (charMap_map_app ρ (SimplexCategory.σ k) j).symm.trans hy
  have key : ∀ i : Fin (n + 2), pullAt R b p (Y.σ k ρ) j y hy (SimplexCategory.δ i) h =
      pullAt R b p ρ _ y hy₀ (SimplexCategory.δ i ≫ SimplexCategory.σ k) h := by
    intro i
    have := pullAt_transport R b p ρ _ y hy₀ (SimplexCategory.σ k) j y hy (SimplexCategory.δ i) h
    rw [simplexTransport_refl, fibreCongr_rfl, Iso.refl_hom] at this
    exact this
  simp_rw [key]
  rw [Fintype.sum_eq_add k.castSucc k.succ (Fin.castSucc_lt_succ).ne]
  · rw [pullAt_congr R b p ρ _ y hy₀ SimplexCategory.δ_comp_σ_self,
      pullAt_congr R b p ρ _ y hy₀ SimplexCategory.δ_comp_σ_succ, Fin.val_castSucc, Fin.val_succ,
      pow_succ, mul_neg_one, neg_smul, add_neg_cancel]
  · rintro i ⟨h₁, h₂⟩
    rw [pullAt_eq_zero_of_not_injective R b p ρ _ y hy₀ _ (not_injective_δ_comp_σ k i h₁ h₂),
      LinearMap.zero_apply, smul_zero]

/-! ### The differential -/

open Classical in
/-- The twisted differential `d(σ ⊗ h) = ∑ⱼ (-1)ʲ [δⱼ σ] ⊗ cⱼ(h)`. -/
noncomputable def twistedD (n : ℕ) : TwC R b p (n + 1) →ₗ[R] TwC R b p n :=
  DirectSum.toModule R (Y.nonDegenerate (n + 1)) _ fun σ =>
    ∑ i : Fin (n + 2), (-1 : ℤ) ^ (i : ℕ) •
      pullAt R b p σ.1 (v0 (n + 1)) (vertex0 σ.1) rfl (SimplexCategory.δ i)

open Classical in
lemma twistedD_lof (n : ℕ) (σ : Y.nonDegenerate (n + 1)) (h : Coef R b p σ.1) :
    twistedD R b p n (DirectSum.lof R (Y.nonDegenerate (n + 1)) (fun σ => Coef R b p σ.1) σ h) =
      ∑ i : Fin (n + 2), (-1 : ℤ) ^ (i : ℕ) •
        pullAt R b p σ.1 (v0 (n + 1)) (vertex0 σ.1) rfl (SimplexCategory.δ i) h := by
  rw [twistedD, DirectSum.toModule_lof, LinearMap.sum_apply]
  rfl

/-- **The differential on a face**: for every `σ`, `j` and `f`,
`d([f^*σ] ⊗ T(h)) = ∑ᵢ (-1)ⁱ [(δᵢ ≫ f)^*σ] ⊗ T(h)`, including when `f^*σ` is degenerate. -/
lemma twistedD_pullAt {a n : ℕ} (σ : Y _⦋a⦌) (j : (Δ[a] : SSet.{u}) _⦋0⦌) (y : Y _⦋0⦌)
    (hy : (charMap σ).app _ j = y) (f : ⦋n + 1⦌ ⟶ ⦋a⦌) (h : NH R b (fibre p y : SSet.{u})) :
    twistedD R b p n (pullAt R b p σ j y hy f h) =
      ∑ i : Fin (n + 2), (-1 : ℤ) ^ (i : ℕ) • pullAt R b p σ j y hy (SimplexCategory.δ i ≫ f) h := by
  have key : ∀ i : Fin (n + 2), pullAt R b p σ j y hy (SimplexCategory.δ i ≫ f) h =
      pullAt R b p (Y.map f.op σ) (v0 (n + 1)) _ rfl (SimplexCategory.δ i)
        ((simplexTransport R b p σ j ((SSet.stdSimplex.map f).app _ (v0 (n + 1))) y _ hy
          (vertex0_map σ f)).hom.hom h) := fun i =>
    (pullAt_transport R b p σ j y hy f (v0 (n + 1)) _ rfl (SimplexCategory.δ i) h).symm
  simp_rw [key]
  by_cases hnd : Y.map f.op σ ∈ Y.nonDegenerate (n + 1)
  · rw [pullAt_apply, gen_of_mem R b p _ hnd]
    exact twistedD_lof R b p n ⟨_, hnd⟩ _
  · rw [pullAt_apply, gen_of_notMem R b p _ hnd, LinearMap.zero_apply, map_zero]
    exact (sum_pullAt_degenerate R b p _
      ((mem_degenerate_iff_notMem_nonDegenerate _ _).2 hnd) _ _ rfl _).symm

open Classical in
/-- **`d² = 0`** for the normalized twisted chains. -/
theorem twistedD_comp_twistedD (n : ℕ) :
    twistedD R b p n ∘ₗ twistedD R b p (n + 1) = 0 := by
  refine DirectSum.linearMap_ext R fun σ => LinearMap.ext fun h => ?_
  rw [LinearMap.comp_apply, LinearMap.comp_apply, twistedD_lof, map_sum]
  simp_rw [map_zsmul, twistedD_pullAt, Finset.smul_sum, smul_smul]
  exact alternating_double_sum fun f =>
    pullAt R b p σ.1 (v0 (n + 2)) (vertex0 σ.1) rfl f h

/-- **The normalized twisted chains** `C_a(Y; H_b(p; R)) = ⨁_{σ ∈ Y_a^nd} H_b(p⁻¹(σ(0)); R)`. -/
noncomputable def twistedChains : ChainComplex (ModuleCat.{u} R) ℕ :=
  ChainComplex.of (fun a => ModuleCat.of R (TwC R b p a))
    (fun n => ModuleCat.ofHom (twistedD R b p n))
    (fun n => by
      ext1
      exact twistedD_comp_twistedD R b p n)

lemma twistedChains_d (n : ℕ) :
    (twistedChains R b p).d (n + 1) n = ModuleCat.ofHom (twistedD R b p n) := by
  simp [twistedChains]

/-! ### The coefficients of the faces -/

/-- The coefficient `cᵢ : H_b(p⁻¹(σ(0))) ≅ H_b(p⁻¹((δᵢ σ)(0)))` of the face `i`: the transport inside
`σ` from the vertex `0` to the vertex `δᵢ(0)`. -/
noncomputable abbrev faceCoef {n : ℕ} (σ : Y _⦋n + 1⦌) (i : Fin (n + 2)) :
    Coef R b p σ ≅ Coef R b p (Y.δ i σ) :=
  simplexTransport R b p σ (v0 (n + 1)) ((SSet.stdSimplex.map (SimplexCategory.δ i)).app _ (v0 n))
    _ _ rfl (vertex0_map σ (SimplexCategory.δ i))

open Classical in
/-- **The explicit differential**: `d(σ ⊗ h) = ∑ᵢ (-1)ⁱ [δᵢ σ] ⊗ cᵢ(h)`. -/
lemma twistedD_lof_eq (n : ℕ) (σ : Y.nonDegenerate (n + 1)) (h : Coef R b p σ.1) :
    twistedD R b p n (DirectSum.lof R (Y.nonDegenerate (n + 1)) (fun σ => Coef R b p σ.1) σ h) =
      ∑ i : Fin (n + 2), (-1 : ℤ) ^ (i : ℕ) • gen R b p (Y.δ i σ.1) ((faceCoef R b p σ.1 i).hom h) :=
  twistedD_lof R b p n σ h

lemma map_δ_succ_v0 {n : ℕ} (i : Fin (n + 1)) :
    (SSet.stdSimplex.map (SimplexCategory.δ i.succ)).app _ (v0 n) = (v0 (n + 1) : (Δ[n + 1] : SSet.{u}) _⦋0⦌) :=
  (map_vtxAt (SimplexCategory.δ i.succ) 0).trans (congrArg vtxAt (Fin.succ_succAbove_zero i))

/-- `vertex0 σ = vertex0 (δᵢ σ)` for `i > 0`. -/
lemma vertex0_δ_succ {n : ℕ} (σ : Y _⦋n + 1⦌) (i : Fin (n + 1)) :
    vertex0 σ = vertex0 (Y.δ i.succ σ) :=
  (congrArg (fun t => (charMap σ).app _ t) (map_δ_succ_v0 i).symm).trans
    (vertex0_map σ (SimplexCategory.δ i.succ))

/-- **The faces `i > 0`**: the coefficient is the identity at the initial vertex
`σ(0) = (δᵢ σ)(0)`. -/
lemma faceCoef_succ {n : ℕ} (σ : Y _⦋n + 1⦌) (i : Fin (n + 1)) :
    faceCoef R b p σ i.succ = fibreCongr R b p (vertex0_δ_succ σ i) := by
  exact (simplexTransport_congr R b p σ _ _ _ _ _ _ rfl (map_δ_succ_v0 i) rfl
    ((congrArg (fun t => (charMap σ).app _ t) (map_δ_succ_v0 i)).symm.trans
      (vertex0_map σ (SimplexCategory.δ i.succ)))).trans (simplexTransport_refl R b p σ _ _ _ _ _)

/-- The edge `σ|[0,1]` of a simplex of dimension `≥ 1`. -/
noncomputable abbrev edge01 {n : ℕ} (σ : Y _⦋n + 1⦌) : Y _⦋1⦌ :=
  Y.map (SimplexCategory.mkOfLe (0 : Fin (n + 2)) 1 (Fin.zero_le _)).op σ

lemma map_edge01_zero {n : ℕ} :
    (SSet.stdSimplex.map (SimplexCategory.mkOfLe (0 : Fin (n + 2)) 1 (Fin.zero_le _))).app _
      (vtxAt 0) = (v0 (n + 1) : (Δ[n + 1] : SSet.{u}) _⦋0⦌) := rfl

lemma map_edge01_one {n : ℕ} :
    (SSet.stdSimplex.map (SimplexCategory.mkOfLe (0 : Fin (n + 2)) 1 (Fin.zero_le _))).app _
      (vtxAt 1) = ((SSet.stdSimplex.map (SimplexCategory.δ 0)).app _ (v0 n) :
        (Δ[n + 1] : SSet.{u}) _⦋0⦌) := by
  rw [map_vtxAt]
  exact (congrArg vtxAt (by rfl)).trans (map_vtxAt (SimplexCategory.δ 0) 0).symm

lemma δ_one_edge01 {n : ℕ} (σ : Y _⦋n + 1⦌) : Y.δ 1 (edge01 σ) = vertex0 σ := by
  rw [← charMap_app_vtxAt_one, charMap_map_app, map_edge01_zero]

lemma δ_zero_edge01 {n : ℕ} (σ : Y _⦋n + 1⦌) : Y.δ 0 (edge01 σ) = vertex0 (Y.δ 0 σ) := by
  rw [← charMap_app_vtxAt_zero, charMap_map_app, map_edge01_one]
  exact vertex0_map σ (SimplexCategory.δ 0)

/-- **The face `0`**: the coefficient is the transport along the edge `σ|[0,1]`. -/
lemma faceCoef_zero {n : ℕ} (σ : Y _⦋n + 1⦌) :
    faceCoef R b p σ 0 =
      edgeTransport' R b p (edge01 σ) _ _ (δ_one_edge01 σ) (δ_zero_edge01 σ) := by
  rw [edgeTransport'_face, faceCoef]
  exact simplexTransport_congr R b p σ _ _ _ _ _ _ map_edge01_zero.symm map_edge01_one.symm _ _

end Chains

end SimplicialModel

end StableAdams.ArithmeticFractureSquare
