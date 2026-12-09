module

public import StableAdams.AlgebraicTopology.SerreSpectralSequence.SecondPage.Naturality
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.ReduceModChar
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Injectivity on `E²_{0,b}` through a trivialization of the target local system

Let `φ : X ⟶ X'` be a map of Kan fibrations `p : X ⟶ Y`, `p' : X' ⟶ Y'` over `g : Y ⟶ Y'`.
`E²_{0,b}(p) = H_0(Y; H_b(p))` is the cokernel of the twisted differential
`⨁_{e ∈ Y_1^{nd}} H_b(p⁻¹(e(0))) ⟶ ⨁_{y ∈ Y_0} H_b(p⁻¹ y)`.

* **`injective_hcMap_twisted_zero`**: suppose that the target local system is trivialized on edges
  by maps `θ_τ : H_b(p'⁻¹ τ) ⟶ M` (`c₀ ≫ θ_{δ₀ e} = c₁ ≫ θ_{δ₁ e}` for the face coefficients), that
  every vertex of `Y` is joined to `y₀` by an edge, and that `φ_* ≫ θ_{g y₀}` is injective on the
  fibre over `y₀`. Then `H_0(Y; H_b(p)) ⟶ H_0(Y'; H_b(p'))` is injective.
* **`injective_Emap_one_zero`**: the same statement for the map of second pages
  `E²_{0,b}(p) ⟶ E²_{0,b}(p')` of the base filtrations (`secondPageEquiv_naturality`).
-/

open CategoryTheory Limits Simplicial Opposite HomotopicalAlgebra

universe u

noncomputable section

namespace StableAdams.ArithmeticFractureSquare.BKCompleteness.ProConvergence

open SSet SSet.modelCategoryQuillen StableAdams.GammaSpaceHomotopyTheory.KanQuillen StableAdams.ArithmeticFractureSquare.SimplicialModel
 StableAdams.ArithmeticFractureSquare.SimplicialFiltration StableAdams.ArithmeticFractureSquare.FilteredSpectral

variable (R : Type u) [CommRing R] (b : ℕ) {X Y X' Y' : SSet.{u}} (p : X ⟶ Y) [Fibration p]
  (p' : X' ⟶ Y') [Fibration p'] (φ : X ⟶ X') (g : Y ⟶ Y') (w : φ ≫ p' = p ≫ g)

lemma mem_nonDegenerate_one_of_ne (e : Y _⦋1⦌) (h : Y.δ 1 e ≠ Y.δ 0 e) :
    e ∈ Y.nonDegenerate 1 := by
  rw [mem_nonDegenerate_iff_notMem_degenerate, degenerate_eq_iUnion_range_σ]
  rintro ⟨_, ⟨i, rfl⟩, ⟨x, rfl⟩⟩
  fin_cases i
  exact h ((δ_comp_σ_succ_apply 0 x).trans (δ_comp_σ_self_apply 0 x).symm)

open Classical in
/-- The functional `⨁_τ H_b(p'⁻¹ τ) ⟶ M` of a trivialization. -/
def thetaFun (M : ModuleCat.{u} R) (θ : ∀ τ : Y' _⦋0⦌, Coef R b p' τ ⟶ M) :
    TwC R b p' 0 →ₗ[R] M :=
  DirectSum.toModule R (Y'.nonDegenerate 0) M fun τ => (θ τ.1).hom

omit [Fibration p'] in
lemma thetaFun_gen (M : ModuleCat.{u} R) (θ : ∀ τ : Y' _⦋0⦌, Coef R b p' τ ⟶ M)
    (τ : Y' _⦋0⦌) (k : Coef R b p' τ) : thetaFun R b p' M θ (gen R b p' τ k) = (θ τ).hom k := by
  classical
  have hτ : τ ∈ Y'.nonDegenerate 0 := by simp
  rw [gen_of_mem R b p' τ hτ, thetaFun, DirectSum.toModule_lof]

lemma thetaFun_twistedD (M : ModuleCat.{u} R) (θ : ∀ τ : Y' _⦋0⦌, Coef R b p' τ ⟶ M)
    (hθ : ∀ σ : Y' _⦋1⦌, (faceCoef R b p' σ 0).hom ≫ θ (Y'.δ 0 σ) =
      (faceCoef R b p' σ 1).hom ≫ θ (Y'.δ 1 σ)) (c : TwC R b p' 1) :
    thetaFun R b p' M θ (twistedD R b p' 0 c) = 0 := by
  classical
  induction c using DirectSum.induction_on with
  | zero => rw [map_zero, map_zero]
  | add x y hx hy => rw [map_add, map_add, hx, hy, add_zero]
  | of σ h =>
    rw [← DirectSum.lof_eq_of R, twistedD_lof_eq, map_sum, Fin.sum_univ_two]
    simp only [map_zsmul, thetaFun_gen]
    have := congrArg (fun f => f.hom h) (hθ σ.1)
    simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at this
    simp only [Fin.val_zero, pow_zero, one_smul, Fin.val_one, pow_one, neg_smul, this,
      add_neg_cancel]

include w in
/-- **Injectivity of `H_0` of twisted chains** through a trivialization of the target. -/
theorem injective_hcMap_twisted_zero (M : ModuleCat.{u} R)
    (θ : ∀ τ : Y' _⦋0⦌, Coef R b p' τ ⟶ M)
    (hθ : ∀ σ : Y' _⦋1⦌, (faceCoef R b p' σ 0).hom ≫ θ (Y'.δ 0 σ) =
      (faceCoef R b p' σ 1).hom ≫ θ (Y'.δ 1 σ))
    (y₀ : Y _⦋0⦌) (hconn : ∀ y : Y _⦋0⦌, y ≠ y₀ → ∃ e : Y _⦋1⦌, Y.δ 1 e = y₀ ∧ Y.δ 0 e = y)
    (hinj : Function.Injective (coefMap R b p p' φ g w y₀ ≫ θ (g.app _ y₀)).hom) :
    Function.Injective (hcMap (twistedChainsMap R b p p' φ g w) 0) := by
  classical
  -- `Ψ = Θ ∘ φ_*` kills the boundaries
  let Ψ : TwC R b p 0 →ₗ[R] M := thetaFun R b p' M θ ∘ₗ twistedMapX R b p p' φ g w 0
  have hΨd : ∀ c, Ψ (twistedD R b p 0 c) = 0 := by
    intro c
    change thetaFun R b p' M θ (twistedMapX R b p p' φ g w 0 (twistedD R b p 0 c)) = 0
    rw [← LinearMap.comp_apply (twistedMapX R b p p' φ g w 0),
      ← twistedD_twistedMapX R b p p' φ g w 0, LinearMap.comp_apply]
    exact thetaFun_twistedD R b p' M θ hθ _
  have hΨgen : ∀ k : Coef R b p y₀, Ψ (gen R b p y₀ k) =
      (coefMap R b p p' φ g w y₀ ≫ θ (g.app _ y₀)).hom k := by
    intro k
    change thetaFun R b p' M θ (twistedMapX R b p p' φ g w 0 (gen R b p y₀ k)) = _
    rw [twistedMapX_gen, thetaFun_gen]
    rfl
  -- every chain is a multiple of `y₀` modulo boundaries
  have hspan : ∀ c : TwC R b p 0, ∃ k : Coef R b p y₀,
      c - gen R b p y₀ k ∈ LinearMap.range (twistedD R b p 0) := by
    intro c
    induction c using DirectSum.induction_on with
    | zero => exact ⟨0, by simp⟩
    | add x y hx hy =>
      obtain ⟨k, hk⟩ := hx
      obtain ⟨k', hk'⟩ := hy
      refine ⟨k + k', ?_⟩
      have := add_mem hk hk'
      rw [map_add]
      convert this using 1
      abel
    | of τ h =>
      obtain ⟨τ, hτ⟩ := τ
      rw [← DirectSum.lof_eq_of R, ← gen_of_mem R b p τ hτ]
      by_cases hτ₀ : τ = y₀
      · subst hτ₀
        exact ⟨h, by simp⟩
      · obtain ⟨e, he₁, he₀⟩ := hconn τ hτ₀
        subst he₀ he₁
        have hnd : e ∈ Y.nonDegenerate 1 := mem_nonDegenerate_one_of_ne e (fun h' => hτ₀ h'.symm)
        refine ⟨(faceCoef R b p e 1).hom ((faceCoef R b p e 0).inv h), ?_⟩
        refine ⟨DirectSum.lof R (Y.nonDegenerate 1) (fun σ => Coef R b p σ.1) ⟨e, hnd⟩
          ((faceCoef R b p e 0).inv h), ?_⟩
        rw [twistedD_lof_eq, Fin.sum_univ_two]
        simp only [Fin.val_zero, pow_zero, one_smul, Fin.val_one, pow_one, neg_smul,
          ← sub_eq_add_neg]
        congr 2
        exact (faceCoef R b p e 0).inv_hom_id_apply h
  -- injectivity
  rw [← LinearMap.ker_eq_bot, eq_bot_iff]
  intro z hz
  rw [LinearMap.mem_ker] at hz
  obtain ⟨⟨c, hc⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ z
  rw [hcMap_mk, Submodule.Quotient.mk_eq_zero] at hz
  obtain ⟨y, hy⟩ := hz
  obtain ⟨k, hk⟩ := hspan c
  have hy2 : twistedMapX R b p p' φ g w 0 c = twistedD R b p' 0 y := by
    have e1 : dI (twistedChains R b p') 0 y = twistedD R b p' 0 y := by
      rw [dI, twistedChains_d]; rfl
    rw [← e1, hy]
    rfl
  have hΨc : Ψ c = 0 := by
    change thetaFun R b p' M θ (twistedMapX R b p p' φ g w 0 c) = 0
    rw [hy2]
    exact thetaFun_twistedD R b p' M θ hθ y
  obtain ⟨y', hy'⟩ := hk
  have hk0 : k = 0 := by
    apply hinj
    rw [map_zero, ← hΨgen]
    have := congrArg Ψ hy'
    rw [hΨd] at this
    have h3 : (0 : M) = Ψ c - Ψ (gen R b p y₀ k) := this.trans (Ψ.map_sub c _)
    rw [hΨc, zero_sub] at h3
    exact (neg_eq_zero.1 h3.symm)
  subst hk0
  rw [Submodule.mem_bot, Submodule.Quotient.mk_eq_zero]
  refine ⟨y', ?_⟩
  change dI (twistedChains R b p) 0 y' = c
  rw [dI, twistedChains_d]
  change twistedD R b p 0 y' = c
  rw [hy', map_zero]
  exact sub_zero (G := TwC R b p 0) c

include w in
/-- **Injectivity on `E²_{0,b}`** of the base filtrations, through a trivialization of the target
local system on edges. -/
theorem injective_Emap_one_zero (M : ModuleCat.{u} R)
    (θ : ∀ τ : Y' _⦋0⦌, Coef R b p' τ ⟶ M)
    (hθ : ∀ σ : Y' _⦋1⦌, (faceCoef R b p' σ 0).hom ≫ θ (Y'.δ 0 σ) =
      (faceCoef R b p' σ 1).hom ≫ θ (Y'.δ 1 σ))
    (y₀ : Y _⦋0⦌) (hconn : ∀ y : Y _⦋0⦌, y ≠ y₀ → ∃ e : Y _⦋1⦌, Y.δ 1 e = y₀ ∧ Y.δ 0 e = y)
    (hinj : Function.Injective (coefMap R b p p' φ g w y₀ ≫ θ (g.app _ y₀)).hom) :
    Function.Injective ((baseFilteredHom R p p' φ g w).Emap 1 ((0 : ℕ) : ℤ) (0 + b)) := by
  intro x x' hxx
  have h := congrArg (secondPageEquiv R p' 0 b) hxx
  rw [secondPageEquiv_naturality, secondPageEquiv_naturality] at h
  exact (secondPageEquiv R p 0 b).injective
    (injective_hcMap_twisted_zero R b p p' φ g w M θ hθ y₀ hconn hinj h)

end StableAdams.ArithmeticFractureSquare.BKCompleteness.ProConvergence
