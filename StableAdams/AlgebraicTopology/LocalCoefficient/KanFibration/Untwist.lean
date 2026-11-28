module

public import StableAdams.AlgebraicTopology.LocalCoefficient.KanFibration.TwistedChains
import Mathlib.Tactic.Lemma
import StableAdams.AlgebraicTopology.SerreSpectralSequence.SecondPage.Naturality
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Untwisting a local system trivialized along edges

Let `p : X ⟶ Y` be a Kan fibration, `b : ℕ`, `M` an `R`-module and `θ_y : H_b(p⁻¹ y) ⟶ M`
isomorphisms such that `T_e ≫ θ_{δ₀ e} = θ_{δ₁ e}` for every edge `e` (`EdgeCompat`).

* `faceCoef_θ`: then `c_i ≫ θ = θ` for every face coefficient of the twisted chains;
* `untwistX`, `untwistX_d`, `untwistX_bijective`: `σ ⊗ h ↦ ι_σ (θ h)` is a degreewise bijective
  chain map from the twisted chains `C_*(Y; H_b(p))` to Mathlib's normalized chains
  `Y.normalizedChainComplex M` with constant coefficients `M`;
* **`subsingleton_Hc_twisted`**: hence `H_a(Y; H_b(p)) = 0` as soon as `H_a(Y; M) = 0`;
* **`E_one_eq_zero_of_untwist`**: and then the second page `E²_{a,a+b}` of the base filtration
  vanishes.
-/

open CategoryTheory Limits Simplicial HomotopicalAlgebra Opposite

universe u

noncomputable section

namespace StableAdams.ArithmeticFractureSquare.BKCompleteness.ProConvergence

open SSet SSet.modelCategoryQuillen StableAdams.GammaSpaceHomotopyTheory.KanQuillen StableAdams.ArithmeticFractureSquare.SimplicialModel
 StableAdams.ArithmeticFractureSquare.FilteredSpectral StableAdams.ArithmeticFractureSquare.SimplicialFiltration

variable (R : Type u) [CommRing R] (b : ℕ) {X Y : SSet.{u}} (p : X ⟶ Y) [Fibration p]
  (M : ModuleCat.{u} R) (θ : ∀ y : Y _⦋0⦌, NH R b (fibre p y : SSet.{u}) ⟶ M)

omit [Fibration p] in
lemma fibreCongr_θ {y y' : Y _⦋0⦌} (h : y = y') :
    (fibreCongr R b p h).hom ≫ θ y' = θ y := by
  subst h
  simp

/-- Compatibility of a trivialization with the transports along edges. -/
def EdgeCompat : Prop :=
  ∀ e : Y _⦋1⦌, (edgeTransport R b p e).hom ≫ θ (Y.δ 0 e) = θ (Y.δ 1 e)

variable {R b p M θ}

/-- **All face coefficients are compatible with the trivialization.** -/
lemma faceCoef_θ (hθ : EdgeCompat R b p M θ) {n : ℕ} (σ : Y _⦋n + 1⦌) (i : Fin (n + 2)) :
    (faceCoef R b p σ i).hom ≫ θ (vertex0 (Y.δ i σ)) = θ (vertex0 σ) := by
  induction i using Fin.cases with
  | zero =>
    rw [faceCoef_zero, edgeTransport'_eq]
    simp only [Iso.trans_hom, Category.assoc]
    rw [fibreCongr_θ, hθ, fibreCongr_θ]
  | succ j =>
    rw [faceCoef_succ]
    exact fibreCongr_θ R b p M θ _

variable (R b p M θ)

open Classical in
/-- The untwisting map in degree `a`: `σ ⊗ h ↦ ι_σ (θ h)`. -/
def untwistX (a : ℕ) : TwC R b p a →ₗ[R] (Y.normalizedChainComplex M).X a :=
  DirectSum.toModule R (Y.nonDegenerate a) _ fun σ =>
    (θ (vertex0 σ.1) ≫ Y.ιNormalizedChainComplex σ.1).hom

lemma untwistX_gen {a : ℕ} (τ : Y _⦋a⦌) (k : Coef R b p τ) :
    untwistX R b p M θ a (gen R b p τ k) = (θ (vertex0 τ) ≫ Y.ιNormalizedChainComplex τ).hom k := by
  classical
  by_cases hτ : τ ∈ Y.nonDegenerate a
  · rw [gen_of_mem R b p τ hτ, untwistX, DirectSum.toModule_lof]
  · rw [gen_of_notMem R b p τ hτ, LinearMap.zero_apply, map_zero,
      Y.ιNormalizedChainComplex_eq_zero τ ((mem_degenerate_iff_notMem_nonDegenerate _ _).2 hτ),
      Limits.comp_zero, ModuleCat.hom_zero, LinearMap.zero_apply]

variable {R b p M θ} in
/-- **`untwistX` is a chain map.** -/
lemma untwistX_d (hθ : EdgeCompat R b p M θ) (n : ℕ) (c : TwC R b p (n + 1)) :
    untwistX R b p M θ n (twistedD R b p n c) =
      ((Y.normalizedChainComplex M).d (n + 1) n).hom (untwistX R b p M θ (n + 1) c) := by
  classical
  induction c using DirectSum.induction_on with
  | zero => simp only [map_zero]
  | add x y hx hy => rw [map_add, map_add, hx, hy, map_add, map_add]
  | of σ h =>
    have hR : untwistX R b p M θ (n + 1)
        (DirectSum.lof R (Y.nonDegenerate (n + 1)) (fun σ => Coef R b p σ.1) σ h) =
        (θ (vertex0 σ.1) ≫ Y.ιNormalizedChainComplex σ.1).hom h := by
      rw [untwistX, DirectSum.toModule_lof]
    rw [← DirectSum.lof_eq_of R, twistedD_lof_eq, map_sum, hR]
    have e : ((Y.normalizedChainComplex M).d (n + 1) n).hom
        ((θ (vertex0 σ.1) ≫ Y.ιNormalizedChainComplex σ.1).hom h) =
        ((θ (vertex0 σ.1) ≫ (Y.ιNormalizedChainComplex σ.1 ≫
          (Y.normalizedChainComplex M).d (n + 1) n))).hom h := rfl
    rw [e, SSet.ιNormalizedChainComplex_d, Preadditive.comp_sum, ModuleCat.hom_sum,
      LinearMap.sum_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_zsmul, untwistX_gen, Preadditive.comp_zsmul, ModuleCat.hom_zsmul, LinearMap.smul_apply]
    congr 1
    have := congrArg (fun f => f.hom h) (faceCoef_θ hθ σ.1 i)
    simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at this ⊢
    rw [this]

variable [∀ y, IsIso (θ y)]

/-- The summand inclusion `[τ] ⊗ -` as a morphism of modules. -/
def genHom {a : ℕ} (τ : Y _⦋a⦌) : Coef R b p τ ⟶ ModuleCat.of R (TwC R b p a) :=
  ModuleCat.ofHom (gen R b p τ)

omit [∀ y, IsIso (θ y)] [Fibration p] in
lemma genHom_apply {a : ℕ} (τ : Y _⦋a⦌) (k : Coef R b p τ) :
    (genHom R b p τ).hom k = gen R b p τ k := rfl

/-- The inverse of `untwistX`, from the universal property of the nondegenerate coproduct. -/
def untwistInv (a : ℕ) : (Y.normalizedChainComplex M).X a ⟶ ModuleCat.of R (TwC R b p a) :=
  (Y.isColimitCofanNormalizedChainComplex M a).desc
    (Cofan.mk _ fun x => inv (θ (vertex0 x.1)) ≫ genHom R b p x.1)

lemma ι_untwistInv {a : ℕ} (x : Y _⦋a⦌) (hx : x ∈ Y.nonDegenerate a) :
    Y.ιNormalizedChainComplex x ≫ untwistInv R b p M θ a =
      inv (θ (vertex0 x)) ≫ genHom R b p x :=
  (Y.isColimitCofanNormalizedChainComplex M a).fac _ ⟨⟨x, hx⟩⟩

lemma untwistInv_untwistX (a : ℕ) (c : TwC R b p a) :
    (untwistInv R b p M θ a).hom (untwistX R b p M θ a c) = c := by
  classical
  induction c using DirectSum.induction_on with
  | zero => rw [map_zero, map_zero]
  | add x y hx hy => rw [map_add, map_add, hx, hy]
  | of σ h =>
    have hR : untwistX R b p M θ a
        (DirectSum.lof R (Y.nonDegenerate a) (fun σ => Coef R b p σ.1) σ h) =
        (θ (vertex0 σ.1) ≫ Y.ιNormalizedChainComplex σ.1).hom h := by
      rw [untwistX, DirectSum.toModule_lof]
    have := congrArg (fun f => f.hom h)
      (congrArg (θ (vertex0 σ.1) ≫ ·) (ι_untwistInv R b p M θ σ.1 σ.2))
    rw [← DirectSum.lof_eq_of R, hR, ← LinearMap.comp_apply, ← ModuleCat.hom_comp,
      Category.assoc]
    refine this.trans ?_
    rw [IsIso.hom_inv_id_assoc, genHom_apply, gen_of_mem R b p σ.1 σ.2]

lemma untwistX_untwistInv (a : ℕ) (x : (Y.normalizedChainComplex M).X a) :
    untwistX R b p M θ a ((untwistInv R b p M θ a).hom x) = x := by
  have key : untwistInv R b p M θ a ≫ ModuleCat.ofHom (untwistX R b p M θ a) = 𝟙 _ := by
    apply SSet.normalizedChainComplex_hom_ext
    intro y hy
    rw [reassoc_of% (ι_untwistInv R b p M θ y hy), Category.comp_id]
    ext k
    simp only [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_ofHom]
    rw [genHom_apply, untwistX_gen]
    simp only [ModuleCat.hom_comp, LinearMap.comp_apply]
    congr 1
    exact congrArg (fun f => f.hom k) (IsIso.inv_hom_id (θ (vertex0 y)))
  exact congrArg (fun f => f.hom x) key

lemma untwistX_bijective (a : ℕ) : Function.Bijective (untwistX R b p M θ a) :=
  Function.bijective_iff_has_inverse.2 ⟨(untwistInv R b p M θ a).hom,
    untwistInv_untwistX R b p M θ a, untwistX_untwistInv R b p M θ a⟩

variable {R b p M θ}

/-- **Constant coefficients after untwisting**: `H_a(Y; H_b(p)) = 0` if `H_a(Y; M) = 0`. -/
theorem subsingleton_Hc_twisted (hθ : EdgeCompat R b p M θ) (a : ℕ)
    (hM : Subsingleton ((Y.chainComplex M).homology a)) :
    Subsingleton (Hc (twistedChains R b p) a) := by
  have hN : Subsingleton (Hc (Y.normalizedChainComplex M) a) := by
    have e1 := hcEquivHomology (Y.normalizedChainComplex M) a
    have : IsIso (HomologicalComplex.homologyMap (Y.toNormalizedChainComplex M) a) :=
      (quasiIsoAt_iff_isIso_homologyMap _ a).1 inferInstance
    have e2 := (asIso (HomologicalComplex.homologyMap (Y.toNormalizedChainComplex M) a)).toLinearEquiv
    exact (e1.trans e2.symm).toEquiv.subsingleton
  refine ⟨fun h₁ h₂ => ?_⟩
  suffices H : ∀ h : Hc (twistedChains R b p) a, h = 0 by rw [H h₁, H h₂]
  intro h
  obtain ⟨⟨x, hx⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ h
  rw [Submodule.Quotient.mk_eq_zero, Submodule.mem_comap]
  -- the untwisted chain is a cycle
  have hux : dO (Y.normalizedChainComplex M) a (untwistX R b p M θ a x) = 0 := by
    rcases a with _ | n
    · exact dO_zero _ _
    · have hx' : twistedD R b p n x = 0 := by
        have := LinearMap.mem_ker.mp hx
        change ((twistedChains R b p).d (n + 1) n).hom x = 0 at this
        rw [twistedChains_d] at this
        exact this
      change ((Y.normalizedChainComplex M).d (n + 1) n).hom _ = 0
      rw [← untwistX_d hθ n x, hx', map_zero]
  have h0 : (Submodule.Quotient.mk ⟨untwistX R b p M θ a x, hux⟩ :
      Hc (Y.normalizedChainComplex M) a) = 0 := Subsingleton.elim _ _
  rw [Submodule.Quotient.mk_eq_zero, Submodule.mem_comap] at h0
  obtain ⟨y, hy⟩ := h0
  refine ⟨(untwistInv R b p M θ (a + 1)).hom y, ?_⟩
  apply (untwistX_bijective R b p M θ a).1
  have hd : ((twistedChains R b p).d (a + 1) a).hom ((untwistInv R b p M θ (a + 1)).hom y) =
      twistedD R b p a ((untwistInv R b p M θ (a + 1)).hom y) := by
    rw [twistedChains_d]; rfl
  change untwistX R b p M θ a (((twistedChains R b p).d (a + 1) a).hom _) = _
  rw [hd, untwistX_d hθ a, untwistX_untwistInv]
  exact hy

/-- **Vanishing of the second page through an untwisting.** -/
theorem E_one_eq_zero_of_untwist (hθ : EdgeCompat R b p M θ) (a : ℕ)
    (hM : Subsingleton ((Y.chainComplex M).homology a)) :
    ∀ e : E (baseFiltration p R) 1 (a : ℤ) (a + b), e = 0 := by
  intro e
  have := subsingleton_Hc_twisted hθ a hM
  exact (secondPageEquiv R p a b).injective (Subsingleton.elim _ _)

end StableAdams.ArithmeticFractureSquare.BKCompleteness.ProConvergence
