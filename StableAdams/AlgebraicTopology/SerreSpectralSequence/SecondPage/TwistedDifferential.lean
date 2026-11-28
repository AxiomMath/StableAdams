module

public import StableAdams.AlgebraicTopology.SerreSpectralSequence.SecondPage.DifferentialFaces
public import StableAdams.AlgebraicTopology.SerreSpectralSequence.SecondPage.RelativeHomologyClass
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar
import StableAdams.AlgebraicTopology.SerreSpectralSequence.SecondPage.ShuffleBoundary
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# `d¹` is the twisted differential

`delta_gradedHomologyEquiv_symm`: for a Kan fibration `p : X ⟶ Y`, under
`gradedHomologyEquiv p R (n + 1) b` and `gradedHomologyEquiv p R n b`, the connecting map
`δ : H_{n+1+b}(F_{n+1}/F_n) ⟶ H_{n+b}(F_n/F_{n-1})` of the base filtration (the first
differential) is the twisted differential `twistedD R b p n`. The indices of
`δ` are reindexed by `hrelCast` (`(n + 1) - 1 = n`, `n + 1 + b - 1 = n + b`).
-/

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory Simplicial
  HomotopicalAlgebra Opposite

universe u

namespace StableAdams.ArithmeticFractureSquare

namespace SimplicialModel

open SSet SSet.modelCategoryQuillen StableAdams.GammaSpaceHomotopyTheory.KanQuillen StableAdams.ArithmeticFractureSquare.SimplicialFiltration
  StableAdams.ArithmeticFractureSquare.FilteredSpectral

variable (R : Type u) [CommRing R] {X Y : SSet.{u}} (p : X ⟶ Y) [Fibration p]

open Classical in
/-- `gradedHomologyEquiv` with domain written `H_{a+b}(F_a/F_{a-1})` as `HRel` and codomain the
twisted chains `TwC` (definitionally the same isomorphism). -/
noncomputable def gradedHomologyEquivRel (a b : ℕ) :
    HRel (baseFiltration p R) (a : ℤ) ((a : ℤ) - 1) (a + b) ≃ₗ[R] TwC R b p a :=
  gradedHomologyEquiv p R a b

lemma gradedHomologyEquivRel_symm_apply (a b : ℕ) (v : TwC R b p a) :
    (gradedHomologyEquivRel R p a b).symm v = (gradedHomologyEquiv p R a b).symm v := rfl

section Top

variable {n : ℕ} (σ : Y _⦋n + 1⦌) (b : ℕ)
  (x : ModuleCat.of R R ⟶ ((fibre p (vertex0 σ) : SSet.{u}).chainComplex (ModuleCat.of R R)).X b)
  (hx : x ≫ ((fibre p (vertex0 σ) : SSet.{u}).chainComplex (ModuleCat.of R R)).d b (b - 1) = 0)

/-- The representative `(cellChainMap)_*(ι_{n+1} × z)` of the class `σ ⊗ [z]`. -/
noncomputable abbrev topChain : (X.normalizedChainComplex (ModuleCat.of R R)).X (n + 1 + b) :=
  ((normalizedChainComplexMap (cellChainMap p σ) (ModuleCat.of R R)).f (n + 1 + b)).hom
    (shufChainN R p σ b x (n + 1))

/-- The class `σ ⊗ [z]` as a morphism `R ⟶ (F_{n+1}/F_n)_{n+1+b}`. -/
noncomputable abbrev topMor : ModuleCat.of R R ⟶ (grComplex p R (n + 1)).X (n + 1 + b) :=
  ((fibCycle p R σ b x ≫ ((fib (cellπ p σ) : SSet.{u}).toNormalizedChainComplex
    (ModuleCat.of R R)).f b ≫ relShuffleN R (n + 1) _ b) ≫ (cellComparison R p σ).f (n + 1 + b)) ≫
      (cellQToGr p R σ).f (n + 1 + b)

include hx in
lemma topMor_cycle :
    topMor R p σ b x ≫ (grComplex p R (n + 1)).d (n + 1 + b) (n + 1 + b - 1) = 0 :=
  comp_cycle R _ _ (comp_cycle R _ _ (relShuffle_fibCycle_cycle p R σ b x hx))

lemma topMor_apply : (topMor R p σ b x).hom 1 = Submodule.Quotient.mk
    ⟨topChain R p σ b x, mem_filtration_of_hasAncestorLE p R (cellChainMap p σ)
      ((n + 1 : ℕ) : ℤ) (fun _ _ => hasAncestorLE_cell p σ _) _ _⟩ := by
  rw [← π_cellComparison_cellQToGr_f]
  change ((cellQToGr p R σ).f (n + 1 + b)).hom (((cellComparison R p σ).f (n + 1 + b)).hom
    ((relShuffleN R (n + 1) _ b).hom (((fib (cellπ p σ) : SSet.{u}).toNormalizedChainComplex
      (ModuleCat.of R R)).f b |>.hom ((fibCycle p R σ b x).hom 1)))) = _
  rw [← ModuleCat.comp_apply (((fib (cellπ p σ) : SSet.{u}).toNormalizedChainComplex
      (ModuleCat.of R R)).f b), toNormalized_relShuffleN]
  rfl

include hx in
lemma topChain_mem_Cyc : topChain R p σ b x ∈
    Cyc (baseFiltration p R) ((n + 1 : ℕ) : ℤ) (((n + 1 : ℕ) : ℤ) - 1) (n + 1 + b) :=
  mem_Cyc_of_cycle _ _ (topMor_cycle R p σ b x hx) _ _ (topMor_apply R p σ b x)

open Classical in
include hx in
/-- **The class `σ ⊗ [z]` is the class of `topChain`.** -/
lemma gradedHomologyEquiv_symm_lof_eq_hcl (hσ : σ ∈ Y.nonDegenerate (n + 1)) :
    (gradedHomologyEquivRel R p (n + 1) b).symm
      (DirectSum.lof R (Y.nonDegenerate (n + 1)) (fun σ => Coef R b p σ.1) ⟨σ, hσ⟩
        ((homClass _ b (x ≫ ((fibre p (vertex0 σ) : SSet.{u}).toNormalizedChainComplex
          (ModuleCat.of R R)).f b) (comp_cycle R _ x hx)).hom 1)) =
      hcl (baseFiltration p R) (topChain R p σ b x) (topChain_mem_Cyc R p σ b x hx) :=
  (gradedHomologyEquiv_symm_lof_homClass p R b ⟨σ, hσ⟩ x hx).trans
    (homologyEquiv_symm_homClass _ _ _ _ _ (topMor_apply R p σ b x) _)

omit [Fibration p] in
include hx in
lemma fibCycle_cycle_apply :
    (((fib (cellπ p σ) : SSet.{u}).chainComplex (ModuleCat.of R R)).d b (b - 1)).hom
      ((fibCycle p R σ b x).hom 1) = 0 := by
  rw [← ModuleCat.comp_apply, fibCycle_cycle p R σ b x hx]
  rfl

include hx in
/-- **The boundary of the representative is the alternating sum of the faces.** -/
lemma d_topChain :
    ((X.normalizedChainComplex (ModuleCat.of R R)).d (n + 1 + b) (n + b)).hom
        (topChain R p σ b x) =
      ∑ i : Fin (n + 2), ((-1 : R) ^ (i : ℕ)) • faceChain R p σ i b x := by
  rw [topChain, shufChainN, ← SimplicialFiltration.hom_comm_apply,
    ← SimplicialFiltration.hom_comm_apply]
  change ((normalizedChainComplexMap (cellChainMap p σ) (ModuleCat.of R R)).f (n + b)).hom
    ((((Δ[n + 1] : SSet.{u}) ⊗ _).toNormalizedChainComplex (ModuleCat.of R R)).f (n + b) |>.hom
      (dΔF R n b (shufΔ R (n + 1) _ b ((fibCycle p R σ b x).hom 1)))) = _
  rw [d_shufΔ_of_cycle R n b _ (fibCycle_cycle_apply R p σ b x hx), shufFaces]
  simp only [LinearMap.sum_apply, LinearMap.smul_apply, map_sum, map_smul, LinearMap.comp_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  congr 1
  have e : chainComplexMap (SSet.stdSimplex.δ i ▷ (fib (cellπ p σ) : SSet.{u})) (ModuleCat.of R R) ≫
      ((Δ[n + 1] : SSet.{u}) ⊗ (fib (cellπ p σ) : SSet.{u})).toNormalizedChainComplex
        (ModuleCat.of R R) ≫ normalizedChainComplexMap (cellChainMap p σ) (ModuleCat.of R R) =
      ((Δ[n] : SSet.{u}) ⊗ (fib (cellπ p σ) : SSet.{u})).toNormalizedChainComplex
        (ModuleCat.of R R) ≫ normalizedChainComplexMap ((β_ _ _).hom ≫ faceLift p σ i ≫
          cellX p (Y.map (SimplexCategory.δ i).op σ)) (ModuleCat.of R R) := by
    rw [← toNormalizedChainComplex_normalizedChainComplexMap_assoc,
      ← normalizedChainComplexMap_comp', δ_cellChainMap]
  rw [← ModuleCat.comp_apply, ← ModuleCat.comp_apply, ← HomologicalComplex.comp_f,
    ← HomologicalComplex.comp_f, e]
  rfl

end Top

lemma neg_one_pow_smul_eq_zsmul {M : Type*} [AddCommGroup M] [Module R M] (k : ℕ) (v : M) :
    ((-1 : R) ^ k) • v = ((-1 : ℤ) ^ k) • v := by
  rw [← Int.cast_smul_eq_zsmul R]
  push_cast
  rfl

open Classical in
/-- The differential of a generator, followed by any linear map. -/
lemma linearMap_twistedD_lof {M : Type*} [AddCommGroup M] [Module R M] {n : ℕ} (b : ℕ)
    (L : TwC R b p n →ₗ[R] M) (σ : Y.nonDegenerate (n + 1)) (h : Coef R b p σ.1) :
    L (twistedD R b p n (DirectSum.lof R (Y.nonDegenerate (n + 1)) (fun σ => Coef R b p σ.1) σ h)) =
      ∑ i : Fin (n + 2), ((-1 : ℤ) ^ (i : ℕ)) • L (gen R b p (Y.δ i σ.1) ((faceCoef R b p σ.1 i).hom h)) := by
  rw [twistedD_lof_eq, map_sum]
  simp only [map_zsmul]

lemma cast_succ_sub_one (n : ℕ) : ((n + 1 : ℕ) : ℤ) - 1 = (n : ℤ) := by push_cast; ring

lemma succ_add_sub_one (n b : ℕ) : n + 1 + b - 1 = n + b := by omega

open Classical in
/-- **`d¹` on a generator `σ ⊗ [z]`.** -/
theorem delta_gradedHomologyEquiv_symm_lof {n : ℕ} (σ : Y _⦋n + 1⦌)
    (hσ : σ ∈ Y.nonDegenerate (n + 1)) (b : ℕ)
    (x : ModuleCat.of R R ⟶ ((fibre p (vertex0 σ) : SSet.{u}).chainComplex (ModuleCat.of R R)).X b)
    (hx : x ≫ ((fibre p (vertex0 σ) : SSet.{u}).chainComplex (ModuleCat.of R R)).d b (b - 1) = 0)
    (h : Coef R b p σ)
    (hh : (homClass _ b (x ≫ ((fibre p (vertex0 σ) : SSet.{u}).toNormalizedChainComplex
      (ModuleCat.of R R)).f b) (comp_cycle R _ x hx)).hom 1 = h) :
    hrelCast (baseFiltration p R) (cast_succ_sub_one n) rfl (succ_add_sub_one n b)
        (delta (baseFiltration p R) ((n + 1 : ℕ) : ℤ) (((n + 1 : ℕ) : ℤ) - 1) ((n : ℤ) - 1)
          (n + 1 + b) ((gradedHomologyEquivRel R p (n + 1) b).symm
            (DirectSum.lof R (Y.nonDegenerate (n + 1)) (fun σ => Coef R b p σ.1) ⟨σ, hσ⟩ h))) =
      (gradedHomologyEquivRel R p n b).symm (twistedD R b p n
        (DirectSum.lof R (Y.nonDegenerate (n + 1)) (fun σ => Coef R b p σ.1) ⟨σ, hσ⟩ h)) := by
  have hmem : ∀ i : Fin (n + 2), ((-1 : R) ^ (i : ℕ)) • faceChain R p σ i b x ∈
      Cyc (baseFiltration p R) (n : ℤ) ((n : ℤ) - 1) (n + b) := fun i =>
    Submodule.smul_mem _ _ (faceChain_mem_Cyc R p σ i b x hx)
  have hd : ((X.normalizedChainComplex (ModuleCat.of R R)).XIsoOfEq
      (succ_add_sub_one n b)).hom.hom (dO _ (n + 1 + b) (topChain R p σ b x)) =
      ∑ i : Fin (n + 2), ((-1 : R) ^ (i : ℕ)) • faceChain R p σ i b x := by
    rw [← d_topChain R p σ b x hx, dO, ← ModuleCat.comp_apply,
      HomologicalComplex.d_comp_XIsoOfEq_hom]
  have hx' : ((X.normalizedChainComplex (ModuleCat.of R R)).XIsoOfEq
      (succ_add_sub_one n b)).hom.hom (dO _ (n + 1 + b) (topChain R p σ b x)) ∈
      Cyc (baseFiltration p R) (n : ℤ) ((n : ℤ) - 1) (n + b) := by
    rw [hd]; exact Submodule.sum_mem _ fun i _ => hmem i
  have e := gradedHomologyEquiv_symm_lof_eq_hcl R p σ b x hx hσ
  rw [hh] at e
  have eT := linearMap_twistedD_lof R p b (gradedHomologyEquivRel R p n b).symm.toLinearMap ⟨σ, hσ⟩ h
  simp only [LinearEquiv.coe_coe] at eT
  conv_lhs => rw [e, delta_hcl, hrelCast_hcl _ _ _ _ _ _ hx',
    hcl_congr' _ hd hx' (Submodule.sum_mem _ fun i _ => hmem i), ← hcl_sum _ _ _ hmem]
  conv_rhs => rw [eT]
  refine Finset.sum_congr rfl fun i _ => ?_
  have e' : hcl (baseFiltration p R) (faceChain R p σ i b x) (faceChain_mem_Cyc R p σ i b x hx) =
      (gradedHomologyEquivRel R p n b).symm (gen R b p (Y.δ i σ) ((faceCoef R b p σ i).hom h)) := by
    rw [← hh]
    exact hcl_faceChain R p σ i b x hx
  rw [← hcl_smul _ _ _ (faceChain_mem_Cyc R p σ i b x hx), e', neg_one_pow_smul_eq_zsmul]

open Classical in
/-- **`simplicial-fibration-local-coefficients`, the `d₁` formula**: under the first-page
identifications `gradedHomologyEquiv`, the connecting map
`δ : H_{n+1+b}(F_{n+1}/F_n) ⟶ H_{n+b}(F_n/F_{n-1})` is the twisted differential. -/
theorem delta_gradedHomologyEquiv_symm (n b : ℕ)
    (v : TwC R b p (n + 1)) :
    hrelCast (baseFiltration p R) (cast_succ_sub_one n) rfl (succ_add_sub_one n b)
        (delta (baseFiltration p R) ((n + 1 : ℕ) : ℤ) (((n + 1 : ℕ) : ℤ) - 1) ((n : ℤ) - 1)
          (n + 1 + b) ((gradedHomologyEquivRel R p (n + 1) b).symm v)) =
      (gradedHomologyEquivRel R p n b).symm (twistedD R b p n v) := by
  classical
  have key : (hrelCast (baseFiltration p R) (cast_succ_sub_one n) rfl
        (succ_add_sub_one n b)).toLinearMap ∘ₗ
      delta (baseFiltration p R) ((n + 1 : ℕ) : ℤ) (((n + 1 : ℕ) : ℤ) - 1) ((n : ℤ) - 1)
        (n + 1 + b) ∘ₗ (gradedHomologyEquivRel R p (n + 1) b).symm.toLinearMap =
      (gradedHomologyEquivRel R p n b).symm.toLinearMap ∘ₗ twistedD R b p n := by
    refine DirectSum.linearMap_ext R fun σ => LinearMap.ext fun h => ?_
    obtain ⟨x, hx, hh⟩ := exists_homClass R _ b h
    exact delta_gradedHomologyEquiv_symm_lof R p σ.1 σ.2 b x hx h hh
  exact LinearMap.congr_fun key v

end SimplicialModel

end StableAdams.ArithmeticFractureSquare
