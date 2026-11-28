module

public import StableAdams.AlgebraicTopology.Completion.Rational.Convergence.UnitHomologyDegreeThree
public import StableAdams.AlgebraicTopology.HomotopyLimit.Tot.Tower.Basic
public import StableAdams.AlgebraicTopology.LocalCoefficient.KanFibration.Transport
public import StableAdams.AlgebraicTopology.SerreSpectralSequence.EdgeMap.TransgressionComparison
public import StableAdams.AlgebraicTopology.LocalCoefficient.KanFibration.Trivialization
public import StableAdams.AlgebraicTopology.Completion.Rational.Convergence.UnitHomologyLowDegree
public import StableAdams.AlgebraicTopology.Completion.NormalizedConnectivity.UniformBound
public import StableAdams.AlgebraicTopology.LocalCoefficient.KanFibration.NormalizedHomology
public import StableAdams.AlgebraicTopology.SerreSpectralSequence.EdgeMap.LeftColumnMapInjective
public import StableAdams.AlgebraicTopology.SimplicialModule.Fibration.Surjection
public import StableAdams.AlgebraicTopology.SerreSpectralSequence.EdgeMap.BottomRowNaturality
public import StableAdams.AlgebraicTopology.SimplicialModule.HomotopyGroup.ArbitraryVertex
public import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The transgression comparison in the metastable range

The mixed positions `E²_{a,b}` (`a, b ≥ 1`) are killed position by position, either by the fibre gap
(page one) or, after untwisting the trivialized local system, by the connectivity of the base
(page two):

**`mono_homologyMap_of_linearPullback_range`**: let `p : E ⟶ X` be a Kan fibration that is the
pullback of `U φ` along `δ : X ⟶ U B`, for a degreewise surjection `φ : P ⟶ B` with `H_b(U P) = 0`
(`b ≥ 1`) and kernel `K` with `H_k(N K) = 0` for `k < d`. If `H_a(U B; M) = 0` for `1 ≤ a ≤ d`,
`H_a(X; M) = 0` for `1 ≤ a ≤ e` (all coefficients `M`), `n ≤ d + e`, `n + 1 ≤ 2d`, `X` is connected
through a vertex and `H_{n+1}(δ)` is onto, then `H_n(p)` is injective.

`subsingleton_homology_tot0_stable`: for `Y` with reduced rational homology vanishing in degrees
`≤ c` (`c ≥ 1`), `H_a(Tot_0 Z; M) = 0` for `1 ≤ a ≤ c` and all coefficients `M`.
-/

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory Simplicial Opposite
  HomotopicalAlgebra

universe u

noncomputable section

namespace StableAdams.ArithmeticFractureSquare.BKCompleteness.StageTwo

open SSet SSet.modelCategoryQuillen StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.KanQuillen StableAdams.ArithmeticFractureSquare.SimplicialModel
  StableAdams.ArithmeticFractureSquare.FilteredSpectral StableAdams.ArithmeticFractureSquare.SerreSS StableAdams.ArithmeticFractureSquare.SimplicialFiltration
  StableAdams.ArithmeticFractureSquare.BKCompleteness.ProConvergence StableAdams.ArithmeticFractureSquare.BKCompleteness.Normalized

local notation "UM" => StableAdams.ArithmeticFractureSquare.SimplicialModel.U

section General

variable (R : Type u) [CommRing R] {Et X : SSet.{u}} (p : Et ⟶ X) [Fibration p]
  {P B : SimplicialObject (ModuleCat.{u} R)} (φ : P ⟶ B) (Φ : Et ⟶ UM P) (δ : X ⟶ UM B)

/-- **Injectivity of `H_n(p)` for a pullback of a linear surjection, in the metastable range.** -/
theorem mono_homologyMap_of_linearPullback_range (h : IsPullback Φ p (Umap φ) δ)
    (hsurj : ∀ n, Function.Surjective (φ.app n).hom)
    (hPN : ∀ b, 1 ≤ b → Subsingleton (NH R b (UM P))) (d : ℕ) (hd : 1 ≤ d)
    (hK : ∀ k, k + 1 ≤ d → Subsingleton ((moore (kerObj φ)).homology k))
    (hB : ∀ (M : ModuleCat.{u} R) (a : ℕ), 1 ≤ a → a ≤ d →
      Subsingleton (((UM B).chainComplex M).homology a))
    (e : ℕ) (hX : ∀ (M : ModuleCat.{u} R) (a : ℕ), 1 ≤ a → a ≤ e →
      Subsingleton ((X.chainComplex M).homology a))
    (n : ℕ) (hn1 : 1 ≤ n) (hne : n ≤ d + e) (hnd : n + 1 ≤ 2 * d) (x₀ : X _⦋0⦌)
    (hconn : ∀ y : X _⦋0⦌, y ≠ x₀ → ∃ e : X _⦋1⦌, X.δ 1 e = x₀ ∧ X.δ 0 e = y)
    (hδ : Epi (SSet.homologyMap δ (ModuleCat.of R R) (n + 1))) :
    Mono (SSet.homologyMap p (ModuleCat.of R R) n) := by
  have : Fibration (Umap φ) := fibration_Umap_of_surjective _ hsurj
  have hΩ0 : Subsingleton ((moore (kerObj φ)).homology 0) := hK 0 (by omega)
  have hΩ : IsIso (εN R (UM (kerObj φ))) ∧
      ∀ b, 0 < b → b < d → Subsingleton (NH R b (UM (kerObj φ))) :=
    nH_vanish_of_moore R d (kerObj φ) (fun k hk => hK k (by omega)) hΩ0
  have hfq : ∀ w : (UM B) _⦋0⦌, IsIso (εN R (fibre (Umap φ) w : SSet.{u})) ∧
      ∀ b, 0 < b → b < d → Subsingleton (NH R b (fibre (Umap φ) w : SSet.{u})) := by
    intro w
    obtain ⟨a, ha⟩ := hsurj _ w
    exact nH_vanish_of_iso R d (translIso φ a w ha) hΩ
  have hfp : ∀ y : X _⦋0⦌, IsIso (εN R (fibre p y : SSet.{u})) ∧
      ∀ b, 0 < b → b < d → Subsingleton (NH R b (fibre p y : SSet.{u})) := by
    intro y
    have := isIso_fibreMapOverBase_of_isPullback h y _ rfl
    exact nH_vanish_of_iso R d (asIso (fibreMapOverBase p (Umap φ) Φ δ h.w y _ rfl)).symm
      (hfq _)
  -- the trivializations in every fibre degree
  have hθD : ∀ b, EdgeCompat R b (Umap φ) (NH R b (UM (kerObj φ)))
      (θv R b (Umap φ) _ (θ (R := R) φ hsurj b)) := fun b =>
    edgeCompat_of_faceCoef R b (Umap φ) _ _ (faceCoef_comp_θ (R := R) φ hsurj hΩ0 b)
  have hθC : ∀ b, EdgeCompat R b p (NH R b (UM (kerObj φ)))
      (θMap R b p (Umap φ) Φ δ h.w _ (θv R b (Umap φ) _ (θ (R := R) φ hsurj b))) := fun b =>
    edgeCompat_of_map R b p (Umap φ) Φ δ h.w _ _ (hθD b)
  -- the positions of `p`
  have hEF : ∀ a : ℤ, 1 ≤ a → a ≤ (n : ℤ) - 1 →
      (∀ e : E (baseFiltration p R) 0 a n, e = 0) ∨ (∀ e : E (baseFiltration p R) 1 a n, e = 0) := by
    intro a ha1 ha2
    obtain ⟨a', rfl⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ a by omega)
    obtain ⟨b, hb⟩ : ∃ b, n = a' + b := ⟨n - a', by omega⟩
    by_cases hbd : b < d
    · left
      rw [hb]
      exact E_zero_of_fibre_vanish R p a' b fun y => (hfp y).2 b (by omega) hbd
    · right
      rw [hb]
      have : ∀ y, IsIso (θMap R b p (Umap φ) Φ δ h.w _
          (θv R b (Umap φ) _ (θ (R := R) φ hsurj b)) y) := fun y => by
        have := isIso_fibreMapOverBase_of_isPullback h y _ rfl
        unfold θMap
        infer_instance
      exact E_one_eq_zero_of_untwist (hθC b) a' (hX _ a' (by omega) (by omega))
  -- the positions of the path side
  have hEG : ∀ a : ℤ, 2 ≤ a → a ≤ n →
      (∀ e : E (baseFiltration (Umap φ) R) 0 a (n + 1), e = 0) ∨
        (∀ e : E (baseFiltration (Umap φ) R) 1 a (n + 1), e = 0) := by
    intro a ha1 ha2
    obtain ⟨a', rfl⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ a by omega)
    obtain ⟨b, hb⟩ : ∃ b, n + 1 = a' + b := ⟨n + 1 - a', by omega⟩
    by_cases hbd : b < d
    · left
      rw [hb]
      exact E_zero_of_fibre_vanish R (Umap φ) a' b fun w => (hfq w).2 b (by omega) hbd
    · right
      rw [hb]
      exact E_one_eq_zero_of_untwist (hθD b) a' (hB _ a' (by omega) (by omega))
  -- the kernel of `p_*` is `F_0 H_n`
  have hker := ker_projHmap R p (fun y => (hfp y).1) n
  have hchain : ∀ a : ℕ, a ≤ n - 1 → FH (baseFiltration p R) (a : ℤ) n = FH (baseFiltration p R) 0 n := by
    intro a
    induction a with
    | zero => intro _; rfl
    | succ a ih =>
      intro ha
      have hsub : ((a + 1 : ℕ) : ℤ) - 1 = (a : ℤ) := by push_cast; ring
      rcases hEF ((a + 1 : ℕ) : ℤ) (by omega) (by omega) with h0 | h1
      · rw [FH_eq_of_E_zero _ (baseFiltration_firstQuadrant p R) (by omega) h0, hsub]
        exact ih (by omega)
      · rw [FH_eq_of_E_one_zero _ (baseFiltration_firstQuadrant p R) (by omega) h1, hsub]
        exact ih (by omega)
  rw [show (n : ℤ) - 1 = ((n - 1 : ℕ) : ℤ) by omega, hchain (n - 1) le_rfl] at hker
  -- the comparison
  let Φ' := baseFilteredHom R p (Umap φ) Φ δ h.w
  have inj1 : Function.Injective (Φ'.Emap 1 0 n) := by
    have hθ := faceCoef_comp_θ (R := R) φ hsurj hΩ0 n
    have hinj : Function.Injective (coefMap R n p (Umap φ) Φ δ h.w x₀ ≫
        θ φ hsurj n (δ.app _ x₀)).hom := by
      have := isIso_fibreMapOverBase_of_isPullback h (vertex0 x₀) (vertex0 (δ.app _ x₀))
        (vertex0_naturality δ x₀)
      have : IsIso (coefMap R n p (Umap φ) Φ δ h.w x₀) :=
        isIso_nH_of_isIso (R := R) n _
      exact (ConcreteCategory.bijective_of_isIso _).1
    have := injective_Emap_one_zero R n p (Umap φ) Φ δ h.w _ (θ φ hsurj n) hθ x₀ hconn
      hinj
    rwa [Nat.zero_add] at this
  have surj1 : Function.Surjective (Φ'.Emap 1 ((n + 1 : ℕ) : ℤ) (n + 1)) :=
    surjective_Emap_one_diag R p (Umap φ) Φ δ h.w (fun y => (hfp y).1) (fun w => (hfq w).1)
      (n + 1) (surjective_hcMap_of_epi R δ (n + 1) hδ)
  have hGH : FH (baseFiltration (Umap φ) R) 0 n = ⊥ := by
    have := subsingleton_Hc_of_NH R n (hPN n hn1)
    exact Subsingleton.elim _ _
  have hF := FH_zero_eq_bot_of_comparison' Φ' (baseFiltration_firstQuadrant p R)
    (baseFiltration_firstQuadrant _ R) n hn1 hEF hEG inj1 surj1 hGH
  rw [hF] at hker
  apply mono_homologyMap_of_injective_hcMap
  rw [← LinearMap.ker_eq_bot]
  exact hker

end General

/-! ### The first stage of the Tot tower -/

section Stage

open StableAdams.ArithmeticFractureSquare.Reedy.AffineResolution StableAdams.ArithmeticFractureSquare.Affine StableAdams.ArithmeticFractureSquare.MonadResolution
  StableAdams.ArithmeticFractureSquare.BKRational StableAdams.ArithmeticFractureSquare.Totalization StableAdams.ArithmeticFractureSquare.SimplicialModel.AffineFree
  StableAdams.ArithmeticFractureSquare.BKCompleteness

variable (Y : SSet.{u}) (y₀ : Y _⦋0⦌) {c : ℕ} (hc : 1 ≤ c)
  (hY : ∀ k ≤ c, Subsingleton ((moore (V Qu.{u} Y)).homology k))
include y₀ hc hY

/-- `H_a(Tot_0 Z; M) = 0` for `1 ≤ a ≤ c`. -/
theorem subsingleton_homology_tot0_stable (M : ModuleCat.{u} Qu.{u}) (a : ℕ) (ha1 : 1 ≤ a)
    (ha : a ≤ c) :
    Subsingleton ((((BKCompleteness.TotS 0).obj (ZQ Y)).chainComplex M).homology a) := by
  let e := BKCompleteness.tot0ModIso (LQ Y y₀)
  have hM : ∀ k ≤ c, Subsingleton ((moore ((LQ Y y₀).M 0)).homology k) := fun k hk =>
    normalized_zero_vanishing (R := Qu.{u}) y₀ (c := c) hY k hk
  have := hM 0 (by omega)
  have hU := subsingleton_homology_of_connected Qu.{u} (c + 1) (UM ((LQ Y y₀).M 0)) (zeroV _)
    (piZeroEquiv _).subsingleton (fun k hk v => by
      have := hM (k + 1) (by omega)
      exact (vertexEquiv _ k v).subsingleton) M a (by omega) (by omega)
  have e' := (asIso (SSet.homologyMap e.hom M a)).toLinearEquiv
  exact e'.toEquiv.subsingleton_congr.2 hU

end Stage

end StableAdams.ArithmeticFractureSquare.BKCompleteness.StageTwo
