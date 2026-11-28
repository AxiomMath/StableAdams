module

public import StableAdams.AlgebraicTopology.SimplicialSet.KanFibration.HomotopySequence
import Mathlib.Tactic.Lemma
import StableAdams.AlgebraicTopology.SimplicialSet.KanComplex.Contractible
import StableAdams.AlgebraicTopology.Spectra.Symmetric.StableEquivalence.Cofiber.OfTrivialCofiber
import StableAdams.AlgebraicTopology.Spectra.Symmetric.Cotensor.CircleFiber
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The five lemma for maps of Kan fibrations, at the base point

For Kan fibrations `p : E ⟶ B`, `p' : E' ⟶ B'` of Kan complexes and a commutative square
`fE ≫ p' = p ≫ fB`, if `fE` is bijective on all homotopy groups at `e` and the induced map of fibres
`fibreMap` is bijective on all homotopy groups at the fibre base point, then `fB` is bijective on every
positive homotopy group at `p e` (`bijective_base`; exactness `connecting_eq_one_iff`,
`mapπ_ι_eq_one_iff`, `mapπ_p_eq_one_iff`, `exists_eq_mapπ_mul_of_connecting_eq` and naturality
`mapπ_fibreMap_connecting`). `bijective_mapπ_zero_of_kanW`: weak maps are bijective on `π₀` at a vertex.
-/

open CategoryTheory Limits Simplicial HomotopicalAlgebra

noncomputable section

namespace StableAdams.ConnectiveComplexKTheory.SymStab.FibFive

open SSet SSet.modelCategoryQuillen StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.KanQuillen

lemma bijective_mapπ_zero_of_kanW {K L : SSet.{0}} [KanComplex K] [KanComplex L] (a : K ⟶ L)
    (h : KanW a) (x : K _⦋0⦌) : Function.Bijective (KanCx.mapπ (n := 0) a (rfl : a.app _ x = _)) :=
  (StableAdams.GammaSpaceHomotopyTheory.bijective_iff_of_conj (Milnor.π0Equiv x) (Milnor.π0Equiv _)
    (Milnor.π0Equiv_naturality a rfl)).2 h.1

variable {E B E' B' : SSet.{0}} {p : E ⟶ B} {p' : E' ⟶ B'} [Fibration p] [Fibration p']
  [KanComplex E] [KanComplex B] [KanComplex E'] [KanComplex B']
  {fE : E ⟶ E'} {fB : B ⟶ B'} (w : fE ≫ p' = p ≫ fB) (e : E _⦋0⦌)

include w in
lemma comm_p {k : ℕ} (z : KanCx.π E k e) :
    KanCx.mapπ p' rfl (KanCx.mapπ fE (rfl : fE.app _ e = _) z) =
      KanCx.mapπ fB (base_eq e w) (KanCx.mapπ p rfl z) := by
  rw [Milnor.mapπ_comp_apply fE p' rfl rfl rfl, Milnor.mapπ_comp_apply p fB rfl (base_eq e w) (base_eq e w)]
  exact congrFun (StableAdams.ConnectiveComplexKTheory.SymStab.mapπ_congr w _ _) z

include w in
lemma comm_ι {k : ℕ} (y : KanCx.π (fibre p (p.app _ e) : SSet.{0}) k (fibreBase p e)) :
    KanCx.mapπ fE (rfl : fE.app _ e = _) (KanCx.mapπ (fibre p (p.app _ e)).ι rfl y) =
      KanCx.mapπ (fibre p' (p'.app _ (fE.app _ e))).ι rfl
        (KanCx.mapπ (fibreMap p e p' w) (fibreMap_app_fibreBase w) y) := by
  have h1 : ((fibre p (p.app _ e)).ι ≫ fE).app _ (fibreBase p e) = fE.app _ e := rfl
  have h2 : (fibreMap p e p' w ≫ (fibre p' (p'.app _ (fE.app _ e))).ι).app _ (fibreBase p e) =
      fE.app _ e := rfl
  exact ((Milnor.mapπ_comp_apply (fibre p (p.app _ e)).ι fE rfl rfl h1 y).trans
    (congrFun (StableAdams.ConnectiveComplexKTheory.SymStab.mapπ_congr (fibreMap_ι w).symm h1 h2) y)).trans
    (Milnor.mapπ_comp_apply (fibreMap p e p' w) (fibre p' (p'.app _ (fE.app _ e))).ι
        (fibreMap_app_fibreBase w) rfl h2 y).symm

include w in
/-- **The five lemma at the base point.** -/
theorem bijective_base (hE : ∀ k, Function.Bijective (KanCx.mapπ (n := k) fE (rfl : fE.app _ e = _)))
    (hΦ : ∀ k, Function.Bijective (KanCx.mapπ (n := k) (fibreMap p e p' w) (fibreMap_app_fibreBase w)))
    (n : ℕ) : Function.Bijective (KanCx.mapπ (n := n + 1) fB (base_eq e w)) := by
  refine ⟨(injective_iff_map_eq_one (KanCx.mapπHom fB (base_eq e w) (n := n))).2 fun x hx => ?_,
    fun x' => ?_⟩
  · change KanCx.mapπ fB (base_eq e w) x = 1 at hx
    have h1 : KanCx.mapπ (fibreMap p e p' w) (fibreMap_app_fibreBase w) (connecting p e n x) =
        KanCx.mapπ (fibreMap p e p' w) (fibreMap_app_fibreBase w) 1 := by
      rw [mapπ_fibreMap_connecting, hx, connecting_one, KanCx.mapπ_one]
    have h2 : connecting p e n x = 1 := (hΦ n).1 h1
    obtain ⟨z, rfl⟩ := (connecting_eq_one_iff x).1 h2
    have h3 : KanCx.mapπ p' rfl (KanCx.mapπ fE (rfl : fE.app _ e = _) z) = 1 := by
      rw [comm_p w e, hx]
    obtain ⟨y', hy'⟩ := (mapπ_p_eq_one_iff _).1 h3
    obtain ⟨y, rfl⟩ := (hΦ (n + 1)).2 y'
    rw [← comm_ι w e] at hy'
    have h4 := (hE (n + 1)).1 hy'
    rw [← h4]
    exact (mapπ_p_eq_one_iff _).2 ⟨y, rfl⟩
  · obtain ⟨y, hy⟩ := (hΦ n).2 (connecting p' (fE.app _ e) n x')
    have h1 : KanCx.mapπ fE (rfl : fE.app _ e = _) (KanCx.mapπ (fibre p (p.app _ e)).ι rfl y) =
        KanCx.mapπ fE (rfl : fE.app _ e = _) 1 := by
      rw [comm_ι w e, hy, KanCx.mapπ_one]
      exact (mapπ_ι_eq_one_iff _).2 ⟨x', rfl⟩
    obtain ⟨x, rfl⟩ := (mapπ_ι_eq_one_iff y).1 ((hE n).1 h1)
    have hc : connecting p' (fE.app _ e) n (KanCx.mapπ fB (base_eq e w) x) =
        connecting p' (fE.app _ e) n x' := by
      rw [← mapπ_fibreMap_connecting w x, hy]
    have hz : ∃ z' : KanCx.π E' (n + 1) (fE.app _ e),
        x' = KanCx.mapπ p' rfl z' * KanCx.mapπ fB (base_eq e w) x := by
      cases n with
      | zero => exact exists_eq_mapπ_mul_of_connecting_eq x' _ hc.symm
      | succ m =>
        have h5 : connecting p' (fE.app _ e) (m + 1) (x' * (KanCx.mapπ fB (base_eq e w) x)⁻¹) = 1 := by
          change connectingHom (p := p') (e := fE.app _ e) m _ = 1
          rw [map_mul, map_inv]
          change connecting p' (fE.app _ e) (m + 1) x' *
            (connecting p' (fE.app _ e) (m + 1) (KanCx.mapπ fB (base_eq e w) x))⁻¹ = 1
          rw [hc, mul_inv_cancel]
        obtain ⟨z', hz'⟩ := (connecting_eq_one_iff _).1 h5
        exact ⟨z', by rw [hz', inv_mul_cancel_right]⟩
    obtain ⟨z', hz'⟩ := hz
    obtain ⟨z, rfl⟩ := (hE (n + 1)).2 z'
    refine ⟨KanCx.mapπ p rfl z * x, ?_⟩
    change KanCx.mapπHom fB (base_eq e w) (KanCx.mapπ p rfl z * x) = x'
    rw [map_mul, hz', comm_p w e]
    rfl

end StableAdams.ConnectiveComplexKTheory.SymStab.FibFive

namespace StableAdams.ConnectiveComplexKTheory.SymStab.FibFive

open SSet SSet.modelCategoryQuillen StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.KanQuillen StableAdams.ConnectiveComplexKTheory.SymStab.Deloop

section FibreId

variable {E B E' B' C₁ T₁ C₂ T₂ : SSet.{0}} {p : E ⟶ B} {p' : E' ⟶ B'} [Fibration p] [Fibration p']
  [KanComplex E] [KanComplex B] [KanComplex E'] [KanComplex B'] [KanComplex C₁] [KanComplex C₂]
  {fE : E ⟶ E'} {fB : B ⟶ B'} (w : fE ≫ p' = p ≫ fB)
  {fst₁ : C₁ ⟶ T₁} {snd₁ : C₁ ⟶ E} {f₁ : T₁ ⟶ B} (hpb₁ : IsPullback fst₁ snd₁ f₁ p) (hT₁ : IsTerminal T₁)
  {fst₂ : C₂ ⟶ T₂} {snd₂ : C₂ ⟶ E'} {f₂ : T₂ ⟶ B'} (hpb₂ : IsPullback fst₂ snd₂ f₂ p') (hT₂ : IsTerminal T₂)
  (fC : C₁ ⟶ C₂) (wC : fC ≫ snd₂ = snd₁ ≫ fE) (c : C₁ _⦋0⦌) (τ₁ : T₁ _⦋0⦌) (τ₂ : T₂ _⦋0⦌)

include hpb₁ hpb₂ hT₁ hT₂ wC in
/-- **The fibre map is the map of pullback corners**: bijective in every degree when `fC` is. -/
theorem fibreMap_bijective (hτ₁ : f₁.app _ τ₁ = p.app _ (snd₁.app _ c))
    (hτ₂ : f₂.app _ τ₂ = p'.app _ (fE.app _ (snd₁.app _ c)))
    (hC : ∀ k, Function.Bijective (KanCx.mapπ (n := k) fC (rfl : fC.app _ c = _))) (k : ℕ) :
    Function.Bijective (KanCx.mapπ (n := k) (fibreMap p (snd₁.app _ c) p' w)
      (fibreMap_app_fibreBase w)) := by
  let e := snd₁.app _ c
  let φ₁ := toFibre hpb₁ hT₁ e τ₁ hτ₁
  let φ₂ := toFibre hpb₂ hT₂ (fE.app _ e) τ₂ hτ₂
  have := isIso_toFibre hpb₁ hT₁ e τ₁ hτ₁
  have := isIso_toFibre hpb₂ hT₂ (fE.app _ e) τ₂ hτ₂
  let Φ := fibreMap p e p' w
  have l₁ : φ₁ ≫ (fibre p (p.app _ e)).ι = snd₁ := liftFibre_ι _ _ _
  have l₂ : φ₂ ≫ (fibre p' (p'.app _ (fE.app _ e))).ι = snd₂ := liftFibre_ι _ _ _
  have hφ₁ : φ₁.app _ c = fibreBase p e := by
    apply Subtype.ext
    change (φ₁ ≫ (fibre p (p.app _ e)).ι).app _ c = e
    rw [l₁]
  have hφ₂ : φ₂.app _ (fC.app _ c) = fibreBase p' (fE.app _ e) := by
    apply Subtype.ext
    change (φ₂ ≫ (fibre p' (p'.app _ (fE.app _ e))).ι).app _ (fC.app _ c) = fE.app _ e
    rw [l₂]
    exact ConcreteCategory.congr_hom (NatTrans.congr_app wC _) c
  have hsq : fC ≫ φ₂ = φ₁ ≫ Φ := by
    rw [← cancel_mono (fibre p' (p'.app _ (fE.app _ e))).ι, Category.assoc, Category.assoc,
      fibreMap_ι, l₂, ← Category.assoc, l₁, wC]
  have h₁ := Milnor.bijective_mapπ_of_iso (n := k) (asIso φ₁) hφ₁
  have h₂ := Milnor.bijective_mapπ_of_iso (n := k) (asIso φ₂) hφ₂
  have hcomp : ∀ a, KanCx.mapπ φ₂ hφ₂ (KanCx.mapπ (n := k) fC (rfl : fC.app _ c = _) a) =
      KanCx.mapπ Φ (fibreMap_app_fibreBase w) (KanCx.mapπ φ₁ hφ₁ a) := by
    intro a
    rw [Milnor.mapπ_comp_apply fC φ₂ rfl hφ₂ hφ₂, Milnor.mapπ_comp_apply φ₁ Φ hφ₁
      (fibreMap_app_fibreBase w) (by
        rw [NatTrans.comp_app, ConcreteCategory.comp_apply, hφ₁]; exact fibreMap_app_fibreBase w)]
    exact congrFun (StableAdams.ConnectiveComplexKTheory.SymStab.mapπ_congr hsq _ _) a
  have hR : Function.Bijective (KanCx.mapπ Φ (fibreMap_app_fibreBase w) ∘ KanCx.mapπ (n := k) φ₁ hφ₁) := by
    have : KanCx.mapπ Φ (fibreMap_app_fibreBase w) ∘ KanCx.mapπ (n := k) φ₁ hφ₁ =
        KanCx.mapπ φ₂ hφ₂ ∘ KanCx.mapπ (n := k) fC rfl := (funext hcomp).symm
    rw [this]; exact h₂.comp (hC k)
  exact (Function.Bijective.of_comp_iff _ h₁).1 hR

end FibreId

end StableAdams.ConnectiveComplexKTheory.SymStab.FibFive
