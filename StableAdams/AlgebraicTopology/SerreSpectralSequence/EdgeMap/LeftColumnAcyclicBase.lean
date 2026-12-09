module

public import StableAdams.AlgebraicTopology.SerreSpectralSequence.Abutment
import Mathlib.Algebra.Order.Star.Int
import StableAdams.AlgebraicTopology.SerreSpectralSequence.EdgeMap.AcyclicFiberKanFibration
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The left-column edge is injective over an acyclic base

Ingredient of `proof-simple-r-acyclic-space-homotopy` (the connected-cover step): for a Serre
fibration `F → E → B` over a path-connected base, with path-connected fibre over `b₀`, trivial
monodromy on `H_n(F; R)`, `H_{n+1}(B; R) = 0` and `H_b(F; R) = 0` for `1 ≤ b < n`, the fibre
inclusion `H_n(F; R) ⟶ H_n(E; R)` is injective (`injective_hcMap_fibreInclChains`); in particular
`H_n(E; R) = 0` forces `H_n(F; R) = 0` (`isZero_fibre_of_isZero_total`).

Route. The fibre inclusion factors as
`H_n(F) ↠ H_n(F)_{π₁} ≅ E²_{0,n} ↠ E^∞_{0,n} ≅ F_0H_n(E) ⊆ H_n(E)`
(`SerreSS.serre_left_edge_factor_coinv`). Trivial monodromy makes the first map injective. The
edge `E²_{0,n} ↠ E^∞_{0,n}` is injective when every incoming differential has zero source
(`FilteredSpectral` generic lemma `leftEdgeProj_injective`): the sources are
`E²_{r+1, n-r}`, which vanish for `n - r ≥ 1` because the twisted coefficients `ℋ_{n-r}` vanish,
and for `r = n` because the bottom row `E²_{n+1,0} ≅ H_{n+1}(B; R)` vanishes.

This is the "only the term `(0,n)`; no differential hits `(0,n)`" part of the proof record,
weakened in nothing: the off-column positions in total degree `n` need not vanish for the
injectivity used.
-/

open CategoryTheory Limits Simplicial HomotopicalAlgebra AlgebraicTopology

universe u

noncomputable section

namespace StableAdams.ArithmeticFractureSquare.SimpleRAcyclic

open StableAdams.ArithmeticFractureSquare.FilteredSpectral

/-! ### Generic: the left edge of a first-quadrant filtration -/

section Filtered

variable {R : Type u} [Ring R] {C : ChainComplex (ModuleCat.{u} R) ℕ} {Fl : Filtration C}

/-- Vanishing of a page transported along equalities of indices. -/
theorem E_zero_congr {r : ℕ} {a a' : ℤ} {m m' : ℕ} (ha : a = a') (hm : m = m')
    (h : ∀ e : E Fl r a m, e = 0) : ∀ e : E Fl r a' m', e = 0 := by
  subst ha
  subst hm
  exact h

/-- **One step of the left edge is injective** when the source of the incoming differential
`d_{r+1} : E^{r+1}_{r+1, n+1} ⟶ E^{r+1}_{0,n}` vanishes. -/
theorem stageMap_zero_succ_injective (hF : FirstQuadrant Fl) {r n : ℕ}
    (hvan : ∀ e : E Fl r ((0 : ℤ) + (r + 1)) (n + 1), e = 0) :
    Function.Injective
      (stageMap hF (r := r) (s := r + 1) (a := 0) (n := n) (by omega) (by omega)) := by
  rw [← LinearMap.ker_eq_bot, eq_bot_iff]
  intro e he
  obtain ⟨x, hx, rfl⟩ := mkE_surjective Fl e
  rw [LinearMap.mem_ker, stageMap_mkE] at he
  have h2 := congrArg (nextPageEquiv Fl r 0 n) he
  rw [nextPageEquiv_mkE, map_zero, Submodule.Quotient.mk_eq_zero] at h2
  obtain ⟨w, hw⟩ := h2
  rw [hvan w, map_zero] at hw
  rw [Submodule.mem_bot]
  exact hw.symm

theorem stageMap_zero_self (hF : FirstQuadrant Fl) {r n : ℕ} (h0 : (0 : ℤ) ≤ r) :
    stageMap hF (r := r) (s := r) (a := 0) (n := n) h0 le_rfl = LinearMap.id := by
  ext ⟨x, hx⟩
  rfl

theorem stageMap_zero_comp (hF : FirstQuadrant Fl) {r s t n : ℕ} (h0 : (0 : ℤ) ≤ r)
    (hrs : r ≤ s) (hst : s ≤ t) :
    stageMap hF (r := s) (s := t) (a := 0) (n := n) (by omega) hst ∘ₗ
        stageMap hF (r := r) (s := s) (a := 0) (n := n) h0 hrs =
      stageMap hF (r := r) (s := t) (a := 0) (n := n) h0 (hrs.trans hst) := by
  ext ⟨x, hx⟩
  rfl

/-- **The left edge `E²_{0,n} ↠ E^∞_{0,n}` is injective** when the sources `E²_{r+1,n+1}` of
all incoming differentials (`1 ≤ r ≤ n`) vanish. -/
theorem leftEdgeProj_injective (hF : FirstQuadrant Fl) (n : ℕ)
    (hvan : ∀ r : ℕ, 1 ≤ r → r ≤ n → ∀ e : E Fl 1 ((r : ℤ) + 1) (n + 1), e = 0) :
    Function.Injective (leftEdgeProj hF n) := by
  have key : ∀ s : ℕ, (hs : 1 ≤ s) → s ≤ n + 1 → Function.Injective
      (stageMap hF (r := 1) (s := s) (a := 0) (n := n) (by norm_num) hs) := by
    intro s hs
    induction s, hs using Nat.le_induction with
    | base =>
      intro _
      rw [stageMap_zero_self]
      exact Function.injective_id
    | succ s hs ih =>
      intro hsn
      rw [← stageMap_zero_comp hF (r := 1) (s := s) (t := s + 1) (by omega) hs (by omega)]
      refine (stageMap_zero_succ_injective hF ?_).comp (ih (by omega))
      exact E_zero_congr (by ring) rfl
        (E_eq_zero_of_le (by omega) (hvan s hs (by omega)))
  exact key (n + 1) (by omega) le_rfl

end Filtered

/-! ### The Serre fibre edge -/

section Serre

open SSet.modelCategoryQuillen StableAdams.GammaSpaceHomotopyTheory.KanQuillen StableAdams.ArithmeticFractureSquare.SimplicialFiltration
  StableAdams.ArithmeticFractureSquare.SimplicialModel StableAdams.ArithmeticFractureSquare.SerreSingularTransport StableAdams.ArithmeticFractureSquare.SerreSS

variable (R : Type u) [CommRing R] {X B : TopCat.{u}} (p : X ⟶ B)
  [Fibration (TopCat.toSSet.map p)]

/-- Positive acyclicity of the fibre over `b₀` in one degree propagates to every vertex fibre of
`Sing p` over a path-connected base. -/
theorem isZero_NH_fibre_of_isZero [PathConnectedSpace B] (b₀ : B) (c : ℕ)
    (h : IsZero (mathlibH R (fiberTop p b₀) (c + 1))) (y : (TopCat.toSSet.obj B) _⦋0⦌) :
    IsZero (NH R (c + 1) (fibre (TopCat.toSSet.map p) y : SSet.{u})) :=
  h.of_iso ((nHIso R (c + 1) (fibreIso y _ rfl)).symm ≪≫
    (monodromy R (c + 1) p (PathConnectedSpace.somePath b₀ (TopCat.toSSetObj₀Equiv y))).symm ≪≫
      abutmentIso R (fiberTop p b₀) (c + 1))

/-- `E²_{a,b} = 0` when the coefficients `ℋ_b` vanish at every vertex. -/
theorem serrePage_one_eq_zero_of_coef {a b : ℕ}
    (hC : ∀ y : (TopCat.toSSet.obj B) _⦋0⦌,
      IsZero (NH R b (fibre (TopCat.toSSet.map p) y : SSet.{u})))
    (e : serrePage R p 1 a b) : e = 0 := by
  have : Subsingleton ((twistedChains R b (TopCat.toSSet.map p)).X a) := by
    refine ⟨fun x y => DFinsupp.ext fun σ => ?_⟩
    have := ModuleCat.subsingleton_of_isZero (hC (vertex0 σ.1))
    exact Subsingleton.elim _ _
  have := subsingleton_Hc_of_subsingleton_X R
    (C := twistedChains R b (TopCat.toSSet.map p)) a
  exact (serreSecondPage R p a b).injective (Subsingleton.elim _ _)

variable [PathConnectedSpace B]

/-- The bottom row `E²_{m,0} ≅ H_m(B; R)` vanishes when `H_m(B; R) = 0`. -/
theorem serrePage_bottom_eq_zero (b₀ : B) [PathConnectedSpace (p.hom ⁻¹' {b₀})] (m : ℕ) (hB : IsZero (mathlibH R B m))
    (e : E (serreFiltration R p) 1 (m : ℤ) m) : e = 0 := by
  have hbij := (serre_bottom_row_of_fibres R p (fun y => isIso_εN_fibre R p b₀ y) m).1
  have : Subsingleton (singH R B m) :=
    (abutmentEquiv R B m).toEquiv.subsingleton_congr.2 (ModuleCat.subsingleton_of_isZero hB)
  exact hbij.1 (Subsingleton.elim _ _)

/-- **No differential hits `E²_{0,n}`**: under the hypotheses, the left edge
`E²_{0,n} ↠ E^∞_{0,n}` is injective. -/
theorem leftEdgeProj_injective_serre (b₀ : B) [PathConnectedSpace (p.hom ⁻¹' {b₀})] (n : ℕ) (hB : IsZero (mathlibH R B (n + 1)))
    (hF : ∀ b : ℕ, 1 ≤ b → b < n → IsZero (mathlibH R (fiberTop p b₀) b)) :
    Function.Injective (leftEdgeProj (serreFiltration_firstQuadrant R p) n) := by
  refine leftEdgeProj_injective _ n fun r hr hrn => ?_
  rcases Nat.lt_or_ge r n with h | h
  · obtain ⟨c, hc⟩ : ∃ c, n - r = c + 1 := ⟨n - r - 1, by omega⟩
    have hz : ∀ e : serrePage R p 1 (r + 1) (c + 1), e = 0 :=
      serrePage_one_eq_zero_of_coef R p
        (isZero_NH_fibre_of_isZero R p b₀ c (hF (c + 1) (by omega) (by omega)))
    exact E_zero_congr (by push_cast; ring) (by omega) hz
  · have hrn' : r = n := le_antisymm hrn h
    subst hrn'
    have hz := serrePage_bottom_eq_zero R p b₀ (r + 1) hB
    exact E_zero_congr (by push_cast; ring) rfl hz

/-- **The fibre inclusion is injective on `H_n`** for a Serre fibration over a path-connected
base with path-connected fibre over `b₀`, trivial monodromy on `H_n(p⁻¹ b₀; R)`,
`H_{n+1}(B; R) = 0` and `H_b(p⁻¹ b₀; R) = 0` for `1 ≤ b < n`. -/
theorem injective_hcMap_fibreInclChains (b₀ : B) [PathConnectedSpace (p.hom ⁻¹' {b₀})] (n : ℕ)
    (htriv : ∀ γ : Path b₀ b₀, (monodromy R n p γ).hom = 𝟙 _)
    (hB : IsZero (mathlibH R B (n + 1)))
    (hF : ∀ b : ℕ, 1 ≤ b → b < n → IsZero (mathlibH R (fiberTop p b₀) b)) :
    Function.Injective (hcMap (fibreInclChains R p b₀) n) := by
  rw [serre_left_edge_factor_coinv R n p b₀]
  have hrel : coinvRel R n p b₀ = ⊥ := by
    rw [eq_bot_iff, coinvRel, Submodule.span_le]
    rintro _ ⟨γ, h, rfl⟩
    rw [htriv γ]
    simp
  have hq : Function.Injective (coinvRel R n p b₀).mkQ := by
    rw [← LinearMap.ker_eq_bot, Submodule.ker_mkQ, hrel]
  have hE : Function.Injective (coinvEdge R n p b₀) := by
    unfold coinvEdge
    simp only [LinearMap.coe_comp, LinearEquiv.coe_coe]
    exact Subtype.val_injective.comp ((LinearEquiv.injective _).comp
      ((leftEdgeProj_injective_serre R p b₀ n hB hF).comp (LinearEquiv.injective _)))
  simp only [LinearMap.coe_comp, LinearEquiv.coe_coe]
  exact hE.comp (hq.comp (LinearEquiv.injective _))

/-- **`H_n(E; R) = 0` forces `H_n(p⁻¹ b₀; R) = 0`** under the hypotheses of
`injective_hcMap_fibreInclChains`. -/
theorem isZero_fibre_of_isZero_total (b₀ : B) [PathConnectedSpace (p.hom ⁻¹' {b₀})] (n : ℕ)
    (htriv : ∀ γ : Path b₀ b₀, (monodromy R n p γ).hom = 𝟙 _)
    (hB : IsZero (mathlibH R B (n + 1)))
    (hF : ∀ b : ℕ, 1 ≤ b → b < n → IsZero (mathlibH R (fiberTop p b₀) b))
    (hX : IsZero (mathlibH R X n)) :
    IsZero (mathlibH R (fiberTop p b₀) n) := by
  have hXs : Subsingleton (singH R X n) :=
    (abutmentEquiv R X n).toEquiv.subsingleton_congr.2 (ModuleCat.subsingleton_of_isZero hX)
  have hFs : Subsingleton (singH R (fiberTop p b₀) n) :=
    ⟨fun a b => injective_hcMap_fibreInclChains R p b₀ n htriv hB hF (Subsingleton.elim _ _)⟩
  have : Subsingleton (mathlibH R (fiberTop p b₀) n) :=
    (abutmentEquiv R (fiberTop p b₀) n).toEquiv.subsingleton_congr.1 hFs
  exact ModuleCat.isZero_of_subsingleton _

end Serre

end StableAdams.ArithmeticFractureSquare.SimpleRAcyclic
