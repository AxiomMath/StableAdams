module

public import StableAdams.AlgebraicTopology.SerreSpectralSequence.Abutment
import Mathlib.Algebra.Order.Star.Int
import StableAdams.AlgebraicTopology.SerreSpectralSequence.EdgeMap.LeftColumnAcyclicBase
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The fibre of a homology equivalence is acyclic

Ingredient of `proof-simply-connected-r-homology-homotopy-comparison` (the Serre-sequence
paragraph). For a Serre fibration `F → E → B` over a path-connected base, with path-connected
fibre over `b₀` and trivial monodromy on every `H_n(F; R)`, if `p_* : H_n(E; R) → H_n(B; R)` is
bijective in every degree, then `H_n(F; R) = 0` for every `n ≥ 1`
(`isZero_fibre_of_bijective`).

Route (that of the proof record). Induct on the first positive degree `q` with
`H_q(F; R) ≠ 0`. The fibre inclusion factors through `E²_{0,q} ↠ E^∞_{0,q} ⊆ H_q(E)`. Among the
incoming differentials into `(0,q)`, those with source in rows `1 … q-1` have zero source
(`H_b(F) = 0` there), and the last one, `d_{q+1}` out of the bottom row `E_{q+1,0}`, vanishes
because every bottom-row class is permanent: `p_*` is onto in degree `q + 1`, so the permanent
part of `E²_{q+1,0}` is everything (`drIn_zero_eq_zero_of_perm`, a chain-level computation).
With trivial monodromy the fibre inclusion is therefore injective on `H_q`. Its image lies in
`F_0H_q(E) ⊆ F_{q-1}H_q(E) = ker p_*`, and `p_*` is injective in degree `q`, so `H_q(F) = 0`.
-/

open CategoryTheory Limits Simplicial HomotopicalAlgebra AlgebraicTopology

universe u

noncomputable section

namespace StableAdams.ArithmeticFractureSquare.SimplyConnectedRComparison

open StableAdams.ArithmeticFractureSquare.FilteredSpectral StableAdams.ArithmeticFractureSquare.SimpleRAcyclic

/-! ### Generic: a permanent bottom row kills the last incoming differential -/

section Filtered

variable {R : Type u} [Ring R] {C : ChainComplex (ModuleCat.{u} R) ℕ} {Fl : Filtration C}

/-- **The differential `d_{n+1} : E^{n+1}_{n+1,0} ⟶ E^{n+1}_{0,n}` vanishes** when every class of
the bottom row `E²_{n+1,0}` is permanent (`n ≥ 1`). -/
theorem drIn_zero_eq_zero_of_perm (hF : FirstQuadrant Fl) {n : ℕ} (hn : 1 ≤ n)
    (hperm : permPart Fl hF (n + 1) = ⊤) (w : E Fl n ((0 : ℤ) + (n + 1)) (n + 1)) :
    drIn Fl n 0 n w = 0 := by
  obtain ⟨y, hy, rfl⟩ := mkE_surjective Fl w
  rw [drIn_mkE, mkE_eq_zero]
  have hy2 : y ∈ Zr Fl (1 + 1) (((n + 1 : ℕ) : ℤ)) (n + 1) := by
    refine ⟨?_, ?_⟩
    · rw [hF.F_top le_rfl]
      trivial
    · exact Fl.mono (by push_cast; omega) _ hy.2
  have hmem : mkE Fl y hy2 ∈ permPart Fl hF (n + 1) := by
    rw [hperm]
    trivial
  obtain ⟨z, hzF, hz, hzy⟩ := (mem_permPart_iff hF (n + 1) _).1 hmem
  rw [mkE_eq_iff] at hzy
  obtain ⟨u, hu, t, ⟨v, -, rfl⟩, hut⟩ := Submodule.mem_sup.mp hzy
  have hdz : dI C n z = 0 := hz
  have hddv : dI C n (dI C (n + 1) v) = 0 := dO_dI C (n + 1) v
  have hdOz : dO C (n + 1) z = 0 := hz
  have hdOdv : dO C (n + 1) (dI C (n + 1) v) = 0 := dO_dI C (n + 1) v
  have hyu : y = z - u - dI C (n + 1) v := by rw [sub_sub, hut]; abel
  have key : dI C n y = dI C n (-u) := by
    rw [hyu, map_sub, map_sub, hdz, hddv, map_neg]
    abel
  have hdu : dO C (n + 1) (-u) = dO C (n + 1) y := by
    rw [hyu, map_sub, map_sub, hdOz, hdOdv, map_neg]
    abel
  rw [key]
  refine Submodule.mem_sup_right ⟨-u, ⟨?_, ?_⟩, rfl⟩
  · exact neg_mem (Fl.F_congr (by push_cast; ring) hu.1)
  · rw [SetLike.mem_coe, Submodule.mem_comap, hdu]
    exact Fl.F_congr (by push_cast; ring) hy.2

/-- One step of the left edge, `E^{n+1}_{0,n} ⟶ E^{n+2}_{0,n}`, is injective when the incoming
differential vanishes identically. -/
theorem stageMap_zero_succ_injective_of_drIn (hF : FirstQuadrant Fl) {r n : ℕ}
    (hz : ∀ w : E Fl r ((0 : ℤ) + (r + 1)) (n + 1), drIn Fl r 0 n w = 0) :
    Function.Injective
      (stageMap hF (r := r) (s := r + 1) (a := 0) (n := n) (by omega) (by omega)) := by
  rw [← LinearMap.ker_eq_bot, eq_bot_iff]
  intro e he
  obtain ⟨x, hx, rfl⟩ := mkE_surjective Fl e
  rw [LinearMap.mem_ker, stageMap_mkE] at he
  have h2 := congrArg (nextPageEquiv Fl r 0 n) he
  rw [nextPageEquiv_mkE, map_zero, Submodule.Quotient.mk_eq_zero] at h2
  obtain ⟨w, hw⟩ := h2
  rw [hz w] at hw
  rw [Submodule.mem_bot]
  exact hw.symm

/-- **The left edge `E²_{0,n} ↠ E^∞_{0,n}` is injective** (`n ≥ 1`) when the sources
`E²_{r+1,n-r}` of the incoming differentials vanish for `1 ≤ r < n` and the bottom row
`E²_{n+1,0}` is permanent. -/
theorem leftEdgeProj_injective_of_perm (hF : FirstQuadrant Fl) (n : ℕ) (hn : 1 ≤ n)
    (hvan : ∀ r : ℕ, 1 ≤ r → r < n → ∀ e : E Fl 1 ((r : ℤ) + 1) (n + 1), e = 0)
    (hperm : permPart Fl hF (n + 1) = ⊤) :
    Function.Injective (leftEdgeProj hF n) := by
  have key : ∀ s : ℕ, (hs : 1 ≤ s) → s ≤ n → Function.Injective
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
        (FilteredSpectral.E_eq_zero_of_le (by omega) (hvan s hs (by omega)))
  have hlast := stageMap_zero_succ_injective_of_drIn hF (r := n) (n := n)
    (drIn_zero_eq_zero_of_perm hF hn hperm)
  unfold leftEdgeProj
  rw [← stageMap_zero_comp hF (r := 1) (s := n) (t := n + 1) (by omega) hn (by omega)]
  exact hlast.comp (key n hn le_rfl)

end Filtered

/-! ### The Serre fibre edge over a homology equivalence -/

section Serre

open SSet.modelCategoryQuillen StableAdams.GammaSpaceHomotopyTheory.KanQuillen StableAdams.ArithmeticFractureSquare.SimplicialFiltration
  StableAdams.ArithmeticFractureSquare.SimplicialModel StableAdams.ArithmeticFractureSquare.SerreSingularTransport StableAdams.ArithmeticFractureSquare.SerreSS

variable (R : Type u) [CommRing R] {X B : TopCat.{u}} (p : X ⟶ B)
  [Fibration (TopCat.toSSet.map p)] [PathConnectedSpace B]

/-- The left edge of the Serre spectral sequence is injective in degree `n ≥ 1` when the bottom
row `E²_{n+1,0}` is permanent and `H_b(p⁻¹ b₀; R) = 0` for `1 ≤ b < n`. -/
theorem leftEdgeProj_injective_serre_of_perm (b₀ : B) (n : ℕ) (hn : 1 ≤ n)
    (hperm : permPart _ (serreFiltration_firstQuadrant R p) (n + 1) = ⊤)
    (hF : ∀ b : ℕ, 1 ≤ b → b < n → IsZero (mathlibH R (fiberTop p b₀) b)) :
    Function.Injective (leftEdgeProj (serreFiltration_firstQuadrant R p) n) := by
  refine leftEdgeProj_injective_of_perm _ n hn (fun r hr hrn => ?_) hperm
  obtain ⟨c, hc⟩ : ∃ c, n - r = c + 1 := ⟨n - r - 1, by omega⟩
  have hz : ∀ e : serrePage R p 1 (r + 1) (c + 1), e = 0 :=
    serrePage_one_eq_zero_of_coef R p
      (isZero_NH_fibre_of_isZero R p b₀ c (hF (c + 1) (by omega) (by omega)))
  exact E_zero_congr (by push_cast; ring) (by omega) hz

/-- **The fibre inclusion is injective on `H_n`** (`n ≥ 1`) under trivial monodromy on
`H_n(p⁻¹ b₀; R)`, a permanent bottom row `E²_{n+1,0}` and `H_b(p⁻¹ b₀; R) = 0` for
`1 ≤ b < n`. -/
theorem injective_hcMap_fibreInclChains_of_perm (b₀ : B) [PathConnectedSpace (p.hom ⁻¹' {b₀})]
    (n : ℕ) (hn : 1 ≤ n) (htriv : ∀ γ : Path b₀ b₀, (monodromy R n p γ).hom = 𝟙 _)
    (hperm : permPart _ (serreFiltration_firstQuadrant R p) (n + 1) = ⊤)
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
      ((leftEdgeProj_injective_serre_of_perm R p b₀ n hn hperm hF).comp
        (LinearEquiv.injective _)))
  simp only [LinearMap.coe_comp, LinearEquiv.coe_coe]
  exact hE.comp (hq.comp (LinearEquiv.injective _))

/-- **Surjectivity of `p_*` makes the bottom row permanent**: if `p_* : H_n(X; R) ⟶ H_n(B; R)` is
onto, the permanent part of `E²_{n,0}` is everything. -/
theorem permPart_eq_top_of_surjective (b₀ : B) [PathConnectedSpace (p.hom ⁻¹' {b₀})] (n : ℕ)
    (hs : Function.Surjective (SSet.homologyMap (TopCat.toSSet.map p) (ModuleCat.of R R) n).hom) :
    permPart _ (serreFiltration_firstQuadrant R p) n = ⊤ := by
  obtain ⟨-, hbij, hrange, -⟩ := serre_bottom_row_mathlib R p b₀ n
  rw [LinearMap.range_eq_top.2 hs] at hrange
  refine Submodule.map_injective_of_injective hbij.1 ?_
  rw [← hrange, Submodule.map_top, LinearMap.range_eq_top.2 hbij.2]

/-- **`p_*` injective in degree `n`**, at the level of the normalized-chain model. -/
theorem injective_serreProj_Hmap (b₀ : B) [PathConnectedSpace (p.hom ⁻¹' {b₀})] (n : ℕ)
    (hi : Function.Injective (SSet.homologyMap (TopCat.toSSet.map p) (ModuleCat.of R R) n).hom) :
    Function.Injective ((serreProj R p).Hmap n) := by
  obtain ⟨h1, -⟩ := serre_bottom_row_mathlib R p b₀ n
  intro a b hab
  have h := congrArg (abutmentEquiv R B n) hab
  rw [h1, h1] at h
  exact (abutmentEquiv R X n).injective (hi h)

/-- **The fibre of a homology equivalence is acyclic.** For a Kan fibration `Sing p` over a
path-connected base with path-connected fibre over `b₀` and trivial monodromy on every
`H_n(p⁻¹ b₀; R)`, if `p_*` is bijective on `H_n(-; R)` for every `n`, then
`H_n(p⁻¹ b₀; R) = 0` for every `n ≥ 1`. -/
theorem isZero_fibre_of_bijective (b₀ : B) [PathConnectedSpace (p.hom ⁻¹' {b₀})]
    (htriv : ∀ (n : ℕ) (γ : Path b₀ b₀), (monodromy R n p γ).hom = 𝟙 _)
    (hbij : ∀ n : ℕ,
      Function.Bijective (SSet.homologyMap (TopCat.toSSet.map p) (ModuleCat.of R R) n).hom) :
    ∀ n : ℕ, 1 ≤ n → IsZero (mathlibH R (fiberTop p b₀) n) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro hn
    have hinj := injective_hcMap_fibreInclChains_of_perm R p b₀ n hn (htriv n)
      (permPart_eq_top_of_surjective R p b₀ (n + 1) (hbij (n + 1)).2)
      (fun b hb hbn => ih b hbn hb)
    have hH := injective_serreProj_Hmap R p b₀ n (hbij n).1
    have hker := (serre_bottom_row R p b₀ n).2.2.2
    have hzero : ∀ h, hcMap (fibreInclChains R p b₀) n h = 0 := by
      intro h
      rw [← serre_left_edge R p b₀ n h]
      set y := leftEdgeEquiv (serreFiltration_firstQuadrant R p) n
        (leftEdgeProj (serreFiltration_firstQuadrant R p) n
          (HFtoE (serreFiltration R p) 1 0 n (fibreToHF0 R p b₀ n h)))
      have hy : (y : singH R X n) ∈ serreFH R p ((n : ℤ) - 1) n :=
        FH_mono (by omega) n y.2
      rw [← hker, LinearMap.mem_ker] at hy
      exact hH (hy.trans (map_zero _).symm)
    have hFs : Subsingleton (singH R (fiberTop p b₀) n) :=
      ⟨fun a b => hinj ((hzero a).trans (hzero b).symm)⟩
    have : Subsingleton (mathlibH R (fiberTop p b₀) n) :=
      (abutmentEquiv R (fiberTop p b₀) n).toEquiv.subsingleton_congr.1 hFs
    exact ModuleCat.isZero_of_subsingleton _

end Serre

end StableAdams.ArithmeticFractureSquare.SimplyConnectedRComparison
