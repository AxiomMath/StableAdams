module

public import StableAdams.AlgebraicTopology.Postnikov.FiniteTower
public import StableAdams.AlgebraicTopology.SerreSpectralSequence.Abutment
import Mathlib.Algebra.Order.Star.Int
import StableAdams.AlgebraicTopology.SerreSpectralSequence.EdgeMap.MappingPathHomology
import StableAdams.AlgebraicTopology.LocalCoefficient.SerreFibration.ConnectedCover
import StableAdams.AlgebraicTopology.Localization.HomologyCriterion.UniquelyDivisibleAcyclic
import StableAdams.AlgebraicTopology.Localization.Acyclicity.SimpleAcyclic
import TauCeti.AlgebraicTopology.Singular.Cubical.Based.Retraction
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# `R`-acyclicity of a simply connected space with uniquely `ℓ`-divisible homotopy

* `isZero_total_of_page`: in a Serre fibration `p : X → B` over a path-connected base with
  path-connected fibre `F` over `b₀`, `H_n(X; R) = 0` when `H_n(B; R) = 0` and `H_b(F; R) = 0` for
  `1 ≤ b ≤ n` (every `E²` term of total degree `n` vanishes, so the Serre filtration of `H_n(X; R)`
  collapses to `0`);
* `isZero_homology_succ_of_bijective`: for `Z` path connected of pointed CW type, simply
  connected, with `ℓ •` bijective on every `π_{k+2}(Z)`, `H_{n+1}(Z; R) = 0` (the connected-cover
  fibration `Z⟨n+2⟩ → M_u → P_{n+1}Z`: `(n+1)`-connected fibre, `R`-acyclic base).
-/

open CategoryTheory Limits AlgebraicTopology HomotopicalAlgebra
open StableAdams.ArithmeticFractureSquare.Telescope StableAdams.ArithmeticFractureSquare.PostnikovTower StableAdams.ArithmeticFractureSquare.ConnectedCover
  StableAdams.ArithmeticFractureSquare.SerreSS StableAdams.ArithmeticFractureSquare.SerreSingularTransport StableAdams.ArithmeticFractureSquare.Serre StableAdams.ArithmeticFractureSquare.PostnikovFibers
  SSet.modelCategoryQuillen StableAdams.GammaSpaceHomotopyTheory.KanQuillen StableAdams.ArithmeticFractureSquare.FilteredSpectral StableAdams.ArithmeticFractureSquare.SimpleRAcyclic
open scoped Topology Topology.Homotopy

universe u

noncomputable section

namespace StableAdams.ArithmeticFractureSquare.SerreLocal

section Collapse

variable (R : Type u) [CommRing R] {X B : TopCat.{u}} (p : X ⟶ B)
  [Fibration (TopCat.toSSet.map p)] [PathConnectedSpace B]

omit [Fibration (TopCat.toSSet.map p)] [PathConnectedSpace B] in
/-- Vanishing of a whole second-page diagonal implies vanishing of its abutment. -/
theorem isZero_total_of_secondPage_diagonal (n : ℕ)
    (hE : ∀ a : ℕ, a ≤ n → ∀ e : E (serreFiltration R p) 1 (a : ℤ) n, e = 0) :
    IsZero (mathlibH R X n) := by
  have hFQ := serreFiltration_firstQuadrant R p
  have hstep : ∀ a : ℕ, a ≤ n →
      FH (serreFiltration R p) (a : ℤ) n ≤ FH (serreFiltration R p) ((a : ℤ) - 1) n := fun a ha =>
    FH_le_of_E_eq_zero hFQ (n + 1) a n (by push_cast; omega)
      (by push_cast; omega) (E_eq_zero_of_le (by omega) (hE a ha))
  have hall : ∀ a : ℕ, a ≤ n → FH (serreFiltration R p) (a : ℤ) n = ⊥ := by
    intro a
    induction a with
    | zero =>
      intro ha
      rw [eq_bot_iff, ← FH_neg hFQ (show ((0 : ℕ) : ℤ) - 1 < 0 by norm_num) n]
      exact hstep 0 ha
    | succ a ih =>
      intro ha
      rw [eq_bot_iff, ← ih (by omega)]
      have := hstep (a + 1) ha
      rwa [show ((a + 1 : ℕ) : ℤ) - 1 = (a : ℤ) by push_cast; ring] at this
  have htop := FH_top hFQ n
  rw [hall n le_rfl] at htop
  have hs : Subsingleton (singH R X n) :=
    ⟨fun x y => by
      have hx : x ∈ (⊥ : Submodule R (singH R X n)) := htop ▸ Submodule.mem_top
      have hy : y ∈ (⊥ : Submodule R (singH R X n)) := htop ▸ Submodule.mem_top
      rw [Submodule.mem_bot] at hx hy
      rw [hx, hy]⟩
  have : Subsingleton (mathlibH R X n) :=
    (abutmentEquiv R X n).toEquiv.subsingleton_congr.1 hs
  exact ModuleCat.isZero_of_subsingleton _

/-- **Collapse of the Serre filtration in one total degree.** -/
theorem isZero_total_of_page (b₀ : B) [PathConnectedSpace (p.hom ⁻¹' {b₀})] (n : ℕ)
    (hB : IsZero (mathlibH R B n))
    (hF : ∀ b : ℕ, 1 ≤ b → b ≤ n → IsZero (mathlibH R (fiberTop p b₀) b)) :
    IsZero (mathlibH R X n) := by
  -- every `E²_{a, n-a}` vanishes
  have hE : ∀ a : ℕ, a ≤ n → ∀ e : E (serreFiltration R p) 1 (a : ℤ) n, e = 0 := by
    intro a ha
    rcases Nat.lt_or_ge a n with h | h
    · obtain ⟨c, hc⟩ : ∃ c, n - a = c + 1 := ⟨n - a - 1, by omega⟩
      have hz : ∀ e : serrePage R p 1 a (c + 1), e = 0 :=
        serrePage_one_eq_zero_of_coef R p
          (isZero_NH_fibre_of_isZero R p b₀ c (hF (c + 1) (by omega) (by omega)))
      exact E_zero_congr rfl (by omega) hz
    · obtain rfl : a = n := le_antisymm ha h
      exact serrePage_bottom_eq_zero R p b₀ a hB
  exact isZero_total_of_secondPage_diagonal R p n hE

end Collapse

variable (R : Type u) [CommRing R] (ℓ : ℕ) [Fact ℓ.Prime] (hℓ : (ℓ : R) = 0)
  (hunit : ∀ n : ℕ, ¬ ℓ ∣ n → IsUnit (n : R))

variable {Z : Type u} [TopologicalSpace Z] [PathConnectedSpace Z] {z₀ : Z}
  (hZ : HasPointedCWType Z z₀) (hab : ∀ a b : π_ 1 Z z₀, a * b = b * a)

include hℓ hunit hZ in
/-- **`H_{n+1}(Z; R) = 0`** for `Z` with `ℓ`-bijective `π₁` (abelianized) and `π_{k+2}`. -/
theorem isZero_homology_succ_of_bijective
    (h1 : Function.Bijective (fun x : PiOneAb Z z₀ hab => ℓ • x))
    (hbij : ∀ k : ℕ, Function.Bijective (fun x : Additive (π_ (k + 2) Z z₀) => ℓ • x)) (n : ℕ) :
    IsZero (mathlibH R (TopCat.of Z) (n + 1)) := by
  -- the base `P_{n+1}Z` is `R`-acyclic
  have hP := isZero_reduced_P_of_bijective R ℓ hℓ hunit hZ hab h1 (n + 1) (by omega)
    (fun k _ => hbij k)
  let p := totProjTop hZ hab n
  have := isKanFibration_toSSet_map p (isSerreFibration_totProj hZ hab n)
  have := pathConnectedSpace_P hZ hab (n + 1)
  have : PathConnectedSpace (p.hom ⁻¹' {base hZ hab (n + 1)}) := pathConnectedSpace_Cov hZ hab n
  have hconn : ∀ i < n + 2, Subsingleton (HomotopyGroup (Fin i) (Cov hZ hab n) (covBase hZ hab n)) :=
    fun i hi => subsingleton_homotopyGroup_Cov_lt hZ hab n _ i hi
  have hT : IsZero (mathlibH R (TopCat.of (Tot hZ hab n)) (n + 1)) :=
    isZero_total_of_page R p (base hZ hab (n + 1)) (n + 1)
      (isZero_succ_of_reduced R _ hP n)
      (fun b hb hbn => TauCeti.isZero_singularHomologyFunctor_of_subsingleton_homotopyGroup
        (X := fiberTop p (base hZ hab (n + 1))) (x := covBase hZ hab n) hconn R (by omega) (by omega))
  have hiso := isIso_singularHomology_map_mappingPathConst (TopCat.ofHom (unit hZ hab (n + 1)))
    R (n + 1)
  exact hT.of_iso (@asIso _ _ _ _ _ hiso)

end StableAdams.ArithmeticFractureSquare.SerreLocal
