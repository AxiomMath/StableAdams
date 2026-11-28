module

public import StableAdams.AlgebraicTopology.SimplicialSet.Homology.NormalizedChains.RelativePair
public import Mathlib.AlgebraicTopology.SimplicialSet.Homology.Relative
public import Mathlib.AlgebraicTopology.SimplicialSet.Monoidal
public import Mathlib.CategoryTheory.Monoidal.Mon
public import Mathlib.Combinatorics.Quiver.ReflQuiver
import Mathlib.CategoryTheory.EffectiveEpi.Comp
import Mathlib.CategoryTheory.ExtremalEpi
import Mathlib.Tactic.Lemma
import StableAdams.AlgebraicTopology.SerreSpectralSequence.FirstPage.SimplexTrivialization.Basic
import TauCeti.AlgebraicTopology.SimplicialSet.Homology.HomotopyInvariance
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Homotopy invariance of normalized relative homology

For a monomorphism `i : A ⟶ X`, `toNRel R i : C(X, A) ⟶ N(X)/N(A)` compares Mathlib's relative
simplicial chains `SSetPair.chainComplex` with the normalized relative chains; it is a natural
quasi-isomorphism (`quasiIso_toNRel`, `toNRel_naturality`). Consequently
(`homologyMap_nPairMap_eq_of_homotopy`) two maps of pairs `(X, A) ⟶ (Y, B)` related by a
homotopy `X × Δ[1] ⟶ Y` restricting to a homotopy `A × Δ[1] ⟶ B` induce the same map on the
homology of normalized relative chains.

The proof uses Tau Ceti's `SSetPair.Homotopy.congr_homologyMap`.
-/

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory Simplicial Opposite

universe u

namespace StableAdams.ArithmeticFractureSquare

namespace SimplicialModel

open SSet

variable (R : Type u) [CommRing R]

/-- The comparison `C(X, A) ⟶ N(X)/N(A)` of unnormalized and normalized relative chains. -/
noncomputable def toNRel {A X : SSet.{u}} (i : A ⟶ X) [Mono i] :
    (SSetPair.of i).chainComplex (ModuleCat.of R R) ⟶ nRel R i :=
  ((SSetPair.of i).isColimitCokernelCoforkChainComplex (ModuleCat.of R R)).desc
    (CokernelCofork.ofπ (X.toNormalizedChainComplex (ModuleCat.of R R) ≫ cokernel.π _) (by
      have h := toNormalizedChainComplex_normalizedChainComplexMap_assoc i (ModuleCat.of R R)
        (cokernel.π (normalizedChainComplexMap i (ModuleCat.of R R)))
      rw [cokernel.condition, comp_zero] at h
      exact h.symm))

@[reassoc]
lemma chainComplexπ_toNRel {A X : SSet.{u}} (i : A ⟶ X) [Mono i] :
    (SSetPair.of i).chainComplexπ (ModuleCat.of R R) ≫ toNRel R i =
      X.toNormalizedChainComplex (ModuleCat.of R R) ≫ (nPairSC R i).g :=
  ((SSetPair.of i).isColimitCokernelCoforkChainComplex (ModuleCat.of R R)).fac _
    WalkingParallelPair.one

/-- The comparison as a map of short exact sequences. -/
noncomputable def toNRelSC {A X : SSet.{u}} (i : A ⟶ X) [Mono i] :
    (SSetPair.of i).chainComplexShortComplex (ModuleCat.of R R) ⟶ nPairSC R i where
  τ₁ := A.toNormalizedChainComplex (ModuleCat.of R R)
  τ₂ := X.toNormalizedChainComplex (ModuleCat.of R R)
  τ₃ := toNRel R i
  comm₁₂ := toNormalizedChainComplex_normalizedChainComplexMap i (ModuleCat.of R R)
  comm₂₃ := (chainComplexπ_toNRel R i).symm

theorem quasiIso_toNRel {A X : SSet.{u}} (i : A ⟶ X) [Mono i] : QuasiIso (toNRel R i) :=
  HomologicalComplex.HomologySequence.quasiIso_τ₃ (toNRelSC R i)
    ((SSetPair.of i).shortExact_chainComplexShortComplex (ModuleCat.of R R))
    (nPairSC_shortExact R i)
    (inferInstance : QuasiIso (A.toNormalizedChainComplex (ModuleCat.of R R)))
    (inferInstance : QuasiIso (X.toNormalizedChainComplex (ModuleCat.of R R)))

/-- Naturality of the comparison in maps of pairs. -/
theorem toNRel_naturality {A X B Y : SSet.{u}} (i : A ⟶ X) [Mono i] (j : B ⟶ Y) [Mono j]
    (g : A ⟶ B) (f : X ⟶ Y) (w : g ≫ j = i ≫ f) :
    SSetPair.chainComplexMap (SSetPair.homMk (X := SSetPair.of i) (Y := SSetPair.of j) g f w)
        (ModuleCat.of R R) ≫ toNRel R j =
      toNRel R i ≫ (nPairMap (R := R) i j g f w).τ₃ := by
  rw [← cancel_epi ((SSetPair.of i).chainComplexπ (ModuleCat.of R R))]
  rw [← SSetPair.chainComplexπ_naturality_assoc, chainComplexπ_toNRel, chainComplexπ_toNRel_assoc]
  change chainComplexMap f (ModuleCat.of R R) ≫ Y.toNormalizedChainComplex (ModuleCat.of R R) ≫
      (nPairSC R j).g =
    X.toNormalizedChainComplex (ModuleCat.of R R) ≫ (nPairSC R i).g ≫
      (nPairMap (R := R) i j g f w).τ₃
  rw [π_nPairMap_τ₃, ← toNormalizedChainComplex_normalizedChainComplexMap_assoc]

/-- **Homotopy invariance of normalized relative homology.** -/
theorem homologyMap_nPairMap_eq_of_homotopy {A X B Y : SSet.{u}} (i : A ⟶ X) [Mono i]
    (j : B ⟶ Y) [Mono j] {g₀ g₁ : A ⟶ B} {f₀ f₁ : X ⟶ Y} (w₀ : g₀ ≫ j = i ≫ f₀)
    (w₁ : g₁ ≫ j = i ≫ f₁) (hA : A ⊗ Δ[1] ⟶ B) (hA₀ : ι₀ ≫ hA = g₀) (hA₁ : ι₁ ≫ hA = g₁)
    (hX : X ⊗ Δ[1] ⟶ Y) (hX₀ : ι₀ ≫ hX = f₀) (hX₁ : ι₁ ≫ hX = f₁)
    (hw : i ▷ Δ[1] ≫ hX = hA ≫ j) (n : ℕ) :
    HomologicalComplex.homologyMap (nPairMap (R := R) i j g₀ f₀ w₀).τ₃ n =
      HomologicalComplex.homologyMap (nPairMap (R := R) i j g₁ f₁ w₁).τ₃ n := by
  let φ₀ := SSetPair.homMk (X := SSetPair.of i) (Y := SSetPair.of j) g₀ f₀ w₀
  let φ₁ := SSetPair.homMk (X := SSetPair.of i) (Y := SSetPair.of j) g₁ f₁ w₁
  let H : SSetPair.Homotopy φ₀ φ₁ :=
    { left := mkHomotopy (f := g₀) (g := g₁) hA hA₀ hA₁
      right := mkHomotopy (f := f₀) (g := f₁) hX hX₀ hX₁
      w := hw }
  have hH := H.congr_homologyMap (ModuleCat.of R R) n
  have e₀ := congrArg (fun φ => HomologicalComplex.homologyMap φ n)
    (toNRel_naturality R i j g₀ f₀ w₀)
  have e₁ := congrArg (fun φ => HomologicalComplex.homologyMap φ n)
    (toNRel_naturality R i j g₁ f₁ w₁)
  simp only [HomologicalComplex.homologyMap_comp] at e₀ e₁
  have : IsIso (HomologicalComplex.homologyMap (toNRel R i) n) := by
    have := quasiIso_toNRel R i
    exact (quasiIsoAt_iff_isIso_homologyMap _ n).1 inferInstance
  rw [← cancel_epi (HomologicalComplex.homologyMap (toNRel R i) n), ← e₀, ← e₁]
  exact congrArg (· ≫ HomologicalComplex.homologyMap (toNRel R j) n) hH

end SimplicialModel

end StableAdams.ArithmeticFractureSquare
