module

public import StableAdams.AlgebraicTopology.Spectra.Homology.KunnethSmashSequence
import Mathlib.RingTheory.SimpleRing.Principal
import Mathlib.Tactic.TypeStar
import StableAdams.AlgebraicTopology.Spectra.Homology.LongExactSequence.EilenbergMacLaneCoefficients
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The exact source row of the field Künneth map

For `k = ZMod p` (every prime `p`, including `p = 2`) and every spectrum `F`:

* **`lmap_exact`**: a summandwise map of direct sums of exact sequences is exact;
* **`srcLes_*`**: the source row `⨁ⱼ H_{•-j}(−; k) ⊗ H_j(F; k)` of the long exact sequence of `f : S ⟶ E` is exact
  (`les_exact_*`, flatness over the field `k`).
-/

open CategoryTheory Limits MonoidalCategory HomotopicalAlgebra TensorProduct MonObj

set_option backward.isDefEq.respectTransparency false

attribute [-instance] CategoryTheory.catToReflQuiver

noncomputable section

namespace StableAdams.ConnectiveComplexKTheory.FieldKun

open StableAdams.AlgebraicPermutativeCategories.SimplicialSymmetricSpectra StableAdams.SectionedFibrationClassification.SymStab StableAdams.ConnectiveComplexKTheory.SymStab StableAdams.ConnectiveComplexKTheory.ModStab
open StableAdams.MonoidalStableHomotopyCategory StableAdams.SectionedFibrationClassification.CWedge StableAdams.SymmetricMonoidalLocalization.DerivedSymmetric StableAdams.AlgebraicPermutativeCategories.CoefProduct
open StableAdams.AlgebraicPermutativeCategories.CoefProduct.Ho StableAdams.AlgebraicPermutativeCategories.CoefProduct.Spec StableAdams.PLocalPicardGroup.InvertibleSpectra
open StableAdams.AlgebraicPermutativeCategories.CoefProduct.CofBdry

/-- **Summandwise maps of exact sequences are exact.** -/
theorem lmap_exact {R I : Type*} [CommRing R] [DecidableEq I] {M N P : I → Type*} [∀ i, AddCommGroup (M i)]
    [∀ i, Module R (M i)] [∀ i, AddCommGroup (N i)] [∀ i, Module R (N i)] [∀ i, AddCommGroup (P i)]
    [∀ i, Module R (P i)] (f : ∀ i, M i →ₗ[R] N i) (g : ∀ i, N i →ₗ[R] P i) (h : ∀ i, Function.Exact (f i) (g i)) :
    Function.Exact (DirectSum.lmap f) (DirectSum.lmap g) := by
  rw [LinearMap.exact_iff, DirectSum.ker_lmap, DirectSum.range_lmap]
  congr 1
  congr 1
  funext i
  exact LinearMap.exact_iff.1 (h i)

variable (p : ℕ) [Fact p.Prime]

local notation "k" => ZMod p

theorem hH_G (i : ℤ) {X Y : SymmetricSpectrum} (g : X ⟶ Y) : (hH p i (G g) : H k i X → H k i Y) = hmapA k i g := by
  funext x
  exact hH_qmap p i g x

theorem exact_incl_bdry {a c : ℤ} (h : a = c + 1) {S E : SymmetricSpectrum} (f : S ⟶ E) :
    Function.Exact (hmapA k a (incl f)) (hbdryL p h (δH f)) := by
  subst h
  have e : (hbdryL p (rfl : c + 1 = c + 1) (δH f) : _ → _) = hcofBdry (HA k) c f := by
    funext x
    exact hbdryL_apply p _ _ x
  rw [e]
  exact les_exact_cone k c f

theorem exact_bdry_map {a c : ℤ} (h : a = c + 1) {S E : SymmetricSpectrum} (f : S ⟶ E) :
    Function.Exact (hbdryL p h (δH f)) (hmapA k c f) := by
  subst h
  have e : (hbdryL p (rfl : c + 1 = c + 1) (δH f) : _ → _) = hcofBdry (HA k) c f := by
    funext x
    exact hbdryL_apply p _ _ x
  rw [e]
  exact les_exact_source k c f

/-! ### The exact source row -/

section Src

variable {S E : SymmetricSpectrum} (f : S ⟶ E) (F : SymmetricSpectrum)

theorem rT_exact {M N P : Type} [AddCommGroup M] [Module k M] [AddCommGroup N] [Module k N] [AddCommGroup P]
    [Module k P] (Q : Type) [AddCommGroup Q] [Module k Q] {u : M →ₗ[k] N} {v : N →ₗ[k] P} (h : Function.Exact u v) :
    Function.Exact (LinearMap.rTensor Q u) (LinearMap.rTensor Q v) :=
  Module.Flat.rTensor_exact Q h

theorem srcLes_target (n : ℤ) :
    Function.Exact (tmapH p n F (G (cofRep.map f))) (tmapH p n F (G (incl f))) := by
  refine lmap_exact _ _ fun j => rT_exact p _ ?_
  rw [hH_G, hH_G]
  exact les_exact_target k (n - j) f

theorem srcLes_cone (b : ℤ) :
    Function.Exact (tmapH p (b + 1) F (G (incl f))) (tbdry p b F (δH f)) := by
  refine lmap_exact _ _ fun j => rT_exact p _ ?_
  rw [hH_G]
  exact exact_incl_bdry p _ f

theorem srcLes_source (b : ℤ) :
    Function.Exact (tbdry p b F (δH f)) (tmapH p b F (G f)) := by
  refine lmap_exact _ _ fun j => rT_exact p _ ?_
  rw [hH_G]
  exact exact_bdry_map p _ f

end Src

end StableAdams.ConnectiveComplexKTheory.FieldKun
