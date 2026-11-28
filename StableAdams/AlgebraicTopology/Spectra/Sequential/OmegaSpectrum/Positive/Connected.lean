module

public import StableAdams.AlgebraicTopology.Spectra.Sequential.OmegaSpectrum.Positive.Basic
public import StableAdams.AlgebraicTopology.GammaSpace.Spectrification.Naturality
import Mathlib.RingTheory.WittVector.IsPoly
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.ReduceModChar
import StableAdams.AlgebraicTopology.GammaSpace.SegalSpectrum.PositiveOmegaSpectrum
import StableAdams.Topology.Homotopy.HomotopyGroup.LoopMapWeakEquivalence
import StableAdams.AlgebraicTopology.GammaSpace.Spectrification.PreservesWeakEquivalences
import StableAdams.AlgebraicTopology.Spectra.Sequential.OmegaSpectrum.Positive.StableIffLevelEquivalence
import StableAdams.Topology.Homotopy.WeakHomotopyEquivalence.TwoOutOfThree
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Positive levels from level one, for connected positive `Ω`-spectra

* `bijective_homotopyGroupMap_of_pathPost`: if `Ω g` is a weak homotopy equivalence then `g` is
  bijective on every positive homotopy group at the basepoint (converse of
  `RelativeCategoryHammocks.LoopWeak.bijective_zerothMap_pathPost` / `bijective_pathPost_refl`);
* `isWeakHomotopyEquivalence_of_pathPost`: between path-connected spaces, `g` is a weak homotopy
  equivalence when `Ω g` is;
* `subsingleton_zerothHomotopy_of_vertex`: a simplicial set with at most one vertex has
  path-connected realization; `subsingleton_nabla_vertex`: `∇(B)ₙ` has one vertex for `n ≥ 1`;
* `levelWeak_pos_of_one`: a map of positive `Ω`-spectra whose levels `n ≥ 1` are reduced is weak
  in every level `n ≥ 1` as soon as it is weak in level `1`;
* `stable_one_iff_level_one`: for special `A`, `∇((u_A)_𝟏)` is a stable weak equivalence **iff**
  its level-`1` map `∇(A_𝟏)₁ → ∇((G_A^s)_𝟏)₁` is a weak equivalence.
-/

open CategoryTheory Limits Simplicial
open scoped Topology Topology.Homotopy unitInterval

universe u

noncomputable section

namespace StableAdams.GammaSpaceHomotopyTheory.PositiveLevelStableEquivalence

open StableAdams.GammaSpaceHomotopyTheory.SegalSpectrification StableAdams.GammaSpaceHomotopyTheory.SegalSpectrification.CoherentGamma StableAdams.GammaSpaceHomotopyTheory.ParametrizedSpectrification StableAdams.GammaSpaceHomotopyTheory.GroupCompletionFunctor
  StableAdams.GammaSpaceHomotopyTheory.Spectrum StableAdams.GammaSpaceHomotopyTheory.PuncturedCellRetraction.LoopSpaceHomotopyGroupShift StableAdams.GammaSpaceHomotopyTheory.RelativeCategoryHammocks.LoopWeak RealizationPiZero

section Top

variable {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]

/-- **Loop maps detect positive homotopy groups at the basepoint.** -/
theorem bijective_homotopyGroupMap_of_pathPost (g : C(X, Y)) {x : X} {y : Y} (hg : g x = y)
    (h : IsWeakHomotopyEquivalence (pathPost g hg)) (k : ℕ) :
    Function.Bijective (homotopyGroupMap (Fin (k + 1)) g x) := by
  rw [← bijective_hgMap_iff g hg]
  cases k with
  | zero =>
    have hcomm : (unitFinEquiv y ∘ pathComponentsEquiv y) ∘ zerothMap (pathPost g hg) =
        hgMap (N := Fin 1) g hg ∘ (unitFinEquiv x ∘ pathComponentsEquiv x) := by
      funext a
      simp only [Function.comp_apply]
      rw [pathComponentsEquiv_natural, unitFinEquiv_natural]
    have h2 : Function.Bijective (hgMap (N := Fin 1) g hg ∘
        (unitFinEquiv x ∘ pathComponentsEquiv x)) := by
      rw [← hcomm]
      exact ((unitFinEquiv y).bijective.comp (pathComponentsEquiv y).bijective).comp h.1
    exact (Function.Bijective.of_comp_iff _
      ((unitFinEquiv x).bijective.comp (pathComponentsEquiv x).bijective)).1 h2
  | succ k =>
    have h0 := h.2 k (Path.refl x)
    rw [← bijective_hgMap_iff (pathPost g hg) (pathPost_refl g hg)] at h0
    have hcomm : (loopShiftMulEquiv k y) ∘ hgMap (pathPost g hg) (pathPost_refl g hg) =
        hgMap g hg ∘ (loopShiftMulEquiv k x) := funext (loopShiftMulEquiv_natural k g hg)
    have h2 : Function.Bijective (hgMap (N := Fin (k + 2)) g hg ∘ (loopShiftMulEquiv k x)) := by
      rw [← hcomm]
      exact (loopShiftMulEquiv k y).bijective.comp h0
    exact (Function.Bijective.of_comp_iff _ (loopShiftMulEquiv k x).bijective).1 h2

/-- **Between path-connected spaces, `g` is a weak homotopy equivalence when `Ω g` is.** -/
theorem isWeakHomotopyEquivalence_of_pathPost [Subsingleton (ZerothHomotopy X)]
    [Subsingleton (ZerothHomotopy Y)] (g : C(X, Y)) {x : X} {y : Y} (hg : g x = y)
    (h : IsWeakHomotopyEquivalence (pathPost g hg)) : IsWeakHomotopyEquivalence g := by
  refine ⟨⟨fun a b _ => Subsingleton.elim a b, fun b => ⟨ZerothHomotopy.mk x,
    Subsingleton.elim _ _⟩⟩, fun k x' => ?_⟩
  have hj : Joined x x' :=
    Quotient.exact (Subsingleton.elim (ZerothHomotopy.mk x) (ZerothHomotopy.mk x'))
  exact bijective_homotopyGroupMap_of_path (k + 1) g hj.somePath
    (bijective_homotopyGroupMap_of_pathPost g hg h k)

end Top

/-- A simplicial set with at most one vertex has path-connected realization. -/
lemma subsingleton_zerothHomotopy_of_vertex (K : SSet.{u}) [Subsingleton (K _⦋0⦌)] :
    Subsingleton (ZerothHomotopy |K|) := by
  refine ⟨fun a b => (piZeroRealizationEquiv K).injective ?_⟩
  obtain ⟨x, hx⟩ := SSet.π₀.mk_surjective (piZeroRealizationEquiv K a)
  obtain ⟨y, hy⟩ := SSet.π₀.mk_surjective (piZeroRealizationEquiv K b)
  rw [← hx, ← hy, Subsingleton.elim x y]

/-- `∇(B)ₙ` has a single vertex for `n ≥ 1`. -/
lemma subsingleton_nabla_vertex (B : GammaSpace.{u}) (m : ℕ) :
    Subsingleton ((PtSSet.toSSet.obj ((nablaFunctor.obj B).E (m + 1))) _⦋0⦌) :=
  B.subsingleton_of_n_eq_zero (X := (sphere (m + 1)).obj (Opposite.op ⦋0⦌))
    (by simp [FinPt.smashObj, circle]) _

/-- **Level `n ≥ 1` to level `n + 1`** for a map of positive `Ω`-spectra with path-connected
realized levels. -/
theorem levelWeak_succ {E F : Spectrum.{u}} (hE : IsPositiveOmegaSpectrum E)
    (hF : IsPositiveOmegaSpectrum F)
    (hcE : ∀ n, 1 ≤ n → Subsingleton (ZerothHomotopy |PtSSet.toSSet.obj (E.E n)|))
    (hcF : ∀ n, 1 ≤ n → Subsingleton (ZerothHomotopy |PtSSet.toSSet.obj (F.E n)|))
    (f : E ⟶ F) (n : ℕ) (hn : 1 ≤ n)
    (hf : SSetW.IsWeakEquivalence (PtSSet.toSSet.map (f.f n))) :
    SSetW.IsWeakEquivalence (PtSSet.toSSet.map (f.f (n + 1))) := by
  have hf' : IsWeakHomotopyEquivalence (realMap f n).f := hf
  have hsq : (F.realAdjoint n).comp (realMap f n).f =
      (pathPost (realMap f (n + 1)).f (realMap f (n + 1)).map_pt).comp (E.realAdjoint n) := by
    ext e t
    exact realStruct_naturality f n e t
  have hcomp : IsWeakHomotopyEquivalence
      ((pathPost (realMap f (n + 1)).f (realMap f (n + 1)).map_pt).comp (E.realAdjoint n)) := by
    rw [← hsq]
    exact (hF n hn).comp hf'
  have hloop := (IsWeakHomotopyEquivalence.comp_iff_right (hE n hn)).1 hcomp
  have := hcE (n + 1) (by omega)
  have := hcF (n + 1) (by omega)
  exact isWeakHomotopyEquivalence_of_pathPost _ _ hloop

/-- **Positive levels from level `1`.** -/
theorem levelWeak_pos_of_one {E F : Spectrum.{u}} (hE : IsPositiveOmegaSpectrum E)
    (hF : IsPositiveOmegaSpectrum F)
    (hcE : ∀ n, 1 ≤ n → Subsingleton (ZerothHomotopy |PtSSet.toSSet.obj (E.E n)|))
    (hcF : ∀ n, 1 ≤ n → Subsingleton (ZerothHomotopy |PtSSet.toSSet.obj (F.E n)|))
    (f : E ⟶ F) (h1 : SSetW.IsWeakEquivalence (PtSSet.toSSet.map (f.f 1))) :
    ∀ n, 1 ≤ n → SSetW.IsWeakEquivalence (PtSSet.toSSet.map (f.f n)) := by
  intro n hn
  induction n, hn using Nat.le_induction with
  | base => exact h1
  | succ n hn ih => exact levelWeak_succ hE hF hcE hcF f n hn ih

/-- The realized positive levels of `∇(B)` are path-connected. -/
lemma nabla_connected (B : GammaSpace.{u}) (n : ℕ) (hn : 1 ≤ n) :
    Subsingleton (ZerothHomotopy |PtSSet.toSSet.obj ((nablaFunctor.obj B).E n)|) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have := subsingleton_nabla_vertex B m
  exact subsingleton_zerothHomotopy_of_vertex _

/-- **(R4-i) at `𝟏` as a single level-`1` statement**: for special `A`, `∇((u_A)_𝟏)` is a stable
weak equivalence iff its level-`1` map is a weak equivalence. -/
theorem stable_one_iff_level_one (A : SpecialGamma.{u}) :
    IsStableWeakEquivalence (nablaFunctor.map (shiftNat (unitG A.obj) (FinPt.of 1))) ↔
      SSetW.IsWeakEquivalence (PtSSet.toSSet.map
        ((nablaFunctor.map (shiftNat (unitG A.obj) (FinPt.of 1))).f 1)) := by
  rw [stable_one_iff_pos]
  refine ⟨fun h => h 1 le_rfl, fun h => levelWeak_pos_of_one
    (nabla_isPositiveOmegaSpectrum _ (shift_isSpecial A.obj A.property (FinPt.of 1)))
    (nabla_isPositiveOmegaSpectrum _ (shift_isSpecial _ (Lsp.obj A).property (FinPt.of 1)))
    (nabla_connected _) (nabla_connected _) _ h⟩

end StableAdams.GammaSpaceHomotopyTheory.PositiveLevelStableEquivalence
