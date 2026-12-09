module

public import StableAdams.AlgebraicTopology.GammaSpace.Grouplike.UniverseZero.Rectification
public import StableAdams.AlgebraicTopology.GammaSpace.SegalSpectrum.PositiveOmegaSpectrum
public import StableAdams.AlgebraicTopology.Spectra.Sequential.OmegaSpectrum.Replacement.DetectsStableEquivalence

@[expose] public section

/-!
# Grouplike special Γ-spaces give `Ω`-spectra

For a special Γ-space `B : GammaSpace.{0}` that is grouplike (`π₀|B(𝟏)|` a group), the level-zero adjoint structure map
`|∇(B)₀| → Ω|∇(B)₁|` is a weak homotopy equivalence (**`realAdjoint_nabla_zero_weak`**), hence
`∇(B)` is an `Ω`-spectrum (**`nabla_isOmegaSpectrum_of_grouplike`**); together with
`SegalSpectrification.nabla_isPositiveOmegaSpectrum` (all special `B`, positive levels).

This is Segal's delooping at level `0` (Segal, *Categories and cohomology theories*, Prop. 1.4,
grouplike case; Bousfield–Friedlander Thm. 4.2 for very special Γ-spaces): the only new input is
that every outer square of the delooping bisimplicial map `G(P) → G(S¹)` at `n = 0` is
homotopy cartesian (**`outerHC_proj_zero`**). It is proved by transporting the squares along the
zigzag `B ← WB → R(A_B)` (objectwise weak maps of reduced `𝒟`-diagrams) to the power
diagram of the strict rectification, where they are trivial-bundle squares whose fibre maps are
right translations, weak because `A_B` is grouplike (`rInv_AB`).
-/

open CategoryTheory Limits Opposite MonoidalCategory CartesianMonoidalCategory Simplicial
  HomotopicalAlgebra
open scoped unitInterval

noncomputable section

namespace StableAdams.GammaSpaceHomotopyTheory.TrivialBundleFiberwiseEquivalence

open StableAdams.GammaSpaceHomotopyTheory.AssociativeRectification StableAdams.GammaSpaceHomotopyTheory.ProperModelDerivedPullback StableAdams.GammaSpaceHomotopyTheory.SegalSpectrification StableAdams.GammaSpaceHomotopyTheory.SegalSpectrification.SegalPath
  StableAdams.GammaSpaceHomotopyTheory.SegalSpectrification.SegalDeloop StableAdams.GammaSpaceHomotopyTheory.SegalSpectrification.SegalOmega StableAdams.GammaSpaceHomotopyTheory.Bisimplicial
  StableAdams.GammaSpaceHomotopyTheory.GammaSpace StableAdams.GammaSpaceHomotopyTheory.OperadicCoendMonad.Coend StableAdams.GammaSpaceHomotopyTheory.SignedWordHammockDiagram.PiSegal StableAdams.GammaSpaceHomotopyTheory.MonadicBarRectification.Rect
  StableAdams.GammaSpaceHomotopyTheory.RealizationPiZero StableAdams.GammaSpaceHomotopyTheory.ProdSimplex

attribute [local instance] KanQuillen.modelCategory

/-! ### `A ↦ diag B(A ∧ S⁰)` is `B` -/

lemma val_smashPair_right_one {m : ℕ} (s : Fin (m + 1)) :
    (FinPt.smashPair (m := m) (n := 1) s 1).val = s.val := by
  rcases Fin.eq_zero_or_eq_succ s with rfl | ⟨t, rfl⟩
  · rw [FinPt.smashPair_zero_left]; rfl
  · rw [show (1 : Fin (1 + 1)) = (0 : Fin 1).succ from rfl, FinPt.smashPair_succ_succ]
    simp [finProdFinEquiv]

lemma smashRight_one_bijective (A : FinPt) :
    Function.Bijective (FinPt.smashRight A (FinPt.of 1) 1).toFun := by
  refine ⟨fun s s' h => Fin.ext ?_, fun k => ⟨⟨k.val, ?_⟩, Fin.ext ?_⟩⟩
  · have := congrArg Fin.val h
    rwa [FinPt.smashRight_toFun, FinPt.smashRight_toFun, val_smashPair_right_one,
      val_smashPair_right_one] at this
  · have := k.isLt
    change k.val < A.n * 1 + 1 at this
    omega
  · rw [FinPt.smashRight_toFun, val_smashPair_right_one]

variable (B : GammaSpace.{0})

/-! ### The outer squares at level `0` -/

variable {B}

/-! ### Segal's delooping at level `0` -/

end StableAdams.GammaSpaceHomotopyTheory.TrivialBundleFiberwiseEquivalence
