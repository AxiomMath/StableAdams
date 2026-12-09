module

public import StableAdams.AlgebraicTopology.Spectra.Symmetric.Free.Relabel
import Mathlib.Tactic.Lemma
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Enriched restriction along free relabellings

For an automorphism `σ : 𝔪 k ⟶ 𝔪 k` and the free relabelling `r = 𝕊⊙ relabel σ K : F_k K ⟶ F_k K`:

* `rl σ K`, `act σ Z`: the relabelling and the action typed in `freeSpectrum`/`evSpectrum`;
* `homEquiv_symm_rl`: free adjuncts of `u ≫ Z(σ)` are `rl σ A ≫` the adjunct of `u`.
-/

open CategoryTheory MonoidalCategory MonoidalClosed Limits Opposite

noncomputable section

namespace StableAdams.ConnectiveComplexKTheory.SymStab.EnrichedRelabel

open StableAdams.AlgebraicPermutativeCategories.SimplicialSymmetricSpectra StableAdams.SectionedFibrationClassification.SymSp StableAdams.SectionedFibrationClassification.SymSp.ProjLevel
open StableAdams.ConnectiveComplexKTheory.SymStab StableAdams.ConnectiveComplexKTheory.SymStab.Relabel

local notation "𝔪" => FiniteBijection.mk
local notation "𝕊" => SymmetricSequence.sphere

/-- The free relabelling as an endomorphism of `F_k K` (typed in `freeSpectrum`). -/
abbrev rl {k : ℕ} (σ : 𝔪 k ⟶ 𝔪 k) (K : PointedSSet.{0}) : (freeSpectrum k).obj K ⟶ (freeSpectrum k).obj K :=
  (freeModuleFunctor 𝕊).map (relabel σ K)

/-- The symmetric-group action on `Z_k`, typed in `evSpectrum`. -/
abbrev act {k : ℕ} (σ : 𝔪 k ⟶ 𝔪 k) (Z : SymmetricSpectrum) : (evSpectrum k).obj Z ⟶ (evSpectrum k).obj Z :=
  Z.X.functor.map σ

/-- Free adjuncts of a post-composition with the action. -/
lemma homEquiv_symm_rl {k : ℕ} (σ : 𝔪 k ⟶ 𝔪 k) (A : PointedSSet.{0}) {Z : SymmetricSpectrum}
    (u : A ⟶ (evSpectrum k).obj Z) :
    ((freeSpectrumAdj k).homEquiv _ _).symm (u ≫ act σ Z) =
      rl σ A ≫ ((freeSpectrumAdj k).homEquiv _ _).symm u := by
  refine (Equiv.symm_apply_eq _).mpr ?_
  exact ((congrArg (· ≫ act σ Z) (Equiv.apply_symm_apply _ u)).symm.trans
    (homEquiv_relabel σ A _).symm)

end StableAdams.ConnectiveComplexKTheory.SymStab.EnrichedRelabel
