module

public import Mathlib.Combinatorics.Quiver.ReflQuiver
public import StableAdams.AlgebraicTopology.Spectra.Sequential.Truncation.Cofibrant
import Mathlib.Tactic.Lemma
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Sequential spectra with invertible structure maps

For a sequential spectrum `X` all of whose structure maps are isomorphisms (for example `Σ^∞ B`,
whose structure maps are identities), `isIso_ι_zero_f`: the comparison `Σ^∞ X_0 ⟶ X` (`ι 0 X`) is a
level isomorphism. `freeToSelf n X := freeTrunc n X ≫ ι n X : F̃_n X_n ⟶ X` is the comparison out of the
free spectrum on the `n`-th level.
-/

open CategoryTheory Limits MorphismProperty

namespace StableAdams.ConnectiveComplexKTheory.SymStab.Trunc

open StableAdams.GammaSpaceHomotopyTheory (Spectrum ptCircle PtSSet)
open StableAdams.SectionedFibrationClassification.SymSp StableAdams.SectionedFibrationClassification.SymSp.SeqFree
open StableAdams.AlgebraicPermutativeCategories.SimplicialSymmetricSpectra

/-- The levels of `Σ^∞ X_0 ⟶ X` are isomorphisms when the structure maps of `X` are. -/
lemma isIso_ι_zero_f (X : Spectrum.{0}) (h : ∀ m, IsIso (X.σ m)) : ∀ k, IsIso ((ι 0 X).f k)
  | 0 => by rw [ι_f_zero]; infer_instance
  | k + 1 => by
      have := isIso_ι_zero_f X h k
      have := h k
      change IsIso (PtSSet.smashMap (𝟙 ptCircle) ((ι 0 X).f k) ≫ X.σ k)
      have : IsIso (PtSSet.smashMap (𝟙 ptCircle) ((ι 0 X).f k)) :=
        ⟨⟨PtSSet.smashMap (𝟙 ptCircle) (inv ((ι 0 X).f k)), by
            rw [Spectrum.smashMap_id_comp, IsIso.hom_inv_id, smashMap_id_id],
          by rw [Spectrum.smashMap_id_comp, IsIso.inv_hom_id, smashMap_id_id]⟩⟩
      infer_instance

/-- The comparison `F̃_n X_n ⟶ X`. -/
def freeToSelf (n : ℕ) (X : Spectrum.{0}) : (seqFreeSpectrum n).obj (X.E n) ⟶ X :=
  freeTrunc n X ≫ ι n X

end StableAdams.ConnectiveComplexKTheory.SymStab.Trunc
