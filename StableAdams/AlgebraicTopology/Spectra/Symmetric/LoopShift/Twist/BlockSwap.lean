module

public import StableAdams.AlgebraicTopology.Spectra.Symmetric.LoopShift.Twist.Basic
public import StableAdams.AlgebraicTopology.Spectra.Symmetric.Free.Smash.DayProductBraiding
import Mathlib.Tactic.Lemma
import StableAdams.AlgebraicTopology.Spectra.Symmetric.Free.Smash.Braiding
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The twist of `R² Z` is restriction along the free block swap of `F₂(C ∧ C)`

With `ffi := freeFreeIso 1 1 C C : F_1C ∧ F_1C ≅ F_2(C ∧ C)` and
`Ψ Z := phi ≫ pre ffi⁻¹ : R (R Z) ⟶ F_𝕊(F_2(C ∧ C), Z)`:

* `braid_F1C`: `β_{F_1C,F_1C} = ffi ≫ 𝕊⊙(blockSwap 1 1 C C) ≫ ffi⁻¹`;
* **`twist_conj`**: `twist Z ≫ Ψ Z = Ψ Z ≫ pre (𝕊⊙ blockSwap 1 1 C C)`: the twist of `R² Z` is,
  through `Ψ`, restriction along the free map on the block swap (label swap of `C ∧ C` with the
  transposition `β_{𝔪 1, 𝔪 1}` of `Σ_2`).
-/

open CategoryTheory MonoidalCategory MonoidalClosed

noncomputable section

namespace StableAdams.ConnectiveComplexKTheory.SymStab.TwistBlock

open StableAdams.AlgebraicPermutativeCategories.SimplicialSymmetricSpectra StableAdams.SectionedFibrationClassification.SymSp StableAdams.SectionedFibrationClassification.SymSp.ProjLevel StableAdams.SectionedFibrationClassification.SymStab
open StableAdams.ConnectiveComplexKTheory.SymStab StableAdams.ConnectiveComplexKTheory.SymStab.IhomComp StableAdams.ConnectiveComplexKTheory.SymStab.RTwist
open StableAdams.ConnectiveComplexKTheory.SymStab.FreeBraid StableAdams.ConnectiveComplexKTheory.SymStab.FreeBraidSp

local notation "𝕊" => SymmetricSequence.sphere

/-- `F_1C ∧ F_1C ≅ F_2(C ∧ C)`. -/
abbrev ffi : F1C ⊗ F1C ≅ (freeSpectrum (1 + 1)).obj (PointedSSet.circle ⊗ PointedSSet.circle) :=
  freeFreeIso 1 1 PointedSSet.circle PointedSSet.circle

/-- The free block swap of `F_2(C ∧ C)`. -/
abbrev bsw : (freeSpectrum (1 + 1)).obj (PointedSSet.circle ⊗ PointedSSet.circle) ⟶
    (freeSpectrum (1 + 1)).obj (PointedSSet.circle ⊗ PointedSSet.circle) :=
  (freeModuleFunctor 𝕊).map (blockSwap 1 1 PointedSSet.circle PointedSSet.circle)

lemma braid_F1C : (β_ F1C F1C).hom = ffi.hom ≫ bsw ≫ ffi.inv := by
  have h := braid_freeFreeIso 1 1 PointedSSet.circle PointedSSet.circle
  rw [← Category.assoc, Iso.eq_comp_inv]
  exact h

/-- `R (R Z) ⟶ F_𝕊(F_2(C ∧ C), Z)`. -/
def Ψ (Z : SymmetricSpectrum) :
    (ihom F1C).obj ((ihom F1C).obj Z) ⟶
      (ihom ((freeSpectrum (1 + 1)).obj (PointedSSet.circle ⊗ PointedSSet.circle))).obj Z :=
  phi F1C F1C Z ≫ (pre ffi.inv).app Z

/-- **The twist is restriction along the free block swap.** -/
theorem twist_conj (Z : SymmetricSpectrum) :
    (twist Z).hom ≫ Ψ Z = Ψ Z ≫ (pre bsw).app Z := by
  have e : (pre (β_ F1C F1C).hom).app Z ≫ (pre ffi.inv).app Z = (pre ffi.inv).app Z ≫ (pre bsw).app Z := by
    rw [← NatTrans.comp_app, ← NatTrans.comp_app, ← pre_map, ← pre_map, braid_F1C,
      Iso.inv_hom_id_assoc]
  simp only [twist, preBraid, Ψ, Iso.trans_hom, Iso.symm_hom, asIso_hom, asIso_inv, Category.assoc,
    IsIso.inv_hom_id_assoc]
  rw [e]

end StableAdams.ConnectiveComplexKTheory.SymStab.TwistBlock
