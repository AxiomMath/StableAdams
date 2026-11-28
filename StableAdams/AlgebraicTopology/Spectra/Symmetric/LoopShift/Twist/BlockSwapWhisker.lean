module

public import StableAdams.AlgebraicTopology.Spectra.Symmetric.Free.Relabel
public import StableAdams.AlgebraicTopology.Spectra.Symmetric.LoopShift.Twist.BlockSwap
import Mathlib.Tactic.Lemma
import StableAdams.AlgebraicTopology.Spectra.Symmetric.Free.Relabel.WhiskerRight
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The twist block swap after whiskering by `F_n L`

With `A = C ∧ C`, `ffi₂ = freeFreeIso (1+1) n A L : F_2 A ∧ F_n L ≅ F_{2+n}(A ∧ L)` and
the transposition `β_{𝔪 1,𝔪 1} ▷ 𝔪 n` of the first two of `2 + n` coordinates:

* `bsw_eq`: `bsw = F_2(β_{C,C}) ≫ 𝕊⊙ relabel β_{𝔪 1,𝔪 1}` (`blockSwap_eq`);
* **`bsw_whisker`**: `(bsw ▷ F_n L) ≫ ffi₂ = ffi₂ ≫ F_{2+n}(β_{C,C} ▷ L) ≫ 𝕊⊙ relabel (τ n)`
  (`freeFreeIso_natural`, `relabel_whisker`);
* **`homEquiv_bsw_level`**: for every `g : F_{2+n}(A ∧ L) ⟶ Z`, the adjunct of
  `F_{2+n}(β_{C,C} ▷ L) ≫ 𝕊⊙ relabel (τ n) ≫ g` is `(β_{C,C} ▷ L) ≫ adj g ≫ Z(τ n)`: through `ffi₂`,
  precomposition with `bsw ▷ F_n L` is the circle swap followed by the action of the transposition
  `τ n ∈ Σ_{2+n}` on `Z_{2+n}`.
-/

open CategoryTheory MonoidalCategory Limits

noncomputable section

namespace StableAdams.ConnectiveComplexKTheory.SymStab.TwistLevel

open StableAdams.AlgebraicPermutativeCategories.SimplicialSymmetricSpectra StableAdams.SectionedFibrationClassification.SymSp StableAdams.ConnectiveComplexKTheory.SymStab
open StableAdams.ConnectiveComplexKTheory.SymStab.FreeBraid StableAdams.ConnectiveComplexKTheory.SymStab.Relabel
open StableAdams.ConnectiveComplexKTheory.SymStab.RelabelWhisker

local notation "𝔪" => FiniteBijection.mk
local notation "𝕊" => SymmetricSequence.sphere
local notation "C" => PointedSSet.circle

lemma bsw_eq : TwistBlock.bsw = (freeSpectrum (1 + 1)).map (β_ C C).hom ≫
    (freeModuleFunctor 𝕊).map (relabel (β_ (𝔪 1) (𝔪 1)).hom (C ⊗ C)) := by
  rw [TwistBlock.bsw, blockSwap_eq, Functor.map_comp]
  rfl

set_option maxHeartbeats 4000000 in
/-- **The twist block swap whiskered by `F_n L`.** -/
theorem bsw_whisker (n : ℕ) (L : PointedSSet.{0}) :
    (TwistBlock.bsw ▷ (freeSpectrum n).obj L) ≫ (freeFreeIso (1 + 1) n (C ⊗ C) L).hom =
      (freeFreeIso (1 + 1) n (C ⊗ C) L).hom ≫ (freeSpectrum (1 + 1 + n)).map ((β_ C C).hom ▷ L) ≫
        (freeModuleFunctor 𝕊).map (relabel ((β_ (𝔪 1) (𝔪 1)).hom ▷ 𝔪 n) ((C ⊗ C) ⊗ L)) := by
  have hN := freeFreeIso_natural (1 + 1) n (β_ C C).hom (𝟙 L)
  rw [CategoryTheory.Functor.map_id, MonoidalCategory.tensorHom_id, MonoidalCategory.tensorHom_id] at hN
  have hR := relabel_whisker (β_ (𝔪 1) (𝔪 1)).hom n (C ⊗ C) L
  rw [bsw_eq]
  have hc : ((freeSpectrum (1 + 1)).map (β_ C C).hom ≫
      (freeModuleFunctor 𝕊).map (relabel (β_ (𝔪 1) (𝔪 1)).hom (C ⊗ C))) ▷ (freeSpectrum n).obj L =
      ((freeSpectrum (1 + 1)).map (β_ C C).hom ▷ (freeSpectrum n).obj L) ≫
        ((freeModuleFunctor 𝕊).map (relabel (β_ (𝔪 1) (𝔪 1)).hom (C ⊗ C)) ▷ (freeSpectrum n).obj L) :=
    comp_whiskerRight _ _ _
  exact (congrArg (· ≫ (freeFreeIso (1 + 1) n (C ⊗ C) L).hom) hc).trans ((Category.assoc _ _ _).trans
    ((congrArg (_ ≫ ·) hR).trans ((Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ _) hN).trans (Category.assoc _ _ _)))))

/-- **Adjunct form at level `2 + n`.** -/
theorem homEquiv_bsw_level (n : ℕ) (L : PointedSSet.{0}) {Z : SymmetricSpectrum}
    (g : (freeSpectrum (1 + 1 + n)).obj ((C ⊗ C) ⊗ L) ⟶ Z) :
    (freeSpectrumAdj (1 + 1 + n)).homEquiv _ _ ((freeSpectrum (1 + 1 + n)).map ((β_ C C).hom ▷ L) ≫
        (freeModuleFunctor 𝕊).map (relabel ((β_ (𝔪 1) (𝔪 1)).hom ▷ 𝔪 n) ((C ⊗ C) ⊗ L)) ≫ g) =
      ((β_ C C).hom ▷ L) ≫ (freeSpectrumAdj (1 + 1 + n)).homEquiv _ _ g ≫
        Z.X.functor.map ((β_ (𝔪 1) (𝔪 1)).hom ▷ 𝔪 n) :=
  ((freeSpectrumAdj (1 + 1 + n)).homEquiv_naturality_left _ _).trans
    (congrArg (((β_ C C).hom ▷ L) ≫ ·) (homEquiv_relabel _ _ g))

end StableAdams.ConnectiveComplexKTheory.SymStab.TwistLevel
