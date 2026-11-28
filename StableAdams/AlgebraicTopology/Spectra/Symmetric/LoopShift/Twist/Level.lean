module

public import StableAdams.AlgebraicTopology.Spectra.Symmetric.Cotensor.Level
public import StableAdams.AlgebraicTopology.Spectra.Symmetric.LoopShift.Twist.BlockSwap
import StableAdams.AlgebraicTopology.Spectra.Symmetric.Cotensor.FreeEndomorphismRestriction
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The twist of `R (R Z)` at level `n`

`R = F_𝕊(F_1C, -)`. Through `Ψ Z : R (R Z) ⟶ F_𝕊(F_2(C ∧ C), Z)` and the level identification
`cotLevelIso : [F_2(C ∧ C), Z]_n ≅ Map_*(C ∧ C, Z_{2+n})`, the twist automorphism of `R (R Z)`
is, at level `n`, postcomposition with the transposition `τ n = β_{𝔪 1,𝔪 1} ▷ 𝔪 n ∈ Σ_{2+n}` acting on
`Z_{2+n}` followed by precomposition with the circle swap `β_{C,C}` (`twist_level`, from `twist_conj` and `cot_bsw`).
-/

open CategoryTheory MonoidalCategory MonoidalClosed

noncomputable section

namespace StableAdams.ConnectiveComplexKTheory.SymStab.TwistLevelCot

open StableAdams.AlgebraicPermutativeCategories.SimplicialSymmetricSpectra StableAdams.SectionedFibrationClassification.SymSp StableAdams.SectionedFibrationClassification.SymSp.ProjLevel StableAdams.SectionedFibrationClassification.SymStab
open StableAdams.ConnectiveComplexKTheory.SymStab StableAdams.ConnectiveComplexKTheory.SymStab.CotTwist

attribute [-instance] CategoryTheory.catToReflQuiver

local notation "𝔪" => FiniteBijection.mk
local notation "C" => PointedSSet.circle

/-- **The twist of `R (R Z)` at level `n`.** -/
theorem twist_level (n : ℕ) (Z : SymmetricSpectrum) :
    (evSpectrum n).map ((RTwist.twist Z).hom ≫ TwistBlock.Ψ Z) ≫ (cotLevelIso (1 + 1) (C ⊗ C) n).hom.app Z =
      (evSpectrum n).map (TwistBlock.Ψ Z) ≫ (cotLevelIso (1 + 1) (C ⊗ C) n).hom.app Z ≫
        (ihom (C ⊗ C)).map (Z.X.functor.map ((β_ (𝔪 1) (𝔪 1)).hom ▷ 𝔪 n)) ≫
          (pre (β_ C C).hom).app ((evSpectrum (1 + 1 + n)).obj Z) := by
  rw [TwistBlock.twist_conj, Functor.map_comp, Category.assoc, cot_bsw]

end StableAdams.ConnectiveComplexKTheory.SymStab.TwistLevelCot
