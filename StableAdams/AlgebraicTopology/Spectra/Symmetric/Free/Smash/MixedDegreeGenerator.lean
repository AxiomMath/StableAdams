module

public import Mathlib.CategoryTheory.Limits.Shapes.Countable
public import StableAdams.AlgebraicTopology.Spectra.Symmetric.DayConvolutionClosed
public import StableAdams.CategoryTheory.Monoidal.Mod.RelativeTensorFree
public import StableAdams.AlgebraicTopology.Spectra.Symmetric.Subspectrum
public import StableAdams.AlgebraicTopology.Spectra.Symmetric.Tensor.Basic
import Mathlib.Tactic.Lemma
import StableAdams.AlgebraicTopology.Spectra.Symmetric.SuspensionSpectrum.Adjunction
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The comparison `𝕊⊙X ∧_𝕊 𝕊⊙Y ≅ 𝕊⊙W` and the generator of `freeTensorIso`

* `phiC c : 𝕊⊙X ∧_𝕊 𝕊⊙Y ≅ 𝕊⊙W`, for symmetric sequences `X, Y, W` and an isomorphism
  `c : X ⊙ Y ≅ W`: the composite of `relFreeIso`, `freeRtModIso` and `𝕊 ⊙ c`; for
  `c = freeTensorIso` this is `freeFreeIso`;
* `fTI_gen`: `freeTensorIso b c B K` sends the generator pair `genPair b c B K`, through the Day
  unit, to the identity summand of `seqFree (b + c) (B ∧ K)`.
-/

open CategoryTheory MonoidalCategory Limits

namespace StableAdams.ConnectiveComplexKTheory.SymStab

open StableAdams.AlgebraicPermutativeCategories.SimplicialSymmetricSpectra StableAdams.SectionedFibrationClassification.SymSp RelSmash ModLim
open scoped DayFunctor

local notation "𝔪" => FiniteBijection.mk
local notation "𝕊" => SymmetricSequence.sphere

/-- The generator of `seqFree b B ⊙ seqFree c K ≅ seqFree (b+c) (B ∧ K)`. -/
lemma fTI_gen (b c : ℕ) (B K : PointedSSet.{0}) :
    genPair b c B K ≫ (DayFunctor.η ((seqFree b).obj B) ((seqFree c).obj K)).app (𝔪 b, 𝔪 c) ≫
        (freeTensorIso b c B K).hom.natTrans.app (𝔪 b ⊗ 𝔪 c) =
      Sigma.ι (fun _ : 𝔪 (b + c) ⟶ 𝔪 (b + c) => B ⊗ K) (𝟙 _) := by
  have h := freeTensorIso_spec b c B K
  rw [freeTensorHomEquiv_apply'] at h
  refine h.trans ?_
  change (seqFreeAdj (b + c)).homEquiv _ _ (𝟙 _) = _
  rw [Adjunction.homEquiv_id]
  exact seqFreeAdj_unit_app (b + c) (B ⊗ K)

/-- The comparison `𝕊⊙X ∧_𝕊 𝕊⊙Y ≅ 𝕊⊙W` built from `c : X ⊙ Y ≅ W`. -/
noncomputable abbrev phiC {X Y W : SymmetricSequence.{0}} (c : X ⊗ Y ≅ W) :
    freeModule 𝕊 X ⊗ freeModule 𝕊 Y ≅ freeModule 𝕊 W :=
  relFreeIso 𝕊 (freeModule 𝕊 X) Y ≪≫ freeRtModIso 𝕊 X Y ≪≫ (freeModuleFunctor 𝕊).mapIso c

end StableAdams.ConnectiveComplexKTheory.SymStab
