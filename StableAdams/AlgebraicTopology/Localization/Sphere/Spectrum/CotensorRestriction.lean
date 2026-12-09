/-
Copyright (c) 2026 AxiomMath. All rights reserved.
-/
module

public import StableAdams.AlgebraicTopology.Spectra.Symmetric.Cotensor.Level
import StableAdams.AlgebraicTopology.Spectra.Symmetric.Cotensor.FreeMapRestriction
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Restriction along `F₁d` on the levels of `[F₁K, Z]`

For a pointed map `d : L' ⟶ L` and every spectrum `Z`, the restriction `[F₁d, Z]` at level `n` is, through
the actual level formula `cotLevelIso 1 - n : [F₁K, Z]_n ≅ Map_*(K, Z_{1+n})`, the restriction
`Map_*(d, Z_{1+n})` (`pre_free_level`, from the generic `CotGen.cot_square_gen` with
`φ S = F_{1+n}(d ∧ S)`, `freeFreeIso_natural` and `uncurry_pre_app`).
-/

open CategoryTheory MonoidalCategory MonoidalClosed Limits

noncomputable section

namespace StableAdams.PLocalPicardGroup.LocalSphere

open StableAdams.AlgebraicPermutativeCategories.SimplicialSymmetricSpectra StableAdams.SectionedFibrationClassification.SymSp StableAdams.SectionedFibrationClassification.SymSp.ProjLevel StableAdams.SectionedFibrationClassification.SymStab
open StableAdams.ConnectiveComplexKTheory.SymStab

attribute [-instance] CategoryTheory.catToReflQuiver

set_option maxHeartbeats 4000000 in
/-- **Restriction along `F₁d` at level `n`** is the restriction `Map_*(d, Z_{1+n})`, through the level
formula. -/
theorem pre_free_level {L L' : PointedSSet.{0}} (d : L' ⟶ L) (Z : SymmetricSpectrum) (n : ℕ) :
    (evSpectrum n).map ((pre ((freeSpectrum 1).map d)).app Z) ≫ (cotLevelIso 1 L' n).hom.app Z =
      (cotLevelIso 1 L n).hom.app Z ≫ (pre d).app ((evSpectrum (1 + n)).obj Z) := by
  refine CotGen.cot_square_gen 1 1 L' L n Z ((freeSpectrum 1).map d) ((pre d).app _)
    (fun S => (freeSpectrum (1 + n)).map (d ▷ S)) (fun S => ?_) (fun S g => ?_)
  · have h := freeFreeIso_natural 1 n d (𝟙 S)
    rw [CategoryTheory.Functor.map_id, tensorHom_id, tensorHom_id] at h
    exact h
  · rw [Adjunction.homEquiv_naturality_left, uncurry_pre_app, uncurry_curry]

end StableAdams.PLocalPicardGroup.LocalSphere
