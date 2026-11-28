module

public import StableAdams.AlgebraicTopology.SimplicialSet.Realization.Smash.Associator
public import StableAdams.AlgebraicTopology.Spectra.Sequential.OmegaSpectrum.Replacement.Map
public import StableAdams.AlgebraicTopology.SimplicialSet.Realization.LoopSpace.KanLoopEvaluation
import Mathlib.Tactic.Lemma
import StableAdams.AlgebraicTopology.Spectra.Sequential.OmegaSpectrum.Replacement.Unit
import StableAdams.AlgebraicTopology.Spectra.Sequential.OmegaSpectrum.Replacement.IsOmegaSpectrum
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The realized adjoint of the structure maps

`realAdjoint_eq_realized_structure`: the adjoint `αₙ : |Eₙ| → Ω|Eₙ₊₁|` used in the transitions
`t_{n,i} = Sing Ωⁱ α_{n+i}` is the paper's adjoint of the realized structure map
`|C ∧ Eₙ| ≅ |C| ∧ |Eₙ| → |Eₙ₊₁|`, read through the circle homeomorphism `|C| ≅ I/∂I`:
`αₙ(z)(τ) = |σₙ| (h⁻¹ [⟨τ⟩, z])`. The preceding lemmas give the naturality of the realized
smash homeomorphism `realizationSmashHomeo` in its second variable.
-/

open CategoryTheory Limits Opposite Simplicial Topology MonoidalCategory

universe u

namespace StableAdams.GammaSpaceHomotopyTheory.OmegaSpectrumReplacement

open RealizationPiZero ProdSimplex PtSSet PtTop Spectrum

/-! ### Naturality of the realized smash homeomorphism -/

lemma smashQuot_naturality_right (A : PtSSet.{u}) {B B' : PtSSet.{u}} (g : B ⟶ B') :
    smashQuot A B ≫ toSSet.map (smashMap (𝟙 A) g) =
      (𝟙 (toSSet.obj A) ⊗ₘ toSSet.map g) ≫ smashQuot A B' := rfl

lemma realizationSmashHomeo_natural_right (A : PtSSet.{u}) {B B' : PtSSet.{u}} (g : B ⟶ B')
    (w : |toSSet.obj (smash A B)|) :
    realizationSmashHomeo A B' (SSet.toTop.map (toSSet.map (smashMap (𝟙 A) g)) w) =
      TopSmash.map (ContinuousMap.id _) (SSet.toTop.map (toSSet.map g)).hom rfl
        (Spectrum.realBase_naturality g) (realizationSmashHomeo A B w) := by
  obtain ⟨z, rfl⟩ := toTop_smashQuot_surjective A B w
  rw [← ConcreteCategory.comp_apply, ← Functor.map_comp, smashQuot_naturality_right,
    Functor.map_comp, ConcreteCategory.comp_apply, realizationSmashHomeo_smashQuot,
    realizationSmashHomeo_smashQuot, TopSmash.map_mk]
  congr 1
  apply Prod.ext
  · change ((cgwhProductHomeo _ _ (SSet.toTop.map (𝟙 (toSSet.obj A) ⊗ₘ toSSet.map g) z)) :
      |toSSet.obj A| × |toSSet.obj B'|).1 = _
    rw [cgwhProductHomeo_naturality, CategoryTheory.Functor.map_id]
    rfl
  · change ((cgwhProductHomeo _ _ (SSet.toTop.map (𝟙 (toSSet.obj A) ⊗ₘ toSSet.map g) z)) :
      |toSSet.obj A| × |toSSet.obj B'|).2 = _
    rw [cgwhProductHomeo_naturality]
    rfl

lemma realizationSmashHomeo_symm_natural_right (A : PtSSet.{u}) {B B' : PtSSet.{u}} (g : B ⟶ B')
    (a : |toSSet.obj A|) (z : |toSSet.obj B|) :
    (realizationSmashHomeo A B').symm (TopSmash.mk (show KSpace (_ × _) from
        (a, SSet.toTop.map (toSSet.map g) z))) =
      SSet.toTop.map (toSSet.map (smashMap (𝟙 A) g))
        ((realizationSmashHomeo A B).symm (TopSmash.mk (show KSpace (_ × _) from (a, z)))) := by
  rw [Homeomorph.symm_apply_eq, realizationSmashHomeo_natural_right, Homeomorph.apply_symm_apply,
    TopSmash.map_mk]
  rfl

lemma smashMap_curry_loopEv (F : Spectrum.{u}) (n : ℕ) :
    smashMap (𝟙 ptCircle) (PtSSet.curryEquiv (F.σ n)) ≫ TwoSidedNerveBarComparison.loopEv (F.E (n + 1)) = F.σ n := by
  apply PtSSet.curryEquiv.injective
  rw [curry_smashMap_comp]
  change PtSSet.curryEquiv (F.σ n) ≫ PtSSet.curryEquiv (PtSSet.curryEquiv.symm (𝟙 _)) = _
  rw [Equiv.apply_symm_apply, Category.comp_id]

/-- **The paper formula for the realized adjoint**: `αₙ(z)(τ) = |σₙ| (h⁻¹ [⟨τ⟩, z])`, the adjoint
of the realized structure map through `|C ∧ Eₙ| ≅ |C| ∧ |Eₙ|` and `|C| ≅ I/∂I`. -/
theorem realAdjoint_eq_realized_structure (F : Spectrum.{u}) (n : ℕ) (z : |toSSet.obj (F.E n)|)
    (τ : unitInterval) :
    F.realAdjoint n z τ = SSet.toTop.map (toSSet.map (F.σ n))
      ((realizationSmashHomeo ptCircle (F.E n)).symm
        (TopSmash.mk (show KSpace (_ × _) from
          (CircleRealization.circleHomeo.symm (Quot.mk _ τ), z)))) := by
  rw [realAdjoint_eq_kanLoopEval_comp]
  change TwoSidedNerveBarComparison.kanLoopEval (F.E (n + 1))
    (SSet.toTop.map (toSSet.map (PtSSet.curryEquiv (F.σ n))) z) τ = _
  rw [TwoSidedNerveBarComparison.kanLoopEval_eq_realized_ev, realizationSmashHomeo_symm_natural_right,
    ← ConcreteCategory.comp_apply, ← Functor.map_comp, ← Functor.map_comp,
    smashMap_curry_loopEv]

end StableAdams.GammaSpaceHomotopyTheory.OmegaSpectrumReplacement
