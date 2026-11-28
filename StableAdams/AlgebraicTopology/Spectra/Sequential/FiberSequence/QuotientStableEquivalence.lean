module

public import StableAdams.AlgebraicTopology.GammaSpace.SegalSpectrum.LevelOneBar
public import StableAdams.AlgebraicTopology.Spectra.Sequential.StableHomotopyGroup.Basic
import StableAdams.AlgebraicTopology.Spectra.Sequential.FiberSequence.StableInjectivity
import StableAdams.AlgebraicTopology.Spectra.Sequential.FiberSequence.StableSurjectivity
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory Limits
open StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.Spectrum

noncomputable section
universe u

namespace StableAdams.FiberQuotientStableEquivalence

theorem sequential_level_fibration_stable_fiber_quotient
    {P E T Q B : Spectrum.{u}}
    (i : P ⟶ E) (t : P ⟶ T) (p : E ⟶ B) (b : T ⟶ B)
    (j : E ⟶ Q) (c : T ⟶ Q) (r : Q ⟶ B)
    (hT : IsTerminal T) (hp : Spectrum.IsLevelFibration p)
    (hpb : IsPullback i t p b) (hpo : IsPushout i t j c)
    (hr : j ≫ r = p) (_hc : c ≫ r = b) :
    Spectrum.IsStableWeakEquivalence r := by
  intro q
  exact (ConcreteCategory.isIso_iff_bijective (stableHomotopyGroupMap r q)).2
    ⟨sequential_quotient_injective i t p b j c r hT hp hpb hpo hr q,
      sequential_quotient_surjective i t p b j c r hpb hT hp hpo.w hr q⟩

end StableAdams.FiberQuotientStableEquivalence
