module

public import StableAdams.AlgebraicTopology.AdamsConjecture.StableJHomomorphism.Defs
public import StableAdams.AlgebraicTopology.Spectra.Sequential.HomotopyCoequalizer.Cylinder.DerivedCoequalizer
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory Limits StableAdams.GammaSpaceHomotopyTheory StableAdams.SequentialDerivedCoequalizer

noncomputable section

namespace StableAdams.PLocalStableAdamsConjecture

abbrev adamsPair {E : Stable.{1}} (ψ : E ⟶ E) : WalkingParallelPair ⥤ Stable.{1} :=
  parallelPair (𝟙 E) ψ

structure AdamsDiagramSpan (X Y : WalkingParallelPair ⥤ Stable.{1}) where
  Z : WalkingParallelPair ⥤ Stable.{1}
  left : Z ⟶ X
  right : Z ⟶ Y
  left_weak : ∀ k, Spectrum.IsStableWeakEquivalence (left.app k)
  right_weak : ∀ k, Spectrum.IsStableWeakEquivalence (right.app k)

variable {X Y : WalkingParallelPair ⥤ Stable.{1}} (s : AdamsDiagramSpan X Y)

variable {p : ℕ} [Fact p.Prime]

theorem kuOrbits_eq_cylinder (ψ : kuLocalRankPullback p ⟶ kuLocalRankPullback p) :
    kuOrbits ψ = cylinderStableFunctor.obj (adamsPair (E := (kuLocalRankPullback p : Stable.{1})) ψ) := rfl

end StableAdams.PLocalStableAdamsConjecture
