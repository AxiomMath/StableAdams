module

public import StableAdams.AlgebraicTopology.GammaSpace.May.InversePair.Coordinates
import StableAdams.Tactic.Extensions

@[expose] public section

open StableAdams.SectionedFibrationClassification StableAdams.SectionedFibrationClassification.InversePair

noncomputable section

namespace StableAdams.EvenPicardSpectrum.MayRectification

universe u

theorem mcast_mul_after_inverse {P : FixedSmashData.{u}} {a b c : ℕ}
    (e : a = b) (d : b = c) (L : P.M b) (K : P.M a) :
    mcast (e.trans d) (mcast e.symm L * K) = mcast d (L * mcast e K) := by
  subst b c
  rfl

theorem tensorLabel_compCasts {P : FixedSmashData.{u}} {a b c d e : ℕ}
    (h₁ : a = b) (h₂ : b = c) (h₃ : c = d) (h₄ : e = c)
    (F : P.M a) (G : P.M b) (L : P.M c) (K : P.M e) :
    mcast (h₂.trans h₃) (mcast h₁ F * G) * mcast h₃ (L * mcast h₄ K) =
      mcast ((h₁.trans h₂).trans h₃) F *
        (mcast h₃ (mcast h₂ G) * (mcast h₃ L * mcast h₃ (mcast h₄ K))) := by
  subst b c d e
  exact mul_assoc _ _ _

theorem retagLabel_comp_to_middle_total {P : FixedSmashData.{u}} {a b c d : ℕ}
    (e₁ : a = d) (e₂ : b = d) (e₃ : c = d)
    (sort : P.M a) (direct second : P.M b) (blocks : P.M c)
    (h : mcast e₁ sort * mcast e₂ direct = mcast e₃ blocks * mcast e₂ second) :
    mcast (e₁.trans e₃.symm) sort * mcast (e₂.trans e₃.symm) direct =
      blocks * mcast (e₂.trans e₃.symm) second := by
  subst a b c
  exact h

end StableAdams.EvenPicardSpectrum.MayRectification
