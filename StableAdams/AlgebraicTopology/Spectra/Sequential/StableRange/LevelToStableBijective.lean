module

public import StableAdams.AlgebraicTopology.Spectra.Sequential.StableHomotopyGroup.LevelToStable
import StableAdams.AlgebraicTopology.Spectra.Sequential.StableRange.ColimitInclusionBijective
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Ordered stage maps in a stable range

Kitchloo, proof of Theorem 5.12.

`StableAdams.LevelToStableHomotopyGroup.levelToOrdered E n m : π_m |E_n| → π^{seq}_{m-n} E` is the stage map
into the sequential stable group. It is bijective for `Ω`-spectra
(`levelToOrdered_bijective`). This module proves bijectivity for any spectrum in a stable
range, i.e. once the relevant suspension maps are bijective. It applies to the sphere spectrum at
level `2k` in the Freudenthal range (`cubeSphereSuspension_bijective`). The proof uses `Spectrum.stableHomotopyGroup_ι_bijective`.
-/

open CategoryTheory Limits

universe u

namespace StableAdams.LevelToStableHomotopyGroup

open StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.Spectrum

noncomputable section

/-- The stage leg at stage `k` is bijective as soon as all transitions from `k` on are. -/
theorem stageLeg_bijective_of_range (E : Spectrum.{u}) (q : ℤ) (k n s : ℕ)
    (hn : stableN0 q + k = n) (hs : stableS0 q + k = s)
    (h : ∀ k', k ≤ k' → Function.Bijective (E.suspHom (stableN0 q + k') (stableS0 q + k'))) :
    Function.Bijective (stageLeg E q k n s hn hs) :=
  (E.stableHomotopyGroup_ι_bijective q k h).comp (stageCast E q k n s hn hs).bijective

/-- **Stable range for the ordered stage map.** `levelToOrdered E n m` is bijective if the
double suspension `π_m |E_n| → π_{m+2} |E_{n+2}|` is bijective and every transition of the
sequential diagram from the tail stage on is bijective. No `Ω`-spectrum hypothesis is needed. -/
theorem levelToOrdered_bijective_of_range (E : Spectrum.{u}) (n m : ℕ)
    (h₀ : Function.Bijective (twoSusp E n m))
    (h : ∀ k', tailIndex n m ≤ k' →
      Function.Bijective (E.suspHom (stableN0 (orderedDegree n m) + k')
        (stableS0 (orderedDegree n m) + k'))) :
    Function.Bijective (levelToOrdered E n m) :=
  (stageLeg_bijective_of_range E _ _ _ _ (tail_level n m) (tail_offset n m) h).comp
    (Additive.ofMul.bijective.comp h₀)

end

end StableAdams.LevelToStableHomotopyGroup
