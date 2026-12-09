module

public import StableAdams.AlgebraicGeometry.EtaleCohomology.ArtinComparison.Effacement.DimensionLETwo
import Mathlib.AlgebraicGeometry.Modules.Sheaf
import Mathlib.RingTheory.Noetherian.Nilpotent
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The endpoint from higher killing on the reduction

**`target_of_hk`**: for an affine `Z` locally of finite type over `Spec ℂ`, `HigherKill p` on
`Spec (Γ(Z)_red)` implies that every class `c ∈ H^{q+2}(Z^{an}; 𝔽_p)` dies on some étale surjection
`W → Z`.
-/

noncomputable section

open CategoryTheory AlgebraicGeometry Topology StableAdams.EtaleHomotopyType StableAdams.EtaleHomotopyType.ConstCoh

namespace StableAdams.AlgebraicPermutativeCategories.HigherKilling

open AffPt

variable {A : Type} [CommRing A] [Algebra ℂ A]

/-- **The literal endpoint for `Z` from `HigherKill` on the reduced coordinate ring.** -/
theorem target_of_hk (p : ℕ) [Fact p.Prime] (Z : Over SpecC) [IsAffine Z.left] [LocallyOfFiniteType Z.hom]
    (hZ : HigherKill p (Over.mk (specStr (ZRed Z))))
    (q : ℕ) (c : ConstCoh.H (ZMod p) (TopCat.toSSet.obj (ptFunctor.obj Z)) (q + 2)) :
    ∃ (W : Over SpecC) (g : W ⟶ Z), Etale g.left ∧ Surjective g.left ∧
      ConstCoh.Hmap (ZMod p) (TopCat.toSSet.map (ptFunctor.map g)) (q + 2) c = 0 := by
  set S := Γ(Z.left, ⊤)
  have hft := affCoef_finiteType Z
  have hN : IsNilpotent (nilradical S) := by
    let _ : Algebra ℂ S := (affCoef Z).hom.toAlgebra
    have : Algebra.FiniteType ℂ S := hft
    have : IsNoetherianRing S := Algebra.FiniteType.isNoetherianRing ℂ S
    exact IsNoetherianRing.isNilpotent_nilradical S
  have hZr : HigherKill p (Zr S (affCoef Z)) := hZ
  exact higherKill_iso (affModelIso Z) (higherKill_of_nil p hN hZr) q c

end StableAdams.AlgebraicPermutativeCategories.HigherKilling
