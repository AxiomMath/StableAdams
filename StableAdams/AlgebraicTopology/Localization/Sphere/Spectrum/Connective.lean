/-
Copyright (c) 2026 AxiomMath. All rights reserved.
-/
module

public import StableAdams.AlgebraicTopology.Localization.SymmetricSpectra.LocalSphere
import Mathlib.Algebra.Category.Grp.Zero
import StableAdams.AlgebraicTopology.Localization.Sphere.Spectrum.PiZero
import StableAdams.AlgebraicTopology.Spectra.Symmetric.SphereSpectrum.RealizedLevels
import StableAdams.AlgebraicTopology.Localization.SymmetricSpectra.FibrantScalarInvertible
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The `p`-local unit spectrum is connective

**`Rp_piSeq_subsingleton`**: for every prime `p` and every `q < 0`, `π_q^{seq} U(Rp p)` is trivial, where
`Rp p = Lc p 𝟙` is the retained central reflection of the sphere.

Proof: through `ψ : Rp ⟶ Tel p (Ls 𝕊)` (`psiR`, injective on every `π_q`, `psiR_injective`) every class
`x` satisfies `s • ψ(x) = ν(g)` for some `s` prime to `p` and `g ∈ π_q(Ls 𝕊)` (`tel_generated_nu`).
Since `π_q(Ls 𝕊) ≅ π_q 𝕊` (`isIso_piSeq_stableUnit_unit`) vanishes for `q < 0` (the canonical
`sphere_piSeq_neg`), `s • x = 0`, and `s` acts bijectively on `π_q(Rp p)` (`Rp_local`).
-/

open CategoryTheory Limits MonoidalCategory

noncomputable section

namespace StableAdams.PLocalPicardGroup.LocalSphere

open StableAdams.AlgebraicPermutativeCategories.SimplicialSymmetricSpectra StableAdams.SectionedFibrationClassification.SymStab StableAdams.ConnectiveComplexKTheory.SymStab StableAdams.SmashingLocalization

/-- **Negative stable groups of the `p`-local unit vanish.** -/
theorem Rp_piSeq_subsingleton (p : ℕ) (q : ℤ) (hq : q < 0) :
    Subsingleton ((piSeq q).obj (Rp p)) := by
  have hS : Subsingleton ((piSeq q).obj (𝟙_ SymmetricSpectrum)) :=
    (AddCommGrpCat.isZero_iff_subsingleton).1 (StableAdams.SegalSphereSpectrum.SphereCells.sphere_piSeq_neg q hq)
  have hb := ((rlp_genJp_terminal_iff_smul p (Rp p)).1 (Rp_local p)).2
  refine ⟨fun x y => ?_⟩
  suffices h : ∀ x : (piSeq q).obj (Rp p), x = 0 by rw [h x, h y]
  intro x
  obtain ⟨g, s, hg⟩ := tel_generated_nu (p := p) Ls_rlp_J q (((piSeq q).map (psiR p)).hom x)
  obtain ⟨z, rfl⟩ := (stableUnit_bijective q).2 g
  have hz : z = 0 := Subsingleton.elim _ _
  rw [hz, map_zero, map_zero, ← map_nsmul] at hg
  have h1 : s.1 • x = 0 := psiR_injective p q (hg.trans (map_zero _).symm)
  exact (hb s q).1 (h1.trans (smul_zero _).symm)

end StableAdams.PLocalPicardGroup.LocalSphere
