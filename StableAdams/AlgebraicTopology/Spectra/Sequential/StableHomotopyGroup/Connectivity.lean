module

public import StableAdams.AlgebraicTopology.Spectra.Symmetric.StableModelStructure.Defs
import Mathlib.Algebra.Category.Grp.Zero
import StableAdams.AlgebraicTopology.Spectra.Sequential.MayerVietoris.Colimit
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Connectivity of sequential spectra and vanishing of stable homotopy groups

For a sequential spectrum `E` (`StableAdams.GammaSpaceHomotopyTheory.Spectrum`), the stable homotopy group in degree `q` is the
sequential colimit over `k` of `π_{q + n}(|E_n|)` with `n = n₀(q) + k` (`stableDiagram`).

* `stage_degree`: the stage `k` of the degree-`q` diagram is `π_d(|E_n|)` with `d = q + n`.
* **`stable_isZero_of_connected`**: if every level `|E_n|` has trivial `π_d` for all `d < n + c`, then
  the stable homotopy groups vanish in every degree `q < c`. This is the connectivity half of the sphere
  input and of the converse in the connective cell approximation.
* `piSeq_isZero_of_connected`: the same for the sequential stable groups `piSeq` of a symmetric
  spectrum, read off its underlying sequential spectrum.
-/

open CategoryTheory Limits

noncomputable section

namespace StableAdams.SegalSphereSpectrum.SphereCells

open StableAdams.GammaSpaceHomotopyTheory

/-- The homotopy degree of stage `k` of the degree-`q` stable diagram is `q + n`. -/
theorem stage_degree (q : ℤ) (k : ℕ) :
    ((Spectrum.stableS0 q + k + 2 : ℕ) : ℤ) = q + ((Spectrum.stableN0 q + k : ℕ) : ℤ) := by
  unfold Spectrum.stableS0 Spectrum.stableN0
  omega

/-- **Connective sequential spectra have vanishing stable groups below the connectivity.** -/
theorem stable_isZero_of_connected (E : Spectrum.{0}) (c : ℤ)
    (h : ∀ (n d : ℕ), (d : ℤ) < n + c →
      Subsingleton (HomotopyGroup (Fin d) (SSet.toTop.obj (PtSSet.toSSet.obj (E.E n))) (E.rb n)))
    (q : ℤ) (hq : q < c) : IsZero (E.stableHomotopyGroup q) := by
  rw [AddCommGrpCat.isZero_iff_subsingleton]
  refine ⟨fun x y => ?_⟩
  obtain ⟨i, x', rfl⟩ := Concrete.colimit_exists_rep (E.stableDiagram q) x
  obtain ⟨j, y', rfl⟩ := Concrete.colimit_exists_rep (E.stableDiagram q) y
  have hs : ∀ k, Subsingleton ((E.stableDiagram q).obj k) := fun k => by
    have hd := stage_degree q k
    have := h (Spectrum.stableN0 q + k) (Spectrum.stableS0 q + k + 2) (by omega)
    change Subsingleton (Additive (HomotopyGroup (Fin (Spectrum.stableS0 q + k + 2)) _ _))
    exact ⟨fun a b => congrArg Additive.ofMul (Subsingleton.elim (Additive.toMul a) (Additive.toMul b))⟩
  rw [Subsingleton.elim x' 0, Subsingleton.elim y' 0, map_zero, map_zero]

/-- **The same for the sequential stable groups of a symmetric spectrum.** -/
theorem piSeq_isZero_of_connected (X : StableAdams.AlgebraicPermutativeCategories.SimplicialSymmetricSpectra.SymmetricSpectrum) (c : ℤ)
    (h : ∀ (n d : ℕ), (d : ℤ) < n + c →
      Subsingleton (HomotopyGroup (Fin d)
        (SSet.toTop.obj (PtSSet.toSSet.obj ((StableAdams.SectionedFibrationClassification.SymSp.forgetSeq.obj X).E n)))
        ((StableAdams.SectionedFibrationClassification.SymSp.forgetSeq.obj X).rb n)))
    (q : ℤ) (hq : q < c) : IsZero ((StableAdams.SectionedFibrationClassification.SymStab.piSeq q).obj X) :=
  stable_isZero_of_connected _ c h q hq

end StableAdams.SegalSphereSpectrum.SphereCells
