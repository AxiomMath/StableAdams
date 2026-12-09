module

public import StableAdams.AlgebraicTopology.Spectra.Symmetric.Free.Smash.Naturality
public import Mathlib.CategoryTheory.Adjunction.Unique
public import StableAdams.AlgebraicTopology.Spectra.Symmetric.MonoidalClosed
import Mathlib.Algebra.Order.Algebra
import Mathlib.Data.EReal.Operations
import Mathlib.Geometry.Convex.ConvexSpace.Defs
import Mathlib.Topology.MetricSpace.Bounded

@[expose] public section

/-!
# The enriched adjunction `F_n ⊣ ev_n` for symmetric spectra

Model: the symmetric spectra adapted from Tau Ceti,
`SymmetricSpectrum = Mod SymmetricSequence.{0} sphere`, with the simplicial tensor
`E ⊗ K = E ∧_𝕊 F₀K` (`spTensorK`) and pointed mapping simplicial set `Map(E, D) = F_𝕊(E, D)_0`
(`spMap`), `spTensorK E ⊣ spMap E`.

This generalizes the degree-zero case (same construction) to
all `n`, using `freeSmashIso n : F_n B ∧_𝕊 F₀K ≅ F_n(B ∧ K)` and its naturality:

* `freeMapAdj n A : F_nA ∧_𝕊 F₀(-) ⊣ Map_*(A, ev_n -)`;
* `freeMapIso n A : Map(F_nA, -) ≅ Map_*(A, ev_n -)` — the free adjunction with a common
  simplicial parameter, natural in the spectrum, an isomorphism of pointed simplicial sets.
-/

open CategoryTheory MonoidalCategory Limits MonoidalClosed

namespace StableAdams.SectionedFibrationClassification.SymSp

open StableAdams.AlgebraicPermutativeCategories.SimplicialSymmetricSpectra

/-- `F_nA ∧_𝕊 F₀(-) ≅ F_n(A ∧ -)`. -/
noncomputable def spTensorKFreeIsoN (n : ℕ) (A : PointedSSet.{0}) :
    spTensorK ((freeSpectrum n).obj A) ≅ tensorLeft A ⋙ freeSpectrum n :=
  NatIso.ofComponents (fun K => freeSmashIso n A K) (fun {K K'} f => by
    have h := freeSmashIso_natural n (𝟙 A) f
    rw [CategoryTheory.Functor.map_id, id_tensorHom, id_tensorHom] at h
    exact h)

/-- `F_nA ∧_𝕊 F₀(-) ⊣ Map_*(A, ev_n -)`. -/
noncomputable def freeMapAdj (n : ℕ) (A : PointedSSet.{0}) :
    spTensorK ((freeSpectrum n).obj A) ⊣ evSpectrum n ⋙ ihom A :=
  ((ihom.adjunction A).comp (freeSpectrumAdj n)).ofNatIsoLeft (spTensorKFreeIsoN n A).symm

/-- **The enriched adjunction `F_n ⊣ ev_n`**: `Map(F_nA, E) ≅ Map_*(A, E_n)`, naturally in `E`. -/
noncomputable def freeMapIso (n : ℕ) (A : PointedSSet.{0}) :
    spMap ((freeSpectrum n).obj A) ≅ evSpectrum n ⋙ ihom A :=
  Adjunction.rightAdjointUniq (spTensorMapAdj _) (freeMapAdj n A)

end StableAdams.SectionedFibrationClassification.SymSp
