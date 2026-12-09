module

public import StableAdams.AlgebraicTopology.Spectra.Symmetric.Free.Smash.Naturality
import Mathlib.Algebra.Order.Algebra
import Mathlib.Data.EReal.Operations
import Mathlib.Geometry.Convex.ConvexSpace.Defs
import Mathlib.Tactic.Lemma
import Mathlib.Topology.MetricSpace.Bounded

@[expose] public section

/-!
# Naturality of the free adjunction with a simplicial parameter in `A`

For a map `f : A ⟶ B` of pointed simplicial sets:

* `freeSmashIso_whiskerRight`: `freeSmashIso n : F_n A ∧_𝕊 F₀K ≅ F_n(A ∧ K)` is natural in `A`;
* `freeN_homEquiv_symm_pre`: for `h : K ⟶ Map_*(B, E_n)`, the map `F_n A ∧_𝕊 F₀K ⟶ E` adjoint to
  the restriction of `h` along `f` is `F_n f ▷ F₀K` followed by the map adjoint to `h`.
-/

open CategoryTheory MonoidalCategory Limits MonoidalClosed
namespace StableAdams.SectionedFibrationClassification.SymSp
open StableAdams.AlgebraicPermutativeCategories.SimplicialSymmetricSpectra

lemma freeSmashIso_whiskerRight (n : ℕ) {A B : PointedSSet.{0}} (f : A ⟶ B) (K : PointedSSet.{0}) :
    (freeSmashIso n A K).hom ≫ (freeSpectrum n).map (f ▷ K) =
      (freeSpectrum n).map f ▷ (freeSpectrum 0).obj K ≫ (freeSmashIso n B K).hom := by
  have h := freeSmashIso_natural n f (𝟙 K)
  rw [CategoryTheory.Functor.map_id, tensorHom_id, tensorHom_id] at h
  exact h.symm

lemma freeN_homEquiv_symm_pre (n : ℕ) {A B : PointedSSet.{0}} (f : A ⟶ B) {K : PointedSSet.{0}}
    (E : SymmetricSpectrum) (h : K ⟶ (ihom B).obj ((evSpectrum n).obj E)) :
    (freeSmashIso n A K).hom ≫
      ((freeSpectrumAdj n).homEquiv (A ⊗ K) E).symm
        (uncurry (h ≫ (MonoidalClosed.pre f).app ((evSpectrum n).obj E))) =
      (freeSpectrum n).map f ▷ (freeSpectrum 0).obj K ≫ (freeSmashIso n B K).hom ≫
        ((freeSpectrumAdj n).homEquiv (B ⊗ K) E).symm (uncurry h) := by
  rw [MonoidalClosed.uncurry_pre_app, Adjunction.homEquiv_naturality_left_symm,
    reassoc_of% (freeSmashIso_whiskerRight n f K)]

end StableAdams.SectionedFibrationClassification.SymSp
