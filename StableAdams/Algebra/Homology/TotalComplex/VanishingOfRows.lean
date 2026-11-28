module

public import TauCeti.Algebra.Homology.TotalComplex.Basic

@[expose] public section

/-!
# Vanishing of total homology from vanishing of row homology

For a first-quadrant bicomplex `K` in an abelian category, if the homology of row `q` (the complex
`p ↦ (K.X p).X q` of horizontal differentials) vanishes at every `p` with `p + q ≤ N`, then the
homology of the total complex vanishes in every degree `m ≤ N`.

Proof by induction on `N`, through the degreewise split short exact sequence
`row 0 ⟶ Tot K ⟶ Tot (rowsSucc K)[1]` (`HomologicalComplex₂.rowZeroShortComplex_shortExact`): the
outer terms vanish in degree `m` (row `0` by hypothesis; the shifted term is zero in degree `0` and
is `H_{m-1}(Tot (rowsSucc K))` otherwise, which vanishes by induction since the rows of
`rowsSucc K` are the rows `≥ 1` of `K`), so the middle term vanishes by exactness.
-/

open CategoryTheory Limits HomologicalComplex

universe v u

namespace StableAdams.ConnectiveComplexKTheory.GammaConnectivity

open HomologicalComplex₂ ComplexShape

variable {C : Type u} [Category.{v} C] [Abelian C]

/-- Row `q` of a bicomplex: the complex of horizontal differentials. -/
abbrev bicRow (K : HomologicalComplex₂ C (ComplexShape.down ℕ) (ComplexShape.down ℕ)) (q : ℕ) :
    ChainComplex C ℕ :=
  ((eval C (ComplexShape.down ℕ) q).mapHomologicalComplex (ComplexShape.down ℕ)).obj K

/-- **Total homology vanishes below `N` when row `q` has no homology at `p` with `p + q ≤ N`.** -/
theorem isZero_total_homology_of_rows (N : ℕ) :
    ∀ (K : HomologicalComplex₂ C (ComplexShape.down ℕ) (ComplexShape.down ℕ)),
      (∀ p q, p + q ≤ N → IsZero ((bicRow K q).homology p)) →
        ∀ m ≤ N, IsZero ((K.total (ComplexShape.down ℕ)).homology m) := by
  induction N with
  | zero =>
    intro K hK m hm
    obtain rfl : m = 0 := by omega
    have hS := rowZeroShortComplex_shortExact K
    have hex := hS.homology_exact₂ 0
    refine hex.isZero_X₂ ?_ ?_
    · exact (hK 0 0 (by omega)).eq_of_src _ _
    · exact ((extend_exactAt _ _ 0 fun _ ↦ by simp).isZero_homology).eq_of_tgt _ _
  | succ N ih =>
    intro K hK m hm
    have hS := rowZeroShortComplex_shortExact K
    have hex := hS.homology_exact₂ m
    refine hex.isZero_X₂ ?_ ?_
    · exact (hK m 0 (by omega)).eq_of_src _ _
    · refine IsZero.eq_of_tgt ?_ _ _
      rcases m with _ | m
      · exact (extend_exactAt _ _ 0 fun _ ↦ by simp).isZero_homology
      · have hrows : ∀ p q, p + q ≤ N → IsZero ((bicRow (rowsSucc K) q).homology p) :=
          fun p q h => hK p (q + 1) (by omega)
        have h := ih (rowsSucc K) hrows m (by omega)
        exact h.of_iso (((rowsSucc K).total (ComplexShape.down ℕ)).extendHomologyIso
          (embeddingDownNatAdd 1) (embeddingDownNatAdd_f 1 m))

end StableAdams.ConnectiveComplexKTheory.GammaConnectivity
