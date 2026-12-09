module

public import TauCeti.Algebra.Homology.TotalComplex.Basic
import Aesop.Main

@[expose] public section

/-!
# Finite-degree comparison for first-quadrant bicomplexes

Row homology isomorphisms below a diagonal and epimorphisms on that diagonal
induce the same range of comparison on total homology. The proof uses the
actual row-zero short exact sequence, without assumptions in higher degrees.

The supporting row filtration is the `HomologicalComplex₂.rowsSucc`
construction.
-/

open CategoryTheory Limits HomologicalComplex HomologicalComplex₂
open ComplexShape HomologicalComplex.HomologySequence
noncomputable section
universe v u
set_option autoImplicit false
namespace StableAdams.ArithmeticFractureSquare.ClassicalAdams.SegalInterval

variable {C : Type u} [Category.{v} C] [Abelian C]

private abbrev positiveRowsMap
    {K L : HomologicalComplex₂ C (down ℕ) (down ℕ)} (φ : K ⟶ L) :
    rowsSucc K ⟶ rowsSucc L where
  f p := { f q := (φ.f p).f (q + 1) }

private def rowFiltrationMap
    {K L : HomologicalComplex₂ C (down ℕ) (down ℕ)} (φ : K ⟶ L) :
    rowZeroShortComplex K ⟶ rowZeroShortComplex L where
  τ₁ := ((eval C (down ℕ) 0).mapHomologicalComplex (down ℕ)).map φ
  τ₂ := total.map φ (down ℕ)
  τ₃ := extendMap (total.map (positiveRowsMap φ) (down ℕ)) (embeddingDownNatAdd 1)
  comm₁₂ := by
    ext n
    simp
  comm₂₃ := by
    apply HomologicalComplex.hom_ext
    intro n
    rcases n with _ | n
    · exact (isZero_extend_X _ _ 0 fun _ ↦ by simp).eq_of_tgt _ _
    · apply total.hom_ext
      intro p q h
      rcases q with _ | q
      · simp
      · simp only [HomologicalComplex.comp_f, ιTotal_dropRowZero_f_succ_assoc,
          extendMap_f _ (embeddingDownNatAdd 1) (embeddingDownNatAdd_f 1 n),
          Iso.inv_hom_id_assoc, ιTotal_map_assoc, ιTotal_dropRowZero_f_succ]

/-- Row homology comparisons in a triangular range give the same comparison on total homology. -/
theorem total_homology_comparison_range (N : ℕ) :
    ∀ {K L : HomologicalComplex₂ C (down ℕ) (down ℕ)} (φ : K ⟶ L),
      (∀ p q, p + q < N →
        IsIso (homologyMap (((eval C (down ℕ) q).mapHomologicalComplex (down ℕ)).map φ) p)) →
      (∀ p q, p + q ≤ N →
        Epi (homologyMap (((eval C (down ℕ) q).mapHomologicalComplex (down ℕ)).map φ) p)) →
      (∀ m < N, IsIso (homologyMap (total.map φ (down ℕ)) m)) ∧
        Epi (homologyMap (total.map φ (down ℕ)) N) := by
  induction N with
  | zero =>
    intro K L φ hIso hEpi
    refine ⟨fun m hm ↦ (Nat.not_lt_zero m hm).elim, ?_⟩
    exact epi_homologyMap_τ₂ (rowFiltrationMap φ) (rowZeroShortComplex_shortExact K)
      (rowZeroShortComplex_shortExact L) 0 (hEpi 0 0 (by omega))
      ((extend_exactAt _ _ 0 fun _ ↦ by simp).isZero_homology.epi _) (fun k hk ↦ by simp at hk)
  | succ N ih =>
    intro K L φ hIso hEpi
    obtain ⟨ihIso, ihEpi⟩ := ih (positiveRowsMap φ)
      (fun p q h ↦ hIso p (q + 1) (by omega))
      (fun p q h ↦ hEpi p (q + 1) (by omega))
    have tailEpi (m : ℕ) (hm : m ≤ N) :
        Epi (homologyMap (total.map (positiveRowsMap φ) (down ℕ)) m) := by
      rcases hm.lt_or_eq with hm | rfl
      · have := ihIso m hm
        infer_instance
      · exact ihEpi
    refine ⟨fun m hm ↦ ?_, ?_⟩
    · refine isIso_homologyMap_τ₂ (rowFiltrationMap φ) (rowZeroShortComplex_shortExact K)
        (rowZeroShortComplex_shortExact L) m ?_ (hIso m 0 (by omega)) ?_ ?_
      · rintro i rfl
        exact (epi_homologyMap_extendMap_iff _ (embeddingDownNatAdd_f 1 m)).2
          (tailEpi m (by omega))
      · rcases m with _ | m
        · exact isIso_homologyMap_extendMap_of_forall_ne _ fun _ ↦ by simp
        · have := ihIso m (by omega)
          rw [← quasiIsoAt_iff_isIso_homologyMap] at this ⊢
          exact (quasiIsoAt_extendMap_iff _ (embeddingDownNatAdd 1) (embeddingDownNatAdd_f 1 m)).2 this
      · intro k hk
        change k + 1 = m at hk
        have : IsIso (homologyMap (rowFiltrationMap φ).τ₁ k) := hIso k 0 (by omega)
        infer_instance
    · exact epi_homologyMap_τ₂ (rowFiltrationMap φ) (rowZeroShortComplex_shortExact K)
        (rowZeroShortComplex_shortExact L) (N + 1) (hEpi (N + 1) 0 (by omega))
        ((epi_homologyMap_extendMap_iff _ (embeddingDownNatAdd_f 1 N)).2 ihEpi)
        (fun k hk ↦ by
          change k + 1 = N + 1 at hk
          have : IsIso (homologyMap (rowFiltrationMap φ).τ₁ k) := hIso k 0 (by omega)
          infer_instance)

/-- A triangular row comparison is surjective on total homology at its boundary degree. -/
theorem epi_total_homologyMap_of_rows
    {K L : HomologicalComplex₂ C (down ℕ) (down ℕ)} (φ : K ⟶ L) (N : ℕ)
    (hIso : ∀ p q, p + q < N →
      IsIso (homologyMap (((eval C (down ℕ) q).mapHomologicalComplex (down ℕ)).map φ) p))
    (hEpi : ∀ p q, p + q ≤ N →
      Epi (homologyMap (((eval C (down ℕ) q).mapHomologicalComplex (down ℕ)).map φ) p)) :
    Epi (homologyMap (total.map φ (down ℕ)) N) :=
  (total_homology_comparison_range N φ hIso hEpi).2

/-- Isomorphisms through one diagonal and epimorphisms through the next give total isomorphisms. -/
theorem isIso_total_homologyMap_of_rows
    {K L : HomologicalComplex₂ C (down ℕ) (down ℕ)} (φ : K ⟶ L) (N : ℕ)
    (hIso : ∀ p q, p + q ≤ N →
      IsIso (homologyMap (((eval C (down ℕ) q).mapHomologicalComplex (down ℕ)).map φ) p))
    (hEpi : ∀ p q, p + q ≤ N + 1 →
      Epi (homologyMap (((eval C (down ℕ) q).mapHomologicalComplex (down ℕ)).map φ) p))
    (m : ℕ) (hm : m ≤ N) :
    IsIso (homologyMap (total.map φ (down ℕ)) m) :=
  (total_homology_comparison_range (N + 1) φ
    (fun p q h ↦ hIso p q (by omega)) hEpi).1 m (by omega)

end StableAdams.ArithmeticFractureSquare.ClassicalAdams.SegalInterval
