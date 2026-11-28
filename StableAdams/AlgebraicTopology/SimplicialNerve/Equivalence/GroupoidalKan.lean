module

public import StableAdams.AlgebraicTopology.SimplicialCategory.ComponentInverseHomotopy
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.Linter.HaveILetI
import StableAdams.AlgebraicTopology.SimplicialNerve.Equivalence.OuterHornFirstEdge
import StableAdams.AlgebraicTopology.SimplicialNerve.Equivalence.OuterHornLastEdge
import StableAdams.AlgebraicTopology.Quasicategory.Core.KanComplex
import StableAdams.AlgebraicTopology.SimplicialSet.AnodyneExtensions.EndpointCylinder
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The groupoidal locally Kan coherent nerve is a Kan complex

Horn fillers of every kind give the Kan predicate (`kan_of_horn_fill`); one-dimensional horns are filled
by a constant edge in any simplicial set (`horn_one_fill`). For a locally Kan simplicial category whose
component category is a groupoid, inner horns of `N_hc C` fill (quasicategory), and outer horns of
dimension `≥ 2` fill by `outer_zero_fill` / `outer_last_fill`, since every vertex arrow is invertible in
`π₀ C`.
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite Limits HomotopicalAlgebra

namespace StableAdams.SectionedFibrationClassification

namespace CohEq

universe w v u

open SSet CubeNerve Binerve CoherentHorn SimpComp CompCat SSet.modelCategoryQuillen

/-- **The all-horn characterization of the Kan predicate.** -/
theorem kan_of_horn_fill {X : SSet.{w}}
    (hfill : ∀ (n : ℕ) (i : Fin (n + 2)) (a : (Λ[n + 1, i] : SSet.{w}) ⟶ X), ∃ L : Δ[n + 1] ⟶ X, Λ[n + 1, i].ι ≫ L = a) :
    KanComplex X := by
  rw [KanComplex, isFibrant_iff, fibration_iff]
  intro _ _ ι hι
  simp only [SSet.modelCategoryQuillen.J, MorphismProperty.iSup_iff] at hι
  obtain ⟨n, ⟨i⟩⟩ := hι
  constructor
  intro a b sq
  obtain ⟨L, hL⟩ := hfill n i a
  exact ⟨⟨⟨L, hL, terminal.hom_ext _ _⟩⟩⟩

/-- **One-dimensional horns fill** in every simplicial set (by a degenerate edge). -/
theorem horn_one_fill {X : SSet.{w}} (i : Fin 2) (a : (Λ[1, i] : SSet.{w}) ⟶ X) :
    ∃ L : Δ[1] ⟶ X, Λ[1, i].ι ≫ L = a := by
  obtain ⟨iso, -⟩ : ∃ iso : (Δ[0] : SSet.{w}) ≅ ((Λ[1, i] : (Δ[1] : SSet.{w}).Subcomplex) : SSet.{w}), True := by
    fin_cases i
    · exact ⟨stdSimplex.faceSingletonIso (0 : Fin 2) ≪≫ Subcomplex.eqToIso horn_one_zero.symm, trivial⟩
    · exact ⟨stdSimplex.faceSingletonIso (1 : Fin 2) ≪≫ Subcomplex.eqToIso Core.horn_one_one'.symm, trivial⟩
  refine ⟨stdSimplex.isTerminalObj₀.from _ ≫ iso.hom ≫ a, ?_⟩
  rw [← Category.assoc, ← Category.assoc]
  have : (Λ[1, i].ι ≫ stdSimplex.isTerminalObj₀.from _) ≫ iso.hom = 𝟙 _ := by
    rw [← cancel_mono iso.inv, Category.assoc, Iso.hom_inv_id, Category.comp_id, Category.id_comp]
    exact stdSimplex.isTerminalObj₀.hom_ext _ _
  rw [this, Category.id_comp]

variable {O : Type u} [EnrichedCategory SSet.{v} O]

/-- **Kan from outer fillers**: a locally Kan coherent nerve whose missing-`0` and missing-`m` horns of
dimension `≥ 2` all fill is a Kan complex. -/
theorem hcNerve_kan_of_outer (hK : ∀ a b : O, KanComplex (H a b))
    (h0 : ∀ (n : ℕ) (h : (horn.{max u v} (n + 2) (0 : Fin (n + 3)) : SSet.{max u v}) ⟶ hcNerve.{v, u} O),
      ∃ σ : (Δ[n + 2] : SSet.{max u v}) ⟶ hcNerve.{v, u} O, h = (horn.{max u v} (n + 2) 0).ι ≫ σ)
    (hm : ∀ (n : ℕ) (h : (horn.{max u v} (n + 2) (Fin.last (n + 2)) : SSet.{max u v}) ⟶ hcNerve.{v, u} O),
      ∃ σ : (Δ[n + 2] : SSet.{max u v}) ⟶ hcNerve.{v, u} O, h = (horn.{max u v} (n + 2) (Fin.last (n + 2))).ι ≫ σ) :
    KanComplex (hcNerve.{v, u} O) := by
  haveI := hcNerve_quasicategory hK
  refine kan_of_horn_fill fun n i a => ?_
  rcases n with _ | n
  · exact horn_one_fill i a
  · by_cases hi0 : i = 0
    · subst hi0
      obtain ⟨σ, hσ⟩ := h0 n a
      exact ⟨σ, hσ.symm⟩
    by_cases hil : i = Fin.last (n + 2)
    · subst hil
      obtain ⟨σ, hσ⟩ := hm n a
      exact ⟨σ, hσ.symm⟩
    obtain ⟨σ, hσ⟩ := Quasicategory.hornFilling (Fin.pos_iff_ne_zero.2 hi0) (lt_of_le_of_ne (Fin.le_last i) hil) a
    exact ⟨σ, hσ.symm⟩

/-- Groupoidal component categories make every vertex arrow invertible. -/
lemma isIso_vArr_of_groupoidal (hG : IsGroupoidalπ₀ (O := O)) {a b : O} (f : (H a b) _⦋0⦌) : IsIso (vArr f) :=
  (isIso_vArr_iff f).2 (hG a b f)

/-- **The groupoidal locally Kan coherent nerve is a Kan complex**: if every hom simplicial set is Kan
and every arrow of `π₀ C` is invertible, `N_hc C` fills every horn. -/
theorem groupoidal_hcNerve_kan (hK : ∀ a b : O, KanComplex (H a b)) (hG : IsGroupoidalπ₀ (O := O)) :
    KanComplex (hcNerve.{v, u} O) :=
  hcNerve_kan_of_outer hK (fun _ h => outer_zero_fill h hK (isIso_vArr_of_groupoidal hG _))
    (fun _ h => outer_last_fill h hK (isIso_vArr_of_groupoidal hG _))

end CohEq

end StableAdams.SectionedFibrationClassification
