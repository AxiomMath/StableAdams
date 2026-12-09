module

public import StableAdams.AlgebraicTopology.SimplicialNerve.Equivalence.MarkedCoreKan
import Mathlib.Tactic.Basify
import Mathlib.Tactic.ENatToNat
import Mathlib.Tactic.Lemma
import StableAdams.AlgebraicTopology.SimplicialNerve.Equivalence.EquivalenceEdgeOfInverses
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Marked edges are equivalence edges

If the vertex arrow of an edge `e : x → y` of `N_hc C` (`C` locally Kan) is invertible in `π₀ C`, the
outer horns `Λ^0[2]` (`01 = e`, `02 = 1_x`) and `Λ^2[2]` (`12 = e`, `02 = 1_y`) fill by the outer fillers,
giving a right and a left inverse of `[e]` in `h₂ N_hc C`.
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite SimplicialThickening Limits

namespace StableAdams.SectionedFibrationClassification

namespace CohEq

universe w v u

open SSet CubeNerve Binerve CoherentHorn SimpComp CompCat QCat

variable {O : Type u} [EnrichedCategory SSet.{v} O]

private lemma K0 : stdSimplex.δ.{w} (1 : Fin 2) ≫ stdSimplex.σ (0 : Fin 1) = 𝟙 _ := by
  change SSet.stdSimplex.map _ ≫ SSet.stdSimplex.map _ = _
  rw [← Functor.map_comp]
  have : SimplexCategory.δ (1 : Fin 2) ≫ SimplexCategory.σ (0 : Fin 1) = 𝟙 _ := by
    ext j : 3; fin_cases j; all_goals rfl
  rw [this, CategoryTheory.Functor.map_id]

lemma hornEdge_two : hornEdge.{w} 2 (by omega) = horn.ι 0 2 (by decide) := by
  rw [← cancel_mono (Λ[2, 0]).ι, horn.ι_ι]
  change SSet.stdSimplex.map _ = SSet.stdSimplex.map _
  congr 1
  ext i : 3; fin_cases i <;> rfl

lemma hornEdgeLast_two : hornEdgeLast.{w} 2 (by omega) = horn.ι (Fin.last 2) 0 (by decide) := by
  rw [← cancel_mono (Λ[2, Fin.last 2]).ι, horn.ι_ι]
  change SSet.stdSimplex.map _ = SSet.stdSimplex.map _
  congr 1
  ext i : 3; fin_cases i <;> rfl

/-- **Marked edges of a locally Kan coherent nerve are equivalence edges.** -/
theorem isEquivEdge_of_isMarked [Quasicategory (hcNerve.{v, u} O)] (hK : ∀ a b : O, KanComplex (H a b))
    (F : (hcNerve.{v, u} O) _⦋1⦌) (hF : IsMarked F) : IsEquivEdge (SSet.Edge.mk' F) := by
  let e : (Δ[1] : SSet.{max u v}) ⟶ hcNerve.{v, u} O := SSet.yonedaEquiv.symm F
  have hyF : SSet.yonedaEquiv e = F := Equiv.apply_symm_apply _ _
  -- the horn `Λ^0[2]`: `01 = e`, `02 = 1_x`
  let f0 : ∀ j : Fin 3, j ≠ 0 → ((Δ[1] : SSet.{max u v}) ⟶ hcNerve.{v, u} O) := fun j _ =>
    if j = 1 then stdSimplex.σ 0 ≫ stdSimplex.δ 1 ≫ e else e
  have hf0 : horn.IsCompatible f0 := by
    intro j k hj hk hjk
    fin_cases j <;> fin_cases k <;> simp at hj hk hjk
    simp only [f0]
    change stdSimplex.δ (1 : Fin 2) ≫ stdSimplex.σ 0 ≫ stdSimplex.δ 1 ≫ e = stdSimplex.δ (1 : Fin 2) ≫ e
    rw [← Category.assoc, K0, Category.id_comp]
  have he0 : IsIso (vArr (vArrow (SSet.yonedaEquiv (hornEdge 2 (by omega) ≫ hf0.desc)))) := by
    rw [hornEdge_two, horn.IsCompatible.ι_desc]
    change IsIso (vArr (vArrow (SSet.yonedaEquiv e)))
    rw [hyF]; exact hF
  obtain ⟨α, hα⟩ := outer_zero_fill (n := 0) hf0.desc hK (isIso_f01_of_edge hf0.desc he0)
  have hαj : ∀ (j : Fin 3) (hj : j ≠ 0), stdSimplex.δ j ≫ α = f0 j hj := fun j hj => by
    rw [← horn.ι_ι 0 j hj, Category.assoc, ← hα, horn.IsCompatible.ι_desc]
  -- the horn `Λ^2[2]`: `12 = e`, `02 = 1_y`
  let f2 : ∀ j : Fin 3, j ≠ Fin.last 2 → ((Δ[1] : SSet.{max u v}) ⟶ hcNerve.{v, u} O) := fun j _ =>
    if j = 1 then stdSimplex.σ 0 ≫ stdSimplex.δ 0 ≫ e else e
  have hf2 : horn.IsCompatible f2 := by
    intro j k hj hk hjk
    fin_cases j <;> fin_cases k <;> simp [Fin.ext_iff] at hj hk hjk
    simp only [f2]
    change stdSimplex.δ (0 : Fin 2) ≫ e = stdSimplex.δ (0 : Fin 2) ≫ stdSimplex.σ 0 ≫ stdSimplex.δ 0 ≫ e
    rw [← Category.assoc, SimpComp.δ0_σ0, Category.id_comp]
  have he2 : IsIso (vArr (vArrow (SSet.yonedaEquiv (hornEdgeLast 2 (by omega) ≫ hf2.desc)))) := by
    rw [hornEdgeLast_two, horn.IsCompatible.ι_desc]
    change IsIso (vArr (vArrow (SSet.yonedaEquiv e)))
    rw [hyF]; exact hF
  obtain ⟨β, hβ⟩ := outer_last_fill (n := 0) hf2.desc hK (isIso_fL_of_edge hf2.desc he2)
  have hβj : ∀ (j : Fin 3) (hj : j ≠ Fin.last 2), stdSimplex.δ j ≫ β = f2 j hj := fun j hj => by
    rw [← horn.ι_ι (Fin.last 2) j hj, Category.assoc, ← hβ, horn.IsCompatible.ι_desc]
  have key := isEquivEdge_of_two e (stdSimplex.δ 0 ≫ α) (stdSimplex.δ 2 ≫ β) α β
    (hαj 2 (by decide)) rfl (hαj 1 (by decide)) rfl (hβj 0 (by decide)) (hβj 1 (by decide))
  rwa [hyF] at key

end CohEq

end StableAdams.SectionedFibrationClassification
