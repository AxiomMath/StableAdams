module

public import StableAdams.AlgebraicTopology.SimplicialSet.Realization.PiZero
import Mathlib.Tactic.Lemma

@[expose] public section

/-!
# Points of the geometric realization

For a simplicial set `K`, every point of `|K|` is the image `simplex s t` of a point `t` of a
topological simplex under the characteristic map of some simplex `s`. Characteristic maps are
natural in `K`, and they satisfy the face/degeneracy relation
`simplex (K.map θ.op s) t = simplex s (θ_* t)`.
These are the point-level inputs of the product comparison,
stated for the realization `SSet.toTop` of the pinned Mathlib.
-/

open CategoryTheory Opposite Simplicial

universe u

namespace StableAdams.GammaSpaceHomotopyTheory

namespace RealizationPiZero

variable {K L : SSet.{u}}

lemma simplex_apply {n : ℕ} (s : K _⦋n⦌) (t : stdSimplex ℝ (Fin (n + 1))) :
    simplex s t = SSet.toTop.map (SSet.yonedaEquiv.symm s)
      (SSet.toTopSimplex.inv.app ⦋n⦌ ((SimplexCategory.toTopSet ⦋n⦌).symm t)) := by
  have h := sSetTopAdj_unit_app_app_down K (op ⦋n⦌) s
  unfold simplex
  change ConcreteCategory.hom ((sSetTopAdj.unit.app K).app (op ⦋n⦌) s).down
    ((SimplexCategory.toTopSet ⦋n⦌).symm t) = _
  rw [h]
  rfl

/-- Characteristic maps are natural. -/
lemma simplex_naturality (f : K ⟶ L) {n : ℕ} (s : K _⦋n⦌) (t : stdSimplex ℝ (Fin (n + 1))) :
    SSet.toTop.map f (simplex s t) = simplex (f.app _ s) t := by
  rw [simplex_apply, simplex_apply, ← SSet.yonedaEquiv_symm_comp, Functor.map_comp]
  rfl

/-- The face/degeneracy relation. -/
lemma simplex_map {m n : ℕ} (θ : ⦋m⦌ ⟶ ⦋n⦌) (s : K _⦋n⦌) (t : stdSimplex ℝ (Fin (m + 1))) :
    simplex (K.map θ.op s) t = simplex s (stdSimplex.map θ.toOrderHom t) := by
  rw [simplex_apply, simplex_apply, ← SSet.yonedaEquiv_symm_naturality_left, Functor.map_comp]
  change SSet.toTop.map (SSet.yonedaEquiv.symm s)
      (SSet.toTop.map (SSet.stdSimplex.map θ) (SSet.toTopSimplex.inv.app ⦋m⦌
        ((SimplexCategory.toTopSet ⦋m⦌).symm t))) = _
  have := ConcreteCategory.congr_hom (SSet.toTopSimplex.inv.naturality θ)
    ((SimplexCategory.toTopSet ⦋m⦌).symm t)
  change SSet.toTopSimplex.inv.app ⦋n⦌ (SimplexCategory.toTop.map θ
      ((SimplexCategory.toTopSet ⦋m⦌).symm t)) =
    SSet.toTop.map (SSet.stdSimplex.map θ) (SSet.toTopSimplex.inv.app ⦋m⦌
      ((SimplexCategory.toTopSet ⦋m⦌).symm t)) at this
  rw [← this, SimplexCategory.toTop_map_toTopSet_symm]
  rfl

/-- Every point of `|K|` lies in the image of a characteristic map. -/
lemma exists_simplex (z : |K|) :
    ∃ (n : ℕ) (s : K _⦋n⦌) (t : stdSimplex ℝ (Fin (n + 1))), simplex s t = z := by
  let Y : TopCat.{u} := TopCat.trivial.obj (ULift.{u} Prop)
  let f : |K| ⟶ Y := @TopCat.ofHom _ _ _ ⊤ (@ContinuousMap.mk _ _ _ ⊤
    (fun z => ⟨∃ (n : ℕ) (s : K _⦋n⦌) (t : stdSimplex ℝ (Fin (n + 1))), simplex s t = z⟩)
    continuous_top)
  let g : |K| ⟶ Y := @TopCat.ofHom _ _ _ ⊤
    (@ContinuousMap.mk _ _ _ ⊤ (fun _ => ⟨True⟩) continuous_top)
  have hfg : f = g := by
    apply (sSetTopAdj.homEquiv _ _).injective
    ext n s
    induction n using Opposite.rec with | op n => ?_
    obtain ⟨k⟩ := n
    apply (TopCat.toSSetObjEquivSet _ _).injective
    ext w
    rw [Adjunction.homEquiv_unit, Adjunction.homEquiv_unit]
    change ULift.up (∃ (n : ℕ) (s' : K _⦋n⦌) (t : stdSimplex ℝ (Fin (n + 1))),
      simplex s' t = simplex s w) = ULift.up True
    exact congrArg ULift.up (propext ⟨fun _ => trivial, fun _ => ⟨k, s, w, rfl⟩⟩)
  have := congrArg (fun h : |K| ⟶ Y => (h z).down) hfg
  have h : (∃ (n : ℕ) (s : K _⦋n⦌) (t : stdSimplex ℝ (Fin (n + 1))), simplex s t = z) = True :=
    this
  exact h ▸ trivial

/-- The characteristic map of the top simplex of `Δ[n]`. -/
noncomputable def stdSimplexHomeo (n : ℕ) : stdSimplex ℝ (Fin (n + 1)) ≃ₜ |Δ[n]| :=
  (SimplexCategory.toTopSet ⦋n⦌).symm.trans (TopCat.homeoOfIso (SSet.toTopSimplex.app ⦋n⦌).symm)

lemma simplex_stdSimplex {m n : ℕ} (α : (Δ[n] : SSet.{u}) _⦋m⦌)
    (t : stdSimplex ℝ (Fin (m + 1))) :
    simplex α t = stdSimplexHomeo n
      (stdSimplex.map (SSet.stdSimplex.objEquiv α).toOrderHom t) := by
  have hα : α = (Δ[n] : SSet.{u}).map (SSet.stdSimplex.objEquiv α).op
      (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋n⦌)) := by
    rw [SSet.stdSimplex.map_objEquiv_symm, Category.comp_id]
    exact (Equiv.symm_apply_apply _ _).symm
  conv_lhs => rw [hα]
  rw [simplex_map, simplex_apply]
  have : SSet.yonedaEquiv.symm (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋n⦌) : (Δ[n] : SSet.{u}) _⦋n⦌) =
      𝟙 _ := by
    apply SSet.yonedaEquiv.injective
    rw [Equiv.apply_symm_apply]
    rfl
  rw [this, CategoryTheory.Functor.map_id]
  rfl

end RealizationPiZero

end StableAdams.GammaSpaceHomotopyTheory
