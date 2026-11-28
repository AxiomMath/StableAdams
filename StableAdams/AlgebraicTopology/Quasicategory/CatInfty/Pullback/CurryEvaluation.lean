module

public import StableAdams.AlgebraicTopology.Quasicategory.Functor.PathEvaluation
import Mathlib.Tactic.Lemma
import StableAdams.AlgebraicTopology.Quasicategory.Core.KanComplex
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Cores and squares of equivalences: support for the derived pullback

* `toCore`: a map all of whose edges go to equivalences factors through the core;
* `square_edges`: for `Q : Δ[1] × D → Y` into a quasicategory whose two end families
  `Q(i, -)` send every edge to an equivalence and whose horizontal edges `Q(-, t)` are equivalences,
  every edge of `Δ[1] × D` goes to an equivalence (the diagonal edges by two-out-of-three).
-/

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory Simplicial Opposite

namespace StableAdams.SectionedFibrationClassification

namespace DerPB

universe u

open SSet FunComplex QCat PW StableAdams.SectionedFibrationClassification.Core

/-- The vertex `i` of `Δ[1]`. -/
abbrev vI (i : Fin 2) : (Δ[1] : SSet.{u}) _⦋0⦌ := (stdSimplex.obj₀Equiv (n := 1)).symm i

/-- **A map sending every edge to an equivalence factors through the core.** -/
noncomputable def toCore {Z Y : SSet.{u}} [Y.Quasicategory] (h : Z ⟶ Y)
    (hh : ∀ z : Z _⦋1⦌, IsEquivEdge (SSet.Edge.mk' (h.app _ z))) : Z ⟶ (core Y : SSet.{u}) :=
  Subcomplex.lift h (by
    rintro U _ ⟨z, rfl⟩ α
    change IsEquivEdge (SSet.Edge.mk' (Y.map α.op (h.app U z)))
    rw [← NatTrans.naturality_apply]
    exact hh _)

@[reassoc (attr := simp)]
lemma toCore_ι {Z Y : SSet.{u}} [Y.Quasicategory] (h : Z ⟶ Y) (hh) : toCore h hh ≫ (core Y).ι = h := rfl

lemma toCore_app {Z Y : SSet.{u}} [Y.Quasicategory] (h : Z ⟶ Y) (hh) {U : SimplexCategoryᵒᵖ} (z : Z.obj U) :
    ((toCore h hh).app U z).1 = h.app U z := rfl

/-! ### Edges of `Δ[1] × D` -/

/-- The identity edge of `Δ[1]`. -/
abbrev ι1 : (Δ[1] : SSet.{u}) _⦋1⦌ := stdSimplex.objEquiv.symm (𝟙 ⦋1⦌)

/-- The degenerate edge of `Δ[1]` at the vertex `i`. -/
abbrev dI (i : Fin 2) : (Δ[1] : SSet.{u}) _⦋1⦌ := (Δ[1] : SSet.{u}).map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op (vI i)

lemma edge_I_cases (z : (Δ[1] : SSet.{u}) _⦋1⦌) : (∃ i : Fin 2, z = dI i) ∨ z = ι1 := by
  set f := stdSimplex.objEquiv z with hf
  have hz : z = stdSimplex.objEquiv.symm f := (Equiv.symm_apply_apply _ _).symm
  have hm : f.toOrderHom 0 ≤ f.toOrderHom 1 := f.toOrderHom.monotone (by decide)
  by_cases h : f.toOrderHom 0 = f.toOrderHom 1
  · left
    refine ⟨f.toOrderHom 0, ?_⟩
    rw [hz]
    apply stdSimplex.objEquiv.injective
    ext k : 3
    rw [Equiv.apply_symm_apply]
    fin_cases k
    · rfl
    · exact h.symm
  · right
    rw [hz]
    apply stdSimplex.objEquiv.injective
    rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    have h0 : f.toOrderHom 0 = 0 := by
      have := lt_of_le_of_ne hm h
      revert this; generalize f.toOrderHom 0 = x; generalize f.toOrderHom 1 = y
      intro hxy; fin_cases x <;> fin_cases y <;> simp_all
    have h1 : f.toOrderHom 1 = 1 := by
      have := lt_of_le_of_ne hm h
      revert this; generalize f.toOrderHom 0 = x; generalize f.toOrderHom 1 = y
      intro hxy; fin_cases x <;> fin_cases y <;> simp_all
    ext k : 3
    fin_cases k
    · exact h0
    · exact h1

/-- The `2`-simplex `(0, 1, 1)` of `Δ[1]`. -/
abbrev ι011 : (Δ[1] : SSet.{u}) _⦋2⦌ := stdSimplex.objEquiv.symm PW.τ011

lemma ι011_δ₂ : (Δ[1] : SSet.{u}).δ 2 ι011 = ι1 := by
  apply stdSimplex.objEquiv.injective
  ext k : 3; fin_cases k <;> rfl

lemma ι011_δ₀ : (Δ[1] : SSet.{u}).δ 0 ι011 = dI 1 := by
  apply stdSimplex.objEquiv.injective
  ext k : 3; fin_cases k <;> rfl

lemma ι011_δ₁ : (Δ[1] : SSet.{u}).δ 1 ι011 = ι1 := by
  apply stdSimplex.objEquiv.injective
  ext k : 3; fin_cases k <;> rfl

lemma τ001_δ₂ {D : SSet.{u}} (z : D _⦋1⦌) :
    D.δ 2 (D.map PW.τ001.op z) = D.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op (D.δ 1 z) := by
  have e : SimplexCategory.δ 2 ≫ PW.τ001 = SimplexCategory.const ⦋1⦌ ⦋0⦌ 0 ≫ SimplexCategory.δ 1 := by
    ext k : 3; fin_cases k <;> rfl
  simp only [SimplicialObject.δ]
  rw [← Functor.map_comp_apply, ← Functor.map_comp_apply, ← op_comp, ← op_comp, e]

lemma τ001_δ₀ {D : SSet.{u}} (z : D _⦋1⦌) : D.δ 0 (D.map PW.τ001.op z) = z := by
  have e : SimplexCategory.δ 0 ≫ PW.τ001 = 𝟙 _ := by
    ext k : 3; fin_cases k <;> rfl
  simp only [SimplicialObject.δ]
  rw [← Functor.map_comp_apply, ← op_comp, e, op_id, Functor.map_id_apply]

lemma τ001_δ₁ {D : SSet.{u}} (z : D _⦋1⦌) : D.δ 1 (D.map PW.τ001.op z) = z := by
  have e : SimplexCategory.δ 1 ≫ PW.τ001 = 𝟙 _ := by
    ext k : 3; fin_cases k <;> rfl
  simp only [SimplicialObject.δ]
  rw [← Functor.map_comp_apply, ← op_comp, e, op_id, Functor.map_id_apply]

/-- **Edges of a square-shaped family.** For `Q : Δ[1] × D → Y` into a quasicategory, if the end
families `Q(i, -)` send every edge to an equivalence and every horizontal edge `Q(-, t)` is an
equivalence, then every edge of `Δ[1] × D` goes to an equivalence. -/
theorem square_edges {D Y : SSet.{u}} [Y.Quasicategory] (Q : (Δ[1] : SSet.{u}) ⊗ D ⟶ Y)
    (hv : ∀ (i : Fin 2) (z : D _⦋1⦌), IsEquivEdge (SSet.Edge.mk' (Q.app _ ((dI i, z) : ((Δ[1] : SSet.{u}) ⊗ D) _⦋1⦌))))
    (hh : ∀ t : D _⦋0⦌, IsEquivEdge (SSet.Edge.mk'
      (Q.app _ ((ι1, D.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op t) : ((Δ[1] : SSet.{u}) ⊗ D) _⦋1⦌))))
    (z : ((Δ[1] : SSet.{u}) ⊗ D) _⦋1⦌) : IsEquivEdge (SSet.Edge.mk' (Q.app _ z)) := by
  obtain ⟨z₁, z₂⟩ := z
  rcases edge_I_cases z₁ with ⟨i, rfl⟩ | rfl
  · exact hv i z₂
  · let w : ((Δ[1] : SSet.{u}) ⊗ D) _⦋2⦌ := (ι011, D.map PW.τ001.op z₂)
    have h := (Core.edges_two_of_three (Q.app _ w)).1
    have e₂ : Y.δ 2 (Q.app _ w) = Q.app _ ((ι1, D.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op (D.δ 1 z₂)) :
        ((Δ[1] : SSet.{u}) ⊗ D) _⦋1⦌) := by
      rw [SimplicialObject.δ, ← NatTrans.naturality_apply]
      change Q.app _ ((Δ[1] : SSet.{u}).δ 2 ι011, D.δ 2 (D.map PW.τ001.op z₂)) = _
      rw [ι011_δ₂, τ001_δ₂]
    have e₀ : Y.δ 0 (Q.app _ w) = Q.app _ ((dI 1, z₂) : ((Δ[1] : SSet.{u}) ⊗ D) _⦋1⦌) := by
      rw [SimplicialObject.δ, ← NatTrans.naturality_apply]
      change Q.app _ ((Δ[1] : SSet.{u}).δ 0 ι011, D.δ 0 (D.map PW.τ001.op z₂)) = _
      rw [ι011_δ₀, τ001_δ₀]
    have e₁ : Y.δ 1 (Q.app _ w) = Q.app _ ((ι1, z₂) : ((Δ[1] : SSet.{u}) ⊗ D) _⦋1⦌) := by
      rw [SimplicialObject.δ, ← NatTrans.naturality_apply]
      change Q.app _ ((Δ[1] : SSet.{u}).δ 1 ι011, D.δ 1 (D.map PW.τ001.op z₂)) = _
      rw [ι011_δ₁, τ001_δ₁]
    rw [e₂, e₀, e₁] at h
    exact h (hh _) (hv 1 z₂)

end DerPB

end StableAdams.SectionedFibrationClassification
