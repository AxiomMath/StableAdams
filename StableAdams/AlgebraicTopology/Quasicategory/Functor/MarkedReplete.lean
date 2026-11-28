module

public import StableAdams.AlgebraicTopology.Quasicategory.Functor.PointwiseEquivalence
public import StableAdams.AlgebraicTopology.Quasicategory.Functor.MarkedSubobject
import Mathlib.Tactic.Lemma
import StableAdams.AlgebraicTopology.GammaSpace.FinitePointedSet.Basic
import StableAdams.AlgebraicTopology.Quasicategory.Core.KanComplex
import StableAdams.AlgebraicTopology.Quasicategory.MappingSpace.StdSimplex
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Marked functor powers: repleteness and full subquasicategory

`E^A_W` is a full subquasicategory of `E^A` (inner horns have all their vertices), and it is replete:
along an equivalence edge `Φ` of `E^A`, one endpoint is marked iff the other is (the square
`(s, t) ↦ Φ(w(s), t)` on each `w ∈ W`, with equivalence sides `Φ_{w(0)}, Φ_{w(1)}`, and edge
two-out-of-three on its two triangles).
-/

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory Simplicial Opposite MorphismProperty

namespace StableAdams.SectionedFibrationClassification

universe u

namespace MarkedFun

open SSet FunComplex QCat PW

variable (A : SSet.{u}) (W : Set (A _⦋1⦌)) (E : SSet.{u}) [E.Quasicategory]

lemma cv_eq_toPt (i : Fin 2) : PW.cv 1 i = RelNerve.toPt (Δ[1] : SSet.{u}) ≫ SSet.stdSimplex.δ (1 - i) := by
  apply FFB.ext_vertices
  intro x
  apply FFB.vertex_ext
  fin_cases i <;> rfl

/-- An edge of `E^A` as a map. -/
abbrev asMap (Φ : (Fun A E) _⦋1⦌) : A ⊗ Δ[1] ⟶ E := Φ

/-- The square of `Φ` on `w`. -/
noncomputable abbrev sq (Φ : (Fun A E) _⦋1⦌) (w : A _⦋1⦌) : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ E :=
  (SSet.yonedaEquiv.symm w ▷ Δ[1]) ≫ asMap A E Φ

lemma sq_side (Φ : (Fun A E) _⦋1⦌) (w : A _⦋1⦌) (i : Fin 2) :
    SSet.yonedaEquiv (lift (PW.cv 1 i) (𝟙 _) ≫ sq A E Φ w) = (evalAt (A.δ (1 - i) w)).app _ Φ := by
  change SSet.yonedaEquiv (lift (PW.cv 1 i) (𝟙 _) ≫ (SSet.yonedaEquiv.symm w ▷ Δ[1]) ≫ asMap A E Φ) =
    SSet.yonedaEquiv (lift (RelNerve.toPt _ ≫ SSet.yonedaEquiv.symm (A.δ (1 - i) w)) (𝟙 _) ≫ asMap A E Φ)
  rw [← Category.assoc, lift_whiskerRight, cv_eq_toPt, Category.assoc,
    SSet.stdSimplex.δ_comp_yonedaEquiv_symm]

lemma onEdge_face (Φ : (Fun A E) _⦋1⦌) (w : A _⦋1⦌) (i : Fin 2) :
    SSet.yonedaEquiv (lift (𝟙 _) (PW.cv 1 i) ≫ sq A E Φ w) = onEdge A E ((Fun A E).δ (1 - i) Φ) w := by
  change SSet.yonedaEquiv (lift (𝟙 _) (PW.cv 1 i) ≫ (SSet.yonedaEquiv.symm w ▷ Δ[1]) ≫ asMap A E Φ) =
    (asMap A E Φ).app _ ((A ◁ SSet.stdSimplex.map (SimplexCategory.δ (1 - i))).app _ _)
  rw [← Category.assoc, lift_whiskerRight, Category.id_comp, SSet.yonedaEquiv_comp]
  congr 1
  apply Prod.ext
  · exact SSet.yonedaEquiv_symm_app_id w |>.trans rfl
  · apply stdSimplex.objEquiv.injective
    ext k : 3
    fin_cases i <;> rfl

lemma onEdge_face₀ (Φ : (Fun A E) _⦋1⦌) (w : A _⦋1⦌) :
    SSet.yonedaEquiv (lift (𝟙 _) (PW.cv 1 0) ≫ sq A E Φ w) = onEdge A E ((Fun A E).δ 1 Φ) w :=
  onEdge_face A E Φ w 0

lemma onEdge_face₁ (Φ : (Fun A E) _⦋1⦌) (w : A _⦋1⦌) :
    SSet.yonedaEquiv (lift (𝟙 _) (PW.cv 1 1) ≫ sq A E Φ w) = onEdge A E ((Fun A E).δ 0 Φ) w :=
  onEdge_face A E Φ w 1

/-- **Repleteness**: along an equivalence edge, one endpoint is marked iff the other is. -/
theorem replete (Φ : (Fun A E) _⦋1⦌) (hΦ : IsEquivEdge (SSet.Edge.mk' Φ)) :
    IsMarked A W E ((Fun A E).δ 1 Φ) ↔ IsMarked A W E ((Fun A E).δ 0 Φ) := by
  have hev := (isEquivEdge_fun_iff Φ).1 hΦ
  have side : ∀ (w : A _⦋1⦌) (i : Fin 2),
      IsEquivEdge (SSet.Edge.mk' (SSet.yonedaEquiv (lift (PW.cv 1 i) (𝟙 _) ≫ sq A E Φ w))) := by
    intro w i; rw [sq_side]; exact hev _
  let s₁ := fun w => SSet.yonedaEquiv (T₁.{u} ≫ sq A E Φ w)
  let s₂ := fun w => SSet.yonedaEquiv (T₂.{u} ≫ sq A E Φ w)
  have f₁₂ : ∀ w, E.δ 2 (s₁ w) = SSet.yonedaEquiv (lift (𝟙 _) (PW.cv 1 0) ≫ sq A E Φ w) := fun w => by
    rw [face_yoneda, ← Category.assoc, T₁_δ₂]
  have f₁₀ : ∀ w, E.δ 0 (s₁ w) = SSet.yonedaEquiv (lift (PW.cv 1 1) (𝟙 _) ≫ sq A E Φ w) := fun w => by
    rw [face_yoneda, ← Category.assoc, T₁_δ₀]
  have f₁₁ : ∀ w, E.δ 1 (s₁ w) = SSet.yonedaEquiv (lift (𝟙 _) (𝟙 _) ≫ sq A E Φ w) := fun w => by
    rw [face_yoneda, ← Category.assoc, T₁_δ₁]
  have f₂₂ : ∀ w, E.δ 2 (s₂ w) = SSet.yonedaEquiv (lift (PW.cv 1 0) (𝟙 _) ≫ sq A E Φ w) := fun w => by
    rw [face_yoneda, ← Category.assoc, T₂_δ₂]
  have f₂₀ : ∀ w, E.δ 0 (s₂ w) = SSet.yonedaEquiv (lift (𝟙 _) (PW.cv 1 1) ≫ sq A E Φ w) := fun w => by
    rw [face_yoneda, ← Category.assoc, T₂_δ₀]
  have f₂₁ : ∀ w, E.δ 1 (s₂ w) = SSet.yonedaEquiv (lift (𝟙 _) (𝟙 _) ≫ sq A E Φ w) := fun w => by
    rw [face_yoneda, ← Category.assoc, T₂_δ₁]
  constructor
  · intro hm w hw
    have h0 := hm w hw
    rw [← onEdge_face₀ A E Φ w] at h0
    have hd := (Core.edges_two_of_three (s₁ w)).1 (by rw [f₁₂]; exact h0) (by rw [f₁₀]; exact side w 1)
    rw [f₁₁] at hd
    have := (Core.edges_two_of_three (s₂ w)).2.1 (by rw [f₂₂]; exact side w 0) (by rw [f₂₁]; exact hd)
    rw [f₂₀, onEdge_face₁] at this
    exact this
  · intro hm w hw
    have h1 := hm w hw
    rw [← onEdge_face₁ A E Φ w] at h1
    have hd := (Core.edges_two_of_three (s₂ w)).1 (by rw [f₂₂]; exact side w 0) (by rw [f₂₀]; exact h1)
    rw [f₂₁] at hd
    have := (Core.edges_two_of_three (s₁ w)).2.2 (by rw [f₁₀]; exact side w 1) (by rw [f₁₁]; exact hd)
    rw [f₁₂, onEdge_face₀] at this
    exact this

/-! ### Full subquasicategory -/

/-- Every vertex of `Δ[n + 2]` lies in every horn. -/
lemma vertex_mem_horn {n : ℕ} (i : Fin (n + 3)) (x : (Δ[n + 2] : SSet.{u}) _⦋0⦌) : x ∈ (horn (n + 2) i).obj _ := by
  rw [mem_horn_iff_notMem_range]
  let v := (stdSimplex.objEquiv x).toOrderHom 0
  have hcard : (({i, v} : Finset (Fin (n + 3))).card) < (Finset.univ : Finset (Fin (n + 3))).card := by
    rw [Finset.card_univ, Fintype.card_fin]
    exact lt_of_le_of_lt (Finset.card_le_two) (by omega)
  obtain ⟨j, -, hj⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj
  refine ⟨j, hj.1, fun ⟨k, hk⟩ => hj.2 ?_⟩
  rw [← hk, Subsingleton.elim k 0]
  rfl

/-- **`E^A_W` is a quasicategory** (a full subquasicategory of `E^A`). -/
instance markedFun_quasicategory : Quasicategory (markedFun A W E : SSet.{u}) where
  hornFilling' n i σ₀ h0 hn := by
    obtain ⟨σ, hσ⟩ := Quasicategory.hornFilling' (σ₀ ≫ (markedFun A W E).ι) h0 hn
    have hmem : ∀ x : (Δ[n + 2] : SSet.{u}) _⦋0⦌, IsMarked A W E (σ.app _ x) := by
      intro x
      have := congrArg (fun F => F.app _ (⟨x, vertex_mem_horn i x⟩ :
        ((horn (n + 2) i : (Δ[n + 2] : SSet.{u}).Subcomplex) : SSet.{u}) _⦋0⦌)) hσ
      change ((σ₀.app _ ⟨x, _⟩).1) = σ.app _ x at this
      rw [← this]
      have h0 := (σ₀.app _ ⟨x, vertex_mem_horn i x⟩).2 0
      unfold vertexAt at h0
      rwa [show SimplexCategory.const ⦋0⦌ (op ⦋0⦌ : SimplexCategoryᵒᵖ).unop 0 = 𝟙 _ from by
        ext t : 3; exact Subsingleton.elim (α := Fin 1) _ _, op_id, Functor.map_id_apply] at h0
    let L : (Δ[n + 2] : SSet.{u}) ⟶ (markedFun A W E : SSet.{u}) := Subcomplex.lift σ (by
      rintro U _ ⟨x, rfl⟩ k
      change IsMarked A W E ((Fun A E).map _ (σ.app U x))
      rw [← NatTrans.naturality_apply]
      exact hmem _)
    refine ⟨L, ?_⟩
    rw [← cancel_mono (markedFun A W E).ι, Category.assoc]
    exact hσ

end MarkedFun

end StableAdams.SectionedFibrationClassification
