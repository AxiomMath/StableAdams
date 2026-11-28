module

public import Mathlib.Combinatorics.Quiver.ReflQuiver
public import StableAdams.AlgebraicTopology.Quasicategory.Slice.VertexSlice
import Mathlib.AlgebraicTopology.Quasicategory.Nerve
import Mathlib.CategoryTheory.Sites.LocalSite
import Mathlib.RingTheory.WittVector.IsPoly
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.ReduceModChar
import StableAdams.AlgebraicTopology.GammaSpace.FinitePointedSet.Basic
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Ordered simplices: quasicategory, vertex determination and right mapping points

* `Δ[n]` is a quasicategory (it is isomorphic to the nerve of `[n]`);
* maps into `Δ[n]` are determined by their values on vertices;
* for vertices `u ≤ w` of `Δ[n]`, the right mapping space `Map^R_{Δ[n]}(u, w)` has exactly one simplex in
  every degree, so it is terminal.

Supporting `fully-faithful-inner-fibration-positive-boundary-reduction`.
-/

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory Simplicial Opposite MorphismProperty

namespace StableAdams.SectionedFibrationClassification

universe u

namespace FFB

open SSet OrdJoin SSet.stdSimplex

/-- **`Δ[n]` is a quasicategory.** -/
instance stdSimplex_quasicategory (n : ℕ) : Quasicategory (Δ[n] : SSet.{u}) := by
  have h₁ : InnerFibration (terminal.from (nerve (ULift.{u} (Fin (n + 1))))) :=
    (quasicategory_iff_innerFibration _).1 inferInstance
  have h₂ : innerFibrations ((stdSimplex.isoNerve.{u} n).hom ≫ terminal.from _) :=
    innerFibrations.comp_mem _ _ (innerFibrations.of_isIso _) (mem_innerFibrations _)
  exact (quasicategory_iff_of_isTerminal (X := (Δ[n] : SSet.{u})) (Y := ⊤_ SSet.{u})
    ((stdSimplex.isoNerve.{u} n).hom ≫ terminal.from _) terminalIsTerminal).2 ⟨h₂⟩

/-- The `k`-th vertex of a simplex. -/
abbrev vert {X : SSet.{u}} {U : SimplexCategoryᵒᵖ} (s : X.obj U) (k : Fin (U.unop.len + 1)) : X _⦋0⦌ :=
  X.map (SimplexCategory.const ⦋0⦌ U.unop k).op s

lemma objEquiv_vert {n : ℕ} {U : SimplexCategoryᵒᵖ} (s : (Δ[n] : SSet.{u}).obj U) (k : Fin (U.unop.len + 1)) :
    (stdSimplex.objEquiv (vert s k)).toOrderHom 0 = (stdSimplex.objEquiv s).toOrderHom k := rfl

/-- **Maps into `Δ[n]` are determined by vertices.** -/
lemma ext_vertices {K : SSet.{u}} {n : ℕ} (f g : K ⟶ Δ[n]) (h : ∀ x : K _⦋0⦌, f.app _ x = g.app _ x) : f = g := by
  ext U s
  apply stdSimplex.objEquiv.injective
  ext k : 3
  have hf : ∀ φ : K ⟶ Δ[n], (stdSimplex.objEquiv (φ.app U s)).toOrderHom k =
      (stdSimplex.objEquiv (φ.app _ (vert s k))).toOrderHom 0 := by
    intro φ
    rw [vert, NatTrans.naturality_apply]
    rfl
  exact (hf f).trans ((congrArg (fun t => (stdSimplex.objEquiv t).toOrderHom 0) (h _)).trans (hf g).symm)

/-- A vertex of `Δ[n]` is determined by its value. -/
lemma vertex_ext {n : ℕ} {a b : (Δ[n] : SSet.{u}) _⦋0⦌}
    (h : (stdSimplex.objEquiv a).toOrderHom 0 = (stdSimplex.objEquiv b).toOrderHom 0) : a = b := by
  apply stdSimplex.objEquiv.injective
  ext k : 3
  rw [Subsingleton.elim k 0]
  exact h

/-- **A map `Δ[n] → Δ[n]` fixing every vertex is the identity.** -/
lemma eq_id_of_vertices {n : ℕ} (g : (Δ[n] : SSet.{u}) ⟶ Δ[n])
    (h : ∀ x : (Δ[n] : SSet.{u}) _⦋0⦌, g.app _ x = x) : g = 𝟙 _ :=
  ext_vertices g (𝟙 _) h

/-! ### Right mapping spaces in `Δ[n]` -/

variable {n : ℕ} (u w : (Δ[n] : SSet.{u}) _⦋0⦌)

/-- The order map `[q + 1] → [n]`, `k ↦ u` for `k ≤ q`, `q + 1 ↦ w`. -/
def ptHom (huw : (stdSimplex.objEquiv u).toOrderHom 0 ≤ (stdSimplex.objEquiv w).toOrderHom 0) (q : ℕ) :
    ⦋q + 1 + 0⦌ ⟶ ⦋n⦌ :=
  SimplexCategory.Hom.mk ⟨fun k => if k = Fin.last _ then (stdSimplex.objEquiv w).toOrderHom 0
      else (stdSimplex.objEquiv u).toOrderHom 0, by
    intro a b hab
    dsimp only
    split_ifs with h₁ h₂ h₂
    · exact le_rfl
    · exact absurd (h₁ ▸ hab) (by intro h; exact h₂ (le_antisymm (Fin.le_last _) h))
    · exact huw
    · exact le_rfl⟩

lemma vertex_join {q : ℕ} (x : (J q (⊤ : (Δ[0] : SSet.{u}).Subcomplex)) _⦋0⦌) :
    (∃ k : Fin (q + 1), x = (preIncl (q := q) (⊤ : (Δ[0] : SSet.{u}).Subcomplex)).app _ (stdSimplex.const q k _)) ∨
      x = (sufIncl (⊤ : (Δ[q] : SSet.{u}).Subcomplex) ⊤).app _ ⟨stdSimplex.const 0 0 _, trivial⟩ := by
  let v := (stdSimplex.objEquiv x.1).toOrderHom 0
  by_cases hv : v.val ≤ q
  · refine Or.inl ⟨⟨v, by omega⟩, Subtype.ext (vertex_ext ?_)⟩
    rfl
  · refine Or.inr (Subtype.ext (vertex_ext ?_))
    apply Fin.ext
    change v.val = q + 1 + 0
    have := v.isLt
    simp only [SimplexCategory.len_mk] at this
    omega

/-- Two simplices of `Map^R_{Δ[n]}(u, w)` are equal. -/
lemma rightMap_subsingleton {U : SimplexCategoryᵒᵖ} (f f' : (rightMap u w).obj U) : f = f' := by
  apply Subtype.ext; apply Subtype.ext
  apply ext_vertices
  intro x
  rcases vertex_join x with ⟨k, rfl⟩ | rfl
  · have h₁ := congrArg (fun F : (Δ[U.unop.len] : SSet.{u}) ⟶ Δ[n] =>
      F.app (op ⦋0⦌) (stdSimplex.const U.unop.len k (op ⦋0⦌))) f.2
    have h₂ := congrArg (fun F : (Δ[U.unop.len] : SSet.{u}) ⟶ Δ[n] =>
      F.app (op ⦋0⦌) (stdSimplex.const U.unop.len k (op ⦋0⦌))) f'.2
    exact h₁.trans h₂.symm
  · have h₁ := congrArg (fun F : ((⊤ : (Δ[0] : SSet.{u}).Subcomplex) : SSet.{u}) ⟶ Δ[n] =>
      F.app (op ⦋0⦌) ⟨stdSimplex.const 0 0 _, trivial⟩) f.1.2
    have h₂ := congrArg (fun F : ((⊤ : (Δ[0] : SSet.{u}).Subcomplex) : SSet.{u}) ⟶ Δ[n] =>
      F.app (op ⦋0⦌) ⟨stdSimplex.const 0 0 _, trivial⟩) f'.1.2
    exact h₁.trans h₂.symm

/-- The simplex of `Map^R_{Δ[n]}(u, w)` in degree `q`, for `u ≤ w`. -/
noncomputable def rightMapPt (huw : (stdSimplex.objEquiv u).toOrderHom 0 ≤ (stdSimplex.objEquiv w).toOrderHom 0)
    (U : SimplexCategoryᵒᵖ) : (rightMap u w).obj U :=
  ⟨⟨(join ⊤ ⊤).ι ≫ SSet.stdSimplex.map (ptHom u w huw U.unop.len), by
    apply ext_vertices
    intro x
    apply vertex_ext
    have hx : (stdSimplex.objEquiv x.1).toOrderHom 0 = 0 := Subsingleton.elim _ _
    change (if suf U.unop.len ((stdSimplex.objEquiv x.1).toOrderHom 0) = Fin.last _ then
      (stdSimplex.objEquiv w).toOrderHom 0 else (stdSimplex.objEquiv u).toOrderHom 0) =
      (stdSimplex.objEquiv w).toOrderHom ((stdSimplex.objEquiv x.1).toOrderHom 0)
    rw [hx, ite_eq_left (Fin.ext (by simp [suf]))]⟩, by
    apply ext_vertices
    intro x
    apply vertex_ext
    have hne : pre 0 ((stdSimplex.objEquiv x).toOrderHom 0) ≠ Fin.last _ := by
      intro h
      have h1 := congrArg Fin.val h
      have h2 := ((stdSimplex.objEquiv x).toOrderHom 0).isLt
      simp only [pre, Fin.val_last, SimplexCategory.len_mk] at h1 h2
      omega
    exact ite_eq_right hne⟩

end FFB

end StableAdams.SectionedFibrationClassification
