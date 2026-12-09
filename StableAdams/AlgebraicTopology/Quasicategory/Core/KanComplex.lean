module

public import StableAdams.AlgebraicTopology.Quasicategory.Core.Basic
import Mathlib.CategoryTheory.Sites.LocalSite
import Mathlib.Tactic.Basify
import Mathlib.Tactic.ENatToNat
import Mathlib.Tactic.Lemma
import StableAdams.AlgebraicTopology.Quasicategory.Equivalence.ArrowObjectOpposite
import StableAdams.AlgebraicTopology.Quasicategory.OuterHorn.LastHorn
import StableAdams.AlgebraicTopology.SimplicialSet.KanComplex.EdgeInverse
import StableAdams.AlgebraicTopology.Quasicategory.OuterHorn.MarkedRectangle
import StableAdams.AlgebraicTopology.Quasicategory.Equivalence.HomotopyCategory
import StableAdams.AlgebraicTopology.SimplicialCategory.ComponentInverse
import StableAdams.AlgebraicTopology.SimplicialSet.AnodyneExtensions.EndpointCylinder
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The core of a quasicategory is Kan

For a quasicategory `X`, `X^≃` fills every horn: inner horns are filled in `X` (in dimension two the
long edge is a composite of equivalences; in higher dimensions every edge is prescribed); outer
horns of dimension `≥ 2` by the relative inverse-edge horn theorems for `X → ∗` (their first resp.
last edge is an equivalence, with one inverse and both triangles); one-dimensional horns by constant
edges. Every map from a Kan complex lands in the core.
-/

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory Simplicial Opposite HomotopicalAlgebra

namespace StableAdams.SectionedFibrationClassification

universe u

namespace Core

open SSet FunComplex QCat SSet.modelCategoryQuillen

variable {X : SSet.{u}} [X.Quasicategory]

/-! ### Edges -/

lemma isEquivEdge_mk'_iff {a b : X _⦋0⦌} (e : X.Edge a b) :
    IsEquivEdge e ↔ IsEquivEdge (SSet.Edge.mk' e.edge) := isEquivEdge_congr _ _ rfl

/-- Degenerate edges are equivalences. -/
lemma isEquivEdge_degen (v : X _⦋0⦌) : IsEquivEdge (SSet.Edge.mk' (X.σ 0 v)) :=
  (isEquivEdge_congr (SSet.Edge.id v) (SSet.Edge.mk' (X.σ 0 v)) rfl).1 (isEquivEdge_id v)

/-- **Two out of three for the edges of a triangle.** -/
lemma edges_two_of_three (s : X _⦋2⦌) :
    (IsEquivEdge (SSet.Edge.mk' (X.δ 2 s)) → IsEquivEdge (SSet.Edge.mk' (X.δ 0 s)) →
        IsEquivEdge (SSet.Edge.mk' (X.δ 1 s))) ∧
      (IsEquivEdge (SSet.Edge.mk' (X.δ 2 s)) → IsEquivEdge (SSet.Edge.mk' (X.δ 1 s)) →
        IsEquivEdge (SSet.Edge.mk' (X.δ 0 s))) ∧
      (IsEquivEdge (SSet.Edge.mk' (X.δ 0 s)) → IsEquivEdge (SSet.Edge.mk' (X.δ 1 s)) →
        IsEquivEdge (SSet.Edge.mk' (X.δ 2 s))) := by
  obtain ⟨x₀, x₁, x₂, e₀₁, e₁₂, e₀₂, h, rfl⟩ := SSet.Edge.CompStruct.exists_of_simplex s
  have hc : cls e₀₁ ≫ cls e₁₂ = cls e₀₂ := (tri_iff _ _ _).1 ⟨h⟩
  have r₂ : IsEquivEdge (SSet.Edge.mk' (X.δ 2 h.simplex)) ↔ IsEquivEdge e₀₁ :=
    isEquivEdge_congr _ _ h.d₂
  have r₀ : IsEquivEdge (SSet.Edge.mk' (X.δ 0 h.simplex)) ↔ IsEquivEdge e₁₂ :=
    isEquivEdge_congr _ _ h.d₀
  have r₁ : IsEquivEdge (SSet.Edge.mk' (X.δ 1 h.simplex)) ↔ IsEquivEdge e₀₂ :=
    isEquivEdge_congr _ _ h.d₁
  rw [r₂, r₀, r₁]
  refine ⟨fun h₁ h₂ => ?_, fun h₁ h₂ => ?_, fun h₁ h₂ => ?_⟩
  · have : IsIso (cls e₀₁) := h₁
    have : IsIso (cls e₁₂) := h₂
    change IsIso (cls e₀₂)
    rw [← hc]; infer_instance
  · have : IsIso (cls e₀₁) := h₁
    have : IsIso (cls e₀₂) := h₂
    have : IsIso (cls e₀₁ ≫ cls e₁₂) := by rw [hc]; infer_instance
    exact IsIso.of_isIso_comp_left (cls e₀₁) (cls e₁₂)
  · have : IsIso (cls e₁₂) := h₁
    have : IsIso (cls e₀₂) := h₂
    have : IsIso (cls e₀₁ ≫ cls e₁₂) := by rw [hc]; infer_instance
    exact IsIso.of_isIso_comp_right (cls e₀₁) (cls e₁₂)

/-- A map from a standard simplex lands in the core when all its edges are equivalences. -/
lemma mem_core_of_edges {N : ℕ} (σ : (Δ[N] : SSet.{u}) ⟶ X)
    (h : ∀ e : (Δ[N] : SSet.{u}) _⦋1⦌, IsEquivEdge (SSet.Edge.mk' (σ.app _ e))) :
    ∀ (U : SimplexCategoryᵒᵖ) (x : (Δ[N] : SSet.{u}).obj U), σ.app U x ∈ (core X).obj U := by
  intro U x α
  rw [← NatTrans.naturality_apply]
  exact h _

/-- The lift into the core. -/
def liftCore {N : ℕ} (σ : (Δ[N] : SSet.{u}) ⟶ X)
    (h : ∀ e : (Δ[N] : SSet.{u}) _⦋1⦌, IsEquivEdge (SSet.Edge.mk' (σ.app _ e))) :
    (Δ[N] : SSet.{u}) ⟶ (core X : SSet.{u}) :=
  Subcomplex.lift σ (by rintro U _ ⟨x, rfl⟩; exact mem_core_of_edges σ h U x)

lemma liftCore_ι {N : ℕ} (σ : (Δ[N] : SSet.{u}) ⟶ X)
    (h : ∀ e : (Δ[N] : SSet.{u}) _⦋1⦌, IsEquivEdge (SSet.Edge.mk' (σ.app _ e))) :
    liftCore σ h ≫ (core X).ι = σ := rfl

/-- A `1`-simplex of the core is an equivalence edge. -/
lemma isEquivEdge_of_core (s : (core X : SSet.{u}) _⦋1⦌) : IsEquivEdge (SSet.Edge.mk' s.1) := by
  have := s.2 (𝟙 _)
  rwa [op_id, Functor.map_id_apply] at this

/-! ### Horn combinatorics -/

lemma edge_mem_horn_of_three {N : ℕ} (hN : 3 ≤ N) (i : Fin (N + 1)) (e : (Δ[N] : SSet.{u}) _⦋1⦌) :
    e ∈ (horn.{u} N i).obj _ := by
  rw [mem_horn_iff_notMem_range]
  let f := (stdSimplex.objEquiv e).toOrderHom
  have hcard : (({i, f 0, f 1} : Finset (Fin (N + 1))).card) < (Finset.univ : Finset (Fin (N + 1))).card := by
    rw [Finset.card_univ, Fintype.card_fin]
    exact lt_of_le_of_lt Finset.card_le_three (by omega)
  obtain ⟨j, -, hj⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj
  refine ⟨j, hj.1, fun ⟨k, hk⟩ => ?_⟩
  have hk' : f k = j := hk
  fin_cases k
  · exact hj.2.1 hk'.symm
  · exact hj.2.2 hk'.symm

lemma edge_eq_δ_of_not_mem_horn (i : Fin 3) (e : (Δ[2] : SSet.{u}) _⦋1⦌) (he : e ∉ (horn.{u} 2 i).obj _) :
    stdSimplex.objEquiv e = SimplexCategory.δ i := by
  rw [mem_horn_iff_notMem_range] at he
  push Not at he
  let f := (stdSimplex.objEquiv e).toOrderHom
  have hmono : f 0 ≤ f 1 := f.monotone (by decide)
  have hr : ∀ j, j ≠ i → j = f 0 ∨ j = f 1 := by
    intro j hj
    obtain ⟨k, hk⟩ := he j hj
    fin_cases k
    · exact Or.inl hk.symm
    · exact Or.inr hk.symm
  have key : ∀ i' a b : Fin 3, a ≤ b → (∀ j : Fin 3, j ≠ i' → j = a ∨ j = b) →
      a = i'.succAbove 0 ∧ b = i'.succAbove 1 := by decide
  obtain ⟨h0, h1⟩ := key i (f 0) (f 1) hmono hr
  ext k : 3
  change f k = (SimplexCategory.δ i).toOrderHom k
  fin_cases k
  · exact h0
  · exact h1

/-- The endpoint `{1}` of `Δ[1]` is the horn `Λ[1, 1]`. -/
lemma horn_one_one' : (Λ[1, 1] : (Δ[1] : SSet.{u}).Subcomplex) = stdSimplex.face {1} := by
  rw [horn_eq_iSup]
  have hu : ∀ j : ({1}ᶜ : Set (Fin 2)), j.1 = 0 := fun ⟨j, hj⟩ => by
    fin_cases j
    · rfl
    · simp at hj
  have hc : ({0}ᶜ : Finset (Fin 2)) = {1} := by decide
  apply le_antisymm
  · refine iSup_le fun j => ?_
    rw [hu j, hc]
  · have := le_iSup (fun j : ({1}ᶜ : Set (Fin 2)) => stdSimplex.face.{u} ({j.1}ᶜ : Finset (Fin 2)))
      ⟨0, by simp⟩
    rw [hc] at this
    exact this

/-! ### The core is Kan -/

/-- Horn fillers for the core. -/
theorem core_horn_fill (n : ℕ) (i : Fin (n + 2)) (a : (Λ[n + 1, i] : SSet.{u}) ⟶ (core X : SSet.{u})) :
    ∃ L : (Δ[n + 1] : SSet.{u}) ⟶ (core X : SSet.{u}), Λ[n + 1, i].ι ≫ L = a := by
  rcases n with _ | n
  · -- dimension one: a degenerate edge
    obtain ⟨iso, hiso⟩ : ∃ iso : (Δ[0] : SSet.{u}) ≅ ((Λ[1, i] : (Δ[1] : SSet.{u}).Subcomplex) : SSet.{u}), True := by
      fin_cases i
      · exact ⟨stdSimplex.faceSingletonIso (0 : Fin 2) ≪≫ Subcomplex.eqToIso horn_one_zero.symm, trivial⟩
      · exact ⟨stdSimplex.faceSingletonIso (1 : Fin 2) ≪≫ Subcomplex.eqToIso horn_one_one'.symm, trivial⟩
    refine ⟨stdSimplex.isTerminalObj₀.from _ ≫ iso.hom ≫ a, ?_⟩
    rw [← Category.assoc, ← Category.assoc]
    have : (Λ[1, i].ι ≫ stdSimplex.isTerminalObj₀.from _) ≫ iso.hom = 𝟙 _ := by
      rw [← cancel_mono iso.inv, Category.assoc, Iso.hom_inv_id, Category.comp_id, Category.id_comp]
      exact stdSimplex.isTerminalObj₀.hom_ext _ _
    rw [this, Category.id_comp]
  · -- dimension `N = n + 2 ≥ 2`
    have hQ : InnerFibration (terminal.from X) := (quasicategory_iff_innerFibration X).1 inferInstance
    let a' := a ≫ (core X).ι
    obtain ⟨σ, hσ⟩ : ∃ σ : (Δ[n + 2] : SSet.{u}) ⟶ X, Λ[n + 2, i].ι ≫ σ = a' := by
      by_cases h0 : i = 0
      · subst h0
        have he : IsEquivEdge (SSet.Edge.mk' (yonedaEquiv (hornEdge (n + 2) (by omega) ≫ a'))) :=
          isEquivEdge_of_core (yonedaEquiv (hornEdge (n + 2) (by omega) ≫ a))
        obtain ⟨g, α, β, h₁, h₂, h₃, h₄, h₅, h₆⟩ := MarkedRect.inverse_data _ he
        obtain ⟨l, hl, -⟩ := hornZero_lift_gen (terminal.from X) (by omega) a' (terminal.from _)
          (terminal.hom_ext _ _) g α β h₁ h₂ h₃ h₄ h₅ h₆
        exact ⟨l, hl⟩
      by_cases hl : i = Fin.last (n + 2)
      · subst hl
        have he : IsEquivEdge (SSet.Edge.mk' (yonedaEquiv (hornEdgeLast (n + 2) (by omega) ≫ a'))) :=
          isEquivEdge_of_core (yonedaEquiv (hornEdgeLast (n + 2) (by omega) ≫ a))
        obtain ⟨g, α, β, h₁, h₂, h₃, h₄, h₅, h₆⟩ := MarkedRect.inverse_data _ he
        obtain ⟨l, hl, -⟩ := hornLast_lift (terminal.from X) (by omega) a' (terminal.from _)
          (terminal.hom_ext _ _) g α β h₁ h₂ h₃ h₄ h₅ h₆
        exact ⟨l, hl⟩
      obtain ⟨σ, hσ⟩ := Quasicategory.hornFilling (Fin.pos_iff_ne_zero.2 h0)
        (lt_of_le_of_ne (Fin.le_last i) hl) a'
      exact ⟨σ, hσ.symm⟩
    -- every edge of `σ` is an equivalence
    have hedges : ∀ e : (Δ[n + 2] : SSet.{u}) _⦋1⦌, IsEquivEdge (SSet.Edge.mk' (σ.app _ e)) := by
      have hhorn : ∀ (e : (Δ[n + 2] : SSet.{u}) _⦋1⦌) (he : e ∈ (horn.{u} (n + 2) i).obj _),
          IsEquivEdge (SSet.Edge.mk' (σ.app _ e)) := by
        intro e he
        have : σ.app _ e = (a.app _ ⟨e, he⟩).1 := congrArg (fun F => F.app _ ⟨e, he⟩) hσ
        rw [this]
        exact isEquivEdge_of_core _
      intro e
      by_cases he : e ∈ (horn.{u} (n + 2) i).obj _
      · exact hhorn e he
      rcases n with _ | n
      · -- dimension two: the missing edge is the face opposite to `i`
        have hδ := edge_eq_δ_of_not_mem_horn i e he
        let s := yonedaEquiv σ
        have hσs : σ = yonedaEquiv.symm s := (yonedaEquiv.symm_apply_apply σ).symm
        have hse : ∀ k : Fin 3, k ≠ i → IsEquivEdge (SSet.Edge.mk' (X.δ k s)) := by
          intro k hk
          have hmem : stdSimplex.objEquiv.symm (SimplexCategory.δ k) ∈ (horn.{u} 2 i).obj (op ⦋1⦌) := by
            rw [mem_horn_iff_notMem_range]
            exact ⟨k, hk, fun ⟨l, hl⟩ => Fin.succAbove_ne k l hl⟩
          have h' := hhorn _ hmem
          have heq : σ.app _ (stdSimplex.objEquiv.symm (SimplexCategory.δ k)) = X.δ k s := by
            rw [hσs]; exact yonedaEquiv_symm_app_objEquiv_symm s (SimplexCategory.δ k)
          rwa [heq] at h'
        have hsi : σ.app _ e = X.δ i s := by
          rw [← stdSimplex.objEquiv.symm_apply_apply e, hδ, hσs]
          exact yonedaEquiv_symm_app_objEquiv_symm s (SimplexCategory.δ i)
        rw [hsi]
        obtain ⟨t₁, t₂, t₃⟩ := edges_two_of_three s
        fin_cases i
        · exact t₂ (hse 2 (by decide)) (hse 1 (by decide))
        · exact t₁ (hse 2 (by decide)) (hse 0 (by decide))
        · exact t₃ (hse 0 (by decide)) (hse 1 (by decide))
      · exact absurd (edge_mem_horn_of_three (by omega) i e) he
    exact ⟨liftCore σ hedges, by rw [← cancel_mono (core X).ι, Category.assoc, liftCore_ι, hσ]⟩

/-- **The core of a quasicategory is a Kan complex.** -/
theorem core_kanComplex : KanComplex (core X : SSet.{u}) := by
  rw [KanComplex, isFibrant_iff, fibration_iff]
  intro _ _ ι hι
  simp only [SSet.modelCategoryQuillen.J, MorphismProperty.iSup_iff] at hι
  obtain ⟨n, ⟨i⟩⟩ := hι
  constructor
  intro a b sq
  obtain ⟨L, hL⟩ := core_horn_fill n i a
  exact ⟨⟨⟨L, hL, terminal.hom_ext _ _⟩⟩⟩

/-! ### Images of Kan complexes -/

/-- **Inverse triangles give an equivalence edge** (converse of `MarkedRect.inverse_data`). -/
lemma isEquivEdge_of_inverse {Y : SSet.{u}} [Y.Quasicategory] (e g : (Δ[1] : SSet.{u}) ⟶ Y) (α β : (Δ[2] : SSet.{u}) ⟶ Y)
    (h₁ : stdSimplex.δ 2 ≫ α = e) (h₂ : stdSimplex.δ 0 ≫ α = g)
    (h₃ : stdSimplex.δ 1 ≫ α = stdSimplex.σ 0 ≫ stdSimplex.δ 1 ≫ e)
    (h₄ : stdSimplex.δ 2 ≫ β = g) (h₅ : stdSimplex.δ 0 ≫ β = e)
    (h₆ : stdSimplex.δ 1 ≫ β = stdSimplex.σ 0 ≫ stdSimplex.δ 0 ≫ e) :
    IsEquivEdge (SSet.Edge.mk' (yonedaEquiv e)) := by
  have hd : ∀ {k : ℕ} (i : Fin (k + 2)) (g : (Δ[k + 1] : SSet.{u}) ⟶ Y),
      yonedaEquiv (stdSimplex.δ i ≫ g) = Y.δ i (yonedaEquiv g) := fun i g =>
    (SSet.yonedaEquiv_naturality (SimplexCategory.δ i) g).symm
  have hs : ∀ {k : ℕ} (i : Fin (k + 1)) (g : (Δ[k] : SSet.{u}) ⟶ Y),
      yonedaEquiv (stdSimplex.σ i ≫ g) = Y.σ i (yonedaEquiv g) := fun i g =>
    (SSet.yonedaEquiv_naturality (SimplexCategory.σ i) g).symm
  let e' := yonedaEquiv e
  have hsrc : Y.δ 1 (yonedaEquiv g) = Y.δ 0 e' := by
    rw [← hd, ← h₂, ← Category.assoc, SimpComp.δ1_δ0, Category.assoc, h₁, hd]
  have htgt : Y.δ 0 (yonedaEquiv g) = Y.δ 1 e' := by
    rw [← hd, ← h₂, ← Category.assoc, SimpComp.δ0_δ0, Category.assoc, h₃, ← Category.assoc,
      SimpComp.δ0_σ0, Category.id_comp, hd]
  let G : Y.Edge (Y.δ 0 e') (Y.δ 1 e') := SSet.Edge.mk (yonedaEquiv g) hsrc htgt
  refine (isEquivEdge_iff _).2 ⟨G, ⟨SSet.Edge.CompStruct.mk (yonedaEquiv α) ?_ ?_ ?_⟩,
    ⟨SSet.Edge.CompStruct.mk (yonedaEquiv β) ?_ ?_ ?_⟩⟩
  · rw [← hd, h₁]; rfl
  · rw [← hd, h₂]; rfl
  · rw [← hd, h₃, hs, hd]; rfl
  · rw [← hd, h₄]; rfl
  · rw [← hd, h₅]; rfl
  · rw [← hd, h₆, hs, hd]; rfl

/-- **Every edge of a Kan complex is an equivalence edge.** -/
lemma isEquivEdge_kan {K : SSet.{u}} [KanComplex K] (s : K _⦋1⦌) : IsEquivEdge (SSet.Edge.mk' s) := by
  obtain ⟨g, α, β, h₁, h₂, h₃, h₄, h₅, h₆⟩ := kanComplex_edge_inverse (yonedaEquiv.symm s)
  have := isEquivEdge_of_inverse _ g α β h₁ h₂ h₃ h₄ h₅ h₆
  exact MarkedRect.isEquivEdge_of_eq (Equiv.apply_symm_apply _ _) this

/-- **Every edge of a Kan complex maps to an equivalence edge.** -/
lemma isEquivEdge_of_kan {K : SSet.{u}} [KanComplex K] (f : K ⟶ X) (s : K _⦋1⦌) :
    IsEquivEdge (SSet.Edge.mk' (f.app _ s)) :=
  (isEquivEdge_congr ((SSet.Edge.mk' s).map f) (SSet.Edge.mk' (f.app _ s)) rfl).1
    (isEquivEdge_map f (isEquivEdge_kan s))

/-- **Maps from Kan complexes land in the core.** -/
lemma kan_mem_core {K : SSet.{u}} [KanComplex K] (f : K ⟶ X) {U : SimplexCategoryᵒᵖ} (x : K.obj U) :
    f.app U x ∈ (core X).obj U := by
  intro α
  rw [← NatTrans.naturality_apply]
  exact isEquivEdge_of_kan f _

/-- The factorization of a map from a Kan complex through the core. -/
def kanToCore {K : SSet.{u}} [KanComplex K] (f : K ⟶ X) : K ⟶ (core X : SSet.{u}) :=
  Subcomplex.lift f (by rintro U _ ⟨x, rfl⟩; exact kan_mem_core f x)

end Core

end StableAdams.SectionedFibrationClassification
