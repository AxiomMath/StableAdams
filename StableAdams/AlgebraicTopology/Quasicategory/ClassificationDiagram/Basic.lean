module

public import StableAdams.AlgebraicTopology.SimplicialSet.AnodyneExtensions.FaceFiltration
public import Mathlib.Algebra.Group.End
public import Mathlib.CategoryTheory.Monoidal.Cartesian.FunctorCategory
import Mathlib.Tactic.Lemma

@[expose] public section

/-!
# Marked classification bisimplicial sets

For a simplicial set `N` with a set `E` of marked edges containing the degenerate edges:
`𝒴(A)_m` is the set of maps `A × Δ[m] → N` whose restriction to `{a} × e` is marked for every vertex
`a` of `A` and edge `e` of `Δ[m]`; vertical operators precompose the second factor, maps `A' → A`
the first; `Y(N, E)_{n,m} = 𝒴(Δ[n])_m`; the diagonal evaluation `ε(f) = f ∘ diag`. The vertices
`V_n` and the spine `Sp[n]` (consecutive edges, `Sp[0] = Δ[0]`), the vertex maps, and the Segal
restriction `Y_n → 𝒴(Sp[n])`, whose target is the actual gluing `Y₁ ×_{Y₀} ⋯ ×_{Y₀} Y₁` of maps on
the consecutive edges. For a simplicial category, `E` = edges whose vertex arrow is invertible in
`π₀ C`, and `X(C)_{n,m} = B(C)_{m,n}` with unchanged diagonal.
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite Limits

namespace StableAdams.SectionedFibrationClassification

namespace MarkedY

universe u

open SSet

variable {N : SSet.{u}} (E : Set (N _⦋1⦌))

/-- The restriction `f|_{{a} × e}` of `f : A × Δ[m] → N`. -/
def restrEdge {A : SSet.{u}} {m : SimplexCategory} (f : A ⊗ stdSimplex.obj m ⟶ N) (a : A _⦋0⦌)
    (e : (stdSimplex.obj m) _⦋1⦌) : N _⦋1⦌ :=
  SSet.yonedaEquiv (lift (SSet.const a) (SSet.yonedaEquiv.symm e) ≫ f)

/-! ### Vertices, spines and the Segal restriction -/

open FaceFill OrdJoin

/-- **`V_n`**: the union of the vertices of `Δ[n]`. -/
def V (n : ℕ) : (Δ[n] : SSet.{u}).Subcomplex := ofFaces {W | ∃ i, W = {i}}

open scoped Classical in
/-- **`Sp[n]`**: the union of the consecutive edges of `Δ[n]`, with `Sp[0] = Δ[0]`. -/
noncomputable def Sp (n : ℕ) : (Δ[n] : SSet.{u}).Subcomplex :=
  if n = 0 then ⊤ else ofFaces {W | ∃ i : Fin n, W = {i.castSucc, i.succ}}

/-- The vertex inclusion `{i} : Δ[0] → Δ[n]`. -/
abbrev vtx (n : ℕ) (i : Fin (n + 1)) : ⦋0⦌ ⟶ ⦋n⦌ := SimplexCategory.const _ _ i

/-! ### The spine as the gluing of its consecutive edges -/

section Gluing

variable {k : ℕ}

/-- The vertex set `{i, i + 1}` of the `i`-th consecutive edge. -/
def edgeSet (i : Fin (k + 1)) : Finset (Fin (k + 2)) := {i.castSucc, i.succ}

lemma card_edgeSet (i : Fin (k + 1)) : (edgeSet i).card = 1 + 1 := by
  rw [edgeSet, Finset.card_pair (show i.castSucc < i.succ from Fin.castSucc_lt_succ).ne]

/-- The `i`-th consecutive edge `Δ[1] → Δ[k + 1]`. -/
abbrev edgeMap (i : Fin (k + 1)) : (Δ[1] : SSet.{u}) ⟶ Δ[k + 1] := faceEmb (edgeSet i) (card_edgeSet i)

lemma mem_Sp {W : SimplexCategoryᵒᵖ} (z : (Δ[k + 1] : SSet.{u}).obj W) :
    z ∈ (Sp.{u} (k + 1)).obj W ↔ ∃ i, vset z ⊆ edgeSet i := by
  have e : Sp.{u} (k + 1) = ofFaces {W | ∃ i : Fin (k + 1), W = {i.castSucc, i.succ}} := ite_eq_right (by omega)
  rw [e]
  change (∃ V ∈ _, vset z ⊆ V) ↔ _
  constructor
  · rintro ⟨V, ⟨i, rfl⟩, h⟩; exact ⟨i, h⟩
  · rintro ⟨i, h⟩; exact ⟨_, ⟨i, rfl⟩, h⟩

lemma range_edgeMap_le (i : Fin (k + 1)) : Subcomplex.range (edgeMap.{u} i) ≤ Sp (k + 1) := by
  rintro W _ ⟨w, rfl⟩
  exact (mem_Sp _).2 ⟨i, range_faceEmb_le _ _ _ ⟨w, rfl⟩⟩

/-- The `i`-th consecutive edge into the spine. -/
noncomputable def spEdge (i : Fin (k + 1)) : (Δ[1] : SSet.{u}) ⟶ (Sp.{u} (k + 1) : SSet.{u}) :=
  Subcomplex.lift _ (range_edgeMap_le i)

/-- The vertex `a : Δ[0] → Δ[1]`. -/
abbrev v1 (a : Fin 2) : (Δ[0] : SSet.{u}) ⟶ Δ[1] := stdSimplex.map (vtx 1 a)

lemma spEdge_app {W : SimplexCategoryᵒᵖ} (i : Fin (k + 1)) (w : (Δ[1] : SSet.{u}).obj W) :
    ((spEdge.{u} i).app W w).1 = (edgeMap i).app W w := rfl

lemma exists_spEdge {W : SimplexCategoryᵒᵖ} (s : (Sp.{u} (k + 1) : SSet.{u}).obj W) :
    ∃ i w, (spEdge.{u} i).app W w = s := by
  obtain ⟨i, hi⟩ := (mem_Sp s.1).1 s.2
  obtain ⟨w, hw⟩ := exists_faceEmb (edgeSet i) (card_edgeSet i) s.1 hi
  exact ⟨i, w, Subtype.ext hw⟩

lemma edgeMap_val {W : SimplexCategoryᵒᵖ} (i : Fin (k + 1)) (w : (Δ[1] : SSet.{u}).obj W) (t : Fin (W.unop.len + 1)) :
    (stdSimplex.objEquiv ((edgeMap.{u} i).app W w)).toOrderHom t =
      (edgeSet i).orderEmbOfFin (card_edgeSet i) ((stdSimplex.objEquiv w).toOrderHom t) := rfl

end Gluing

end MarkedY

end StableAdams.SectionedFibrationClassification
