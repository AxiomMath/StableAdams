module

public import Mathlib.AlgebraicTopology.SimplicialSet.Degenerate
public import Mathlib.AlgebraicTopology.SimplicialSet.Nerve
import Mathlib.AlgebraicTopology.SimplicialSet.NerveNondegenerate

@[expose] public section

/-!
# The order complex of a preorder and nondegenerate simplices of a poset nerve


For a preordered set `P`, the order complex has vertex set `P` and faces the nonempty finite
chains. For a partial order `P`, an `n`-simplex of the nerve `NP` is nondegenerate exactly when its
monotone vertex map `Fin (n + 1) → P` is strictly increasing, equivalently injective (Mathlib's
`PartialOrder.mem_nerve_nonDegenerate_iff_strictMono` and
`PartialOrder.mem_nerve_nonDegenerate_iff_injective`, restated here). Nothing is asserted about
nerves of arbitrary categories. In addition, nondegenerate `n`-simplices of `NP` correspond
bijectively to the faces of the order complex with `n + 1` vertices.
-/

open CategoryTheory SSet

open scoped Simplicial

universe u

namespace StableAdams.ArithmeticFractureSquare.SimplicialFiltration

/-- An abstract simplicial complex on a vertex type `V`: a family of nonempty finite sets of
vertices closed under passing to nonempty subsets. -/
structure AbstractSimplicialComplex (V : Type u) where
  /-- The faces. -/
  faces : Set (Finset V)
  nonempty_of_mem : ∀ ⦃s⦄, s ∈ faces → s.Nonempty
  down_closed : ∀ ⦃s t⦄, s ∈ faces → t ⊆ s → t.Nonempty → t ∈ faces

section OrderComplex

variable (P : Type u) [Preorder P]

/-- The order complex of a preorder `P`: faces are the nonempty finite chains. -/
def orderComplex : AbstractSimplicialComplex P where
  faces := {s | s.Nonempty ∧ IsChain (· ≤ ·) (s : Set P)}
  nonempty_of_mem _ h := h.1
  down_closed _ _ hs hts ht := ⟨ht, hs.2.mono (Finset.coe_subset.2 hts)⟩

variable {P}

/-- The faces of the order complex are exactly the nonempty finite chains. -/
theorem mem_orderComplex_faces {s : Finset P} :
    s ∈ (orderComplex P).faces ↔ s.Nonempty ∧ IsChain (· ≤ ·) (s : Set P) := Iff.rfl

end OrderComplex

/-! ### Nondegenerate simplices of the nerve of a partial order -/

section Nerve

variable {P : Type u} [PartialOrder P] {n : ℕ}

open Classical

/-- The vertex map `Fin (n + 1) → P` of an `n`-simplex of the nerve is monotone. -/
theorem nerve_obj_monotone (s : (nerve P) _⦋n⦌) : Monotone s.obj :=
  CategoryTheory.Functor.monotone (X := Fin (n + 1)) (Y := P) s

/-- An `n`-simplex of the nerve of a partial order is
nondegenerate iff its vertex map is strictly increasing. -/
theorem nerve_nonDegenerate_iff_strictMono (s : (nerve P) _⦋n⦌) :
    s ∈ (nerve P).nonDegenerate n ↔ StrictMono s.obj :=
  PartialOrder.mem_nerve_nonDegenerate_iff_strictMono s

/-- An `n`-simplex of the nerve of a partial order is
nondegenerate iff its vertex map is injective. -/
theorem nerve_nonDegenerate_iff_injective (s : (nerve P) _⦋n⦌) :
    s ∈ (nerve P).nonDegenerate n ↔ Function.Injective s.obj :=
  PartialOrder.mem_nerve_nonDegenerate_iff_injective s

/-- The face of the order complex spanned by the vertices of a simplex. -/
noncomputable def nerveFace (s : (nerve P) _⦋n⦌) : Finset P :=
  Finset.univ.image s.obj

theorem coe_nerveFace (s : (nerve P) _⦋n⦌) : (nerveFace s : Set P) = Set.range s.obj := by
  simp [nerveFace]

theorem nerveFace_mem (s : (nerve P) _⦋n⦌) : nerveFace s ∈ (orderComplex P).faces := by
  refine ⟨Finset.univ_nonempty.image _, ?_⟩
  rw [coe_nerveFace]
  exact (nerve_obj_monotone s).isChain_range

theorem card_nerveFace {s : (nerve P) _⦋n⦌} (hs : s ∈ (nerve P).nonDegenerate n) :
    (nerveFace s).card = n + 1 := by
  rw [nerveFace, Finset.card_image_of_injective _ ((nerve_nonDegenerate_iff_injective s).1 hs),
    Finset.card_univ, Fintype.card_fin]

/-- Simplices of the nerve of a preorder are determined by their vertex maps. -/
theorem nerve_ext {s t : (nerve P) _⦋n⦌} (h : s.obj = t.obj) : s = t :=
  CategoryTheory.Functor.ext (congrFun h) fun _ _ _ => Subsingleton.elim _ _

/-- The `n`-simplex of the nerve with a given monotone vertex map. -/
def nerveSimplexOfMonotone {f : Fin (n + 1) → P} (hf : Monotone f) : (nerve P) _⦋n⦌ :=
  hf.functor

theorem nerveSimplexOfMonotone_obj {f : Fin (n + 1) → P} (hf : Monotone f) :
    (nerveSimplexOfMonotone hf).obj = f := rfl

/-- Nondegenerate `n`-simplices of `NP` are in bijection with the faces of the order complex with
`n + 1` vertices, by taking the vertex set. -/
theorem bijective_nerveFace :
    Function.Bijective fun s : (nerve P).nonDegenerate n =>
      (⟨nerveFace s.1, nerveFace_mem s.1, card_nerveFace s.2⟩ :
        {t : Finset P // t ∈ (orderComplex P).faces ∧ t.card = n + 1}) := by
  constructor
  · rintro ⟨s, hs⟩ ⟨t, ht⟩ hst
    have h := congrArg (fun x => (x.1 : Set P)) hst
    simp only [coe_nerveFace] at h
    exact Subtype.ext (nerve_ext ((StrictMono.range_inj_of_wellFoundedLT
      ((nerve_nonDegenerate_iff_strictMono s).1 hs)
      ((nerve_nonDegenerate_iff_strictMono t).1 ht)).1 h))
  · rintro ⟨t, ⟨-, hc⟩, hcard⟩
    let _ : LinearOrder (t : Set P) := hc.lt_of_le.linearOrder
    have hcard' : (Finset.univ : Finset (t : Set P)).card = n + 1 := by
      simp [hcard]
    let e := (Finset.univ : Finset (t : Set P)).orderEmbOfFin hcard'
    let f : Fin (n + 1) → P := fun k => (e k).1
    have hf : StrictMono f := fun a b hab => e.strictMono hab
    refine ⟨⟨nerveSimplexOfMonotone hf.monotone, (nerve_nonDegenerate_iff_strictMono _).2 hf⟩,
      Subtype.ext ?_⟩
    apply Finset.coe_injective
    change (nerveFace (nerveSimplexOfMonotone hf.monotone) : Set P) = t
    rw [coe_nerveFace, nerveSimplexOfMonotone_obj]
    ext x
    constructor
    · rintro ⟨k, rfl⟩
      exact (e k).2
    · intro hx
      have hr := (Finset.univ : Finset (t : Set P)).range_orderEmbOfFin hcard'
      have : (⟨x, hx⟩ : (t : Set P)) ∈ Set.range e := by
        rw [hr]
        simp
      obtain ⟨k, hk⟩ := this
      exact ⟨k, congrArg Subtype.val hk⟩

end Nerve

end StableAdams.ArithmeticFractureSquare.SimplicialFiltration
