module

public import StableAdams.AlgebraicTopology.AdamsConjecture.UniversalSphereBundle.CollapseQuotient.CollapseUnionTwist
import Std.Internal.Order.Automation
import Std.Tactic.BVDecide.Normalize.BitVec
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The collapse fibre is the singular fat wedge

A fibre path `a : Δ^k → ∏_t V_t` of `E_A` comes from `E_T` (`InPiece`) iff all its coordinates outside `T` sit at the
base point (`inPiece_iff`). Hence (**`inFibreUnion_iff`**) the strict collapse fibre `W` consists exactly of
the paths that either lie entirely at the base point (the zero-section piece, kept by the empty-indexing convention) or
keep some positive-rank coordinate `t ∈ A`, `I t ≠ 0`, at the base point: `W` is the singular complex of small
simplices of the fat wedge of the positive-rank factors, so `QF = Sing ∏ V / W` is the singular model of the positive
smash `⋀_{t ∈ A, I t > 0} V_t`. For a block with no positive-rank index (empty or all-zero) only the base-point
alternative remains (`inFibreUnion_iff_of_allZero`).
-/

open CategoryTheory Limits Opposite Simplicial StableAdams.ConnectiveComplexKTheory

noncomputable section

namespace StableAdams.ArithmeticFractureSquare.RigidGLSphereBundle

variable {n : ℕ} (I : Fin n → ℕ) (A : Finset (Fin n))

theorem val_eq_base_of_not_mem {S : Finset (Fin n)} {t : Fin n} (ht : t ∉ S) (x : (rigidFam n I S).X t) :
    x.1 = sphBase (I t) := by
  rcases x with ⟨v, hv⟩
  simp [sphSet, ht] at hv
  exact hv

/-- **A fibre path comes from `E_T` iff its coordinates outside `T` are at the base point.** -/
theorem inPiece_iff {T : Finset (Fin n)} (h : T ⊆ A) {k : ℕ} (a : C(Simp k, FibX n I A)) :
    InPiece I A T h a ↔ ∀ s t, t ∉ T → (a s t).1 = sphBase (I t) := by
  constructor
  · rintro ⟨a', rfl⟩ s t ht
    exact val_eq_base_of_not_mem I ht (a' s t)
  · intro H
    refine ⟨⟨fun s t => ⟨(a s t).1, ?_⟩, ?_⟩, ?_⟩
    · by_cases ht : t ∈ T
      · rw [decide_eq_true ht]; exact Set.mem_univ _
      · rw [decide_eq_false ht, H s t ht]; exact Set.mem_singleton _
    · exact continuous_pi fun t => ((continuous_subtype_val.comp
        ((continuous_apply t).comp a.continuous))).subtype_mk _
    · ext s t
      rfl

/-- **The collapse fibre is the singular fat wedge**, with the zero-section convention. -/
theorem inFibreUnion_iff {k : ℕ} (a : C(Simp k, FibX n I A)) :
    InFibreUnion I A a ↔ (∀ s t, (a s t).1 = sphBase (I t)) ∨
      ∃ t ∈ A, I t ≠ 0 ∧ ∀ s, (a s t).1 = sphBase (I t) := by
  constructor
  · rintro (h0 | ⟨T, hT, hp⟩)
    · exact Or.inl fun s t => (inPiece_iff I A _ a).1 h0 s t (Finset.notMem_empty t)
    · rcases hT.2 with h1 | ⟨t, ht, hIt⟩
      · exact Or.inl fun s t => (inPiece_iff I A _ a).1 hp s t (by rw [h1]; exact Finset.notMem_empty t)
      · obtain ⟨htA, htT⟩ := Finset.mem_sdiff.1 ht
        exact Or.inr ⟨t, htA, hIt, fun s => (inPiece_iff I A _ a).1 hp s t htT⟩
  · rintro (h0 | ⟨t, htA, hIt, hb⟩)
    · exact Or.inl ((inPiece_iff I A _ a).2 fun s t _ => h0 s t)
    · have hmem : A.erase t ∈ rigidCollapse I A :=
        ⟨Finset.erase_ssubset htA, Or.inr ⟨t, Finset.mem_sdiff.2 ⟨htA, Finset.notMem_erase t A⟩, hIt⟩⟩
      refine Or.inr ⟨A.erase t, hmem, (inPiece_iff I A _ a).2 fun s t' ht' => ?_⟩
      by_cases htt : t' = t
      · subst htt; exact hb s
      · have : t' ∉ A := fun hA => ht' (Finset.mem_erase.2 ⟨htt, hA⟩)
        exact val_eq_base_of_not_mem I this (a s t')

/-- **Empty or all-zero block**: the collapse fibre is the base-point part only. -/
theorem inFibreUnion_iff_of_allZero (hz : ∀ t ∈ A, I t = 0) {k : ℕ} (a : C(Simp k, FibX n I A)) :
    InFibreUnion I A a ↔ ∀ s t, (a s t).1 = sphBase (I t) := by
  rw [inFibreUnion_iff]
  refine ⟨fun h => h.elim id fun ⟨t, htA, hIt, _⟩ => absurd (hz t htA) hIt, Or.inl⟩

end StableAdams.ArithmeticFractureSquare.RigidGLSphereBundle
