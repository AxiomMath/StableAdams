module

public import StableAdams.AlgebraicTopology.AdamsConjecture.UniversalSphereBundle.CollapseQuotient.TrivialOverSimplices
public import StableAdams.AlgebraicTopology.AdamsConjecture.UniversalSphereBundle.BlockFold.FiberSmash
import StableAdams.AlgebraicTopology.AdamsConjecture.UniversalSphereBundle.FatWedge.CollapseFiber
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The collapse fibre as a union of singular complexes of closed pieces

* `singSub U ⊆ Sing X` (for `U ⊆ X`): the simplices whose path lies in `U` — the image of `Sing (U ↪ X)`;
  `mem_singSub_iff`, `singSub_mono`;
* for a block `A` of the actual rigid bundle, the fat-wedge pieces `fatPiece t = {x | x_t = basepoint}` of
  `∏_t V_t`;
* **`fibreW_eq_iSup`**: the strict collapse fibre is exactly `W = ⋃_{t ∈ PosIdx} Sing (fatPiece t)` whenever the
  block has a positive-rank index (the zero-section piece is contained in every piece).

This is the cover of `W` by sub-simplicial sets on which the Mayer–Vietoris/small-simplices comparison
`W ≃ Sing (fat wedge)` is computed.
-/

open CategoryTheory Limits Opposite Simplicial StableAdams.ConnectiveComplexKTheory

noncomputable section

namespace StableAdams.ArithmeticFractureSquare.RigidGLSphereBundle

section Generic

variable {X : Type} [TopologicalSpace X]

/-- The simplices of `Sing X` whose path lies in `U`. -/
def singSub (U : Set X) : (Untwist.singF X).Subcomplex :=
  SSet.Subcomplex.range (TopCat.toSSet.map (TopCat.ofHom (⟨Subtype.val, continuous_subtype_val⟩ : C(U, X))))

theorem mem_singSub_iff (U : Set X) {k : ℕ} (σ : Untwist.singF X _⦋k⦌) :
    σ ∈ (singSub U).obj (op ⦋k⦌) ↔ ∀ s, TopCat.toSSetObjEquivSet (TopCat.of X) _ σ s ∈ U := by
  constructor
  · rintro ⟨τ, rfl⟩ s
    exact (TopCat.toSSetObjEquivSet (TopCat.of U) _ τ s).2
  · intro h
    refine ⟨(TopCat.toSSetObjEquivSet (TopCat.of U) _).symm
      ⟨fun s => ⟨TopCat.toSSetObjEquivSet (TopCat.of X) _ σ s, h s⟩,
        ((TopCat.toSSetObjEquivSet (TopCat.of X) _ σ).continuous).subtype_mk _⟩, ?_⟩
    apply (TopCat.toSSetObjEquivSet (TopCat.of X) _).injective
    ext s
    exact congrArg (fun f : C(Simp k, U) => (f s).1)
      (Equiv.apply_symm_apply (TopCat.toSSetObjEquivSet (TopCat.of U) (op ⦋k⦌))
        ⟨fun s => ⟨TopCat.toSSetObjEquivSet (TopCat.of X) _ σ s, h s⟩,
          ((TopCat.toSSetObjEquivSet (TopCat.of X) _ σ).continuous).subtype_mk _⟩)

theorem le_of_mem {S T : (Untwist.singF X).Subcomplex}
    (h : ∀ (k : ℕ) (σ : Untwist.singF X _⦋k⦌), σ ∈ S.obj (op ⦋k⦌) → σ ∈ T.obj (op ⦋k⦌)) : S ≤ T := by
  intro M σ hσ
  induction M using Opposite.rec with | op M =>
  obtain ⟨k⟩ := M
  exact h k σ hσ

theorem singSub_mono {U V : Set X} (h : U ⊆ V) : singSub U ≤ singSub V :=
  le_of_mem fun _ σ hσ => (mem_singSub_iff V σ).2 fun s => h ((mem_singSub_iff U σ).1 hσ s)

end Generic

variable {n : ℕ} (I : Fin n → ℕ) (A : Finset (Fin n))

/-- The fat-wedge piece `{x | x_t = basepoint}` of `∏_t V_t`. -/
def fatPiece (t : Fin n) : Set (FibX n I A) := Set.ofPred fun x => (x t).1 = sphBase (I t)

/-- **The collapse fibre is the union of the singular complexes of the positive-rank fat-wedge pieces.** -/
theorem fibreW_eq_iSup [Nonempty (PosIdx I A)] :
    fibreW I A = ⨆ t : PosIdx I A, singSub (fatPiece I A t.1) := by
  refine le_antisymm (le_of_mem fun k σ hσ => ?_) (iSup_le fun t => le_of_mem fun k σ hσ => ?_)
  · rw [mem_fibreW_iff, inFibreUnion_iff] at hσ
    rw [Subfunctor.iSup_obj, Set.mem_iUnion]
    rcases hσ with h0 | ⟨t, htA, hIt, hb⟩
    · obtain ⟨t⟩ := (inferInstance : Nonempty (PosIdx I A))
      exact ⟨t, (mem_singSub_iff _ σ).2 fun s => h0 s t.1⟩
    · exact ⟨⟨t, htA, Nat.pos_of_ne_zero hIt⟩, (mem_singSub_iff _ σ).2 fun s => hb s⟩
  · rw [mem_fibreW_iff, inFibreUnion_iff]
    exact Or.inr ⟨t.1, t.2.1, t.2.2.ne', fun s => (mem_singSub_iff _ σ).1 hσ s⟩

end StableAdams.ArithmeticFractureSquare.RigidGLSphereBundle
