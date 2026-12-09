module

public import Mathlib.Combinatorics.Quiver.ReflQuiver
public import StableAdams.Topology.Homotopy.WeakHomotopyEquivalence.Basic
import StableAdams.AlgebraicTopology.SimplicialSet.Nerve.QuillenTheoremA.StructuredArrow
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Nerves of categories whose components have initial objects

For a small category `C` and a functor `Φ : C ⥤ Discrete D` (a decomposition of `C` into parts
indexed by `D`), if every fibre `Φ⁻¹(d)` has an object `I_d` which maps uniquely to every object of
the fibre, then `N Φ : N C ⟶ N (Discrete D)` is a weak equivalence (`nerveMap_discrete_weak'`).
The proof is Theorem A (`SignedWordHammockDiagram.ThmA.theoremA`): the comma category `d ↓ Φ` is the fibre
and `I_d` is initial in it.
-/

open CategoryTheory Limits

universe w

namespace StableAdams.GammaSpaceHomotopyTheory.FlaggedNecklaceCategory

open StableAdams.GammaSpaceHomotopyTheory.SignedWordHammockDiagram.ThmA

variable {C D : Type w} [SmallCategory C]

/-- **Fibrewise initial objects give a weak equivalence onto the discrete set of parts.** -/
theorem nerveMap_discrete_weak' (Φ : C ⥤ Discrete D)
    (hI : ∀ d : D, ∃ I : C, ∃ _ : Φ.obj I = ⟨d⟩,
      ∀ c : C, Φ.obj c = ⟨d⟩ → Nonempty (Unique (I ⟶ c))) :
    SSetW.IsWeakEquivalence (nerveMap Φ) := by
  refine theoremA Φ fun q => ?_
  obtain ⟨d⟩ := q
  obtain ⟨I, hId, hu⟩ := hI d
  let t : StructuredArrow (⟨d⟩ : Discrete D) Φ := StructuredArrow.mk (eqToHom hId.symm)
  refine toPoint_weak_of_initial (I₀ := t) (IsInitial.ofUniqueHom (fun s => ?_) fun s g => ?_)
  · have hs : Φ.obj s.right = ⟨d⟩ := (Discrete.ext (Discrete.eq_of_hom s.hom)).symm
    let u := Classical.choice (hu s.right hs)
    exact StructuredArrow.homMk u.default (Subsingleton.elim _ _)
  · have hs : Φ.obj s.right = ⟨d⟩ := (Discrete.ext (Discrete.eq_of_hom s.hom)).symm
    let u := Classical.choice (hu s.right hs)
    refine StructuredArrow.ext _ _ ?_
    exact (u.uniq g.right).trans (u.uniq _).symm

end StableAdams.GammaSpaceHomotopyTheory.FlaggedNecklaceCategory
