module

public import StableAdams.Topology.Covering.PuncturedPlane.Cohomology
import Mathlib.Tactic.Lemma
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Vanishing of restrictions to smaller subsets

`Hmap_incl_comp`: a cohomology class of `T` that restricts to zero on a subset `W` restricts to zero
on every `P ⊆ W`.
-/

noncomputable section

open Set Topology CategoryTheory StableAdams.EtaleHomotopyType

namespace StableAdams.AlgebraicPermutativeCategories.HigherKilling

variable (k : Type) [Field k]

/-- Restriction to a smaller subset factors through a larger one. -/
lemma Hmap_incl_comp {T : TopCat.{0}} {P W : Set T} (hPW : P ⊆ W) {n : ℕ}
    (c : ConstCoh.H k (TopCat.toSSet.obj T) n)
    (hc : ConstCoh.Hmap k (TopCat.toSSet.map (inclU W)) n c = 0) :
    ConstCoh.Hmap k (TopCat.toSSet.map (inclU P)) n c = 0 := by
  let j : TopCat.of P ⟶ TopCat.of W := TopCat.ofHom ⟨fun x => ⟨x.1, hPW x.2⟩, continuous_subtype_val.subtype_mk _⟩
  have hfac : inclU P = j ≫ inclU W := rfl
  rw [hfac, Functor.map_comp, ConstCoh.Hmap_comp_apply, hc, map_zero]

end StableAdams.AlgebraicPermutativeCategories.HigherKilling
