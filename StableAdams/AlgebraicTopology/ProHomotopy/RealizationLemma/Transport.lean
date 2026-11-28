module

public import StableAdams.AlgebraicTopology.SimplicialSet.Homology.FieldCohomology
import Mathlib.Tactic.Lemma
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Cohomology maps of an isomorphism of simplicial sets

For an isomorphism `e : S ≅ T` of simplicial sets and a field `k`, the pullbacks in cohomology
along `e.hom` and `e.inv` satisfy `Hmap k e.hom n (Hmap k e.inv n c) = c`
(`ConstCoh.Hmap_hom_inv_apply`).
-/

noncomputable section

universe u v w v' w'

open CategoryTheory

namespace StableAdams.EtaleHomotopyType

namespace ConstCoh

variable {k : Type u} [Field k]

lemma Hmap_hom_inv_apply {S T : SSet.{u}} (e : S ≅ T) (n : ℕ) (c : H k S n) :
    Hmap k e.hom n (Hmap k e.inv n c) = c := by
  rw [← Hmap_comp_apply, e.hom_inv_id, Hmap_id]
  rfl

end ConstCoh

end StableAdams.EtaleHomotopyType
