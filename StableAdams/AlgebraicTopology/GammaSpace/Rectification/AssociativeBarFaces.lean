module

public import StableAdams.AlgebraicTopology.GammaSpace.OperatorCategory.Hom
import Mathlib.Tactic.Lemma
import StableAdams.AlgebraicTopology.GammaSpace.OperatorCategory.IdentityLabelled
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# A characterization of the ordered fiber lists

`fibL_eq_of`: for a based map `α : X ⟶ Y` and a nonbase output `j`, a strictly increasing list whose
members are exactly the elements of the fiber of `α` over `j` is the fiber list `fibL α j`.
-/

open CategoryTheory Opposite Simplicial

universe u

namespace StableAdams.GammaSpaceHomotopyTheory.UniverseGeneralGammaRectification

open StableAdams.GammaSpaceHomotopyTheory.AssociativeRectification

open FinPt
open StableAdams.GammaSpaceHomotopyTheory.DegreewiseHammockComparison.BEOp

variable {M : Type u} [Monoid M]

lemma fibL_eq_of {X Y : FinPt} (α : X ⟶ Y) (j : Fin Y.n) (l : List X.Elt)
    (hl : l.Pairwise (· < ·)) (hm : ∀ x, x ∈ l ↔ α.toFun x = j.succ) : fibL α j = l := by
  refine List.Perm.eq_of_pairwise' (pairwise_fibL α j) hl ?_
  refine (List.perm_ext_iff_of_nodup (nodup_fibL _ _) (hl.imp ne_of_lt)).2 fun x => ?_
  rw [mem_fibL, hm]

end StableAdams.GammaSpaceHomotopyTheory.UniverseGeneralGammaRectification
