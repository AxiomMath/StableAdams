module

public import StableAdams.AlgebraicTopology.AdamsConjecture.DiskModel.RadialFamily.Basic
import Mathlib.Tactic.Lemma
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The four blocks of the block parameter

`blockU_ll`, `blockU_lr`, `blockU_rl`, `blockU_rr`: the four blocks of the block parameter
`blockU s t`, namely `s` and `t` on the diagonal blocks and `1` on the two off-diagonal blocks.
-/

open Topology unitInterval

noncomputable section

namespace StableAdams.ArithmeticFractureSquare.Coherent

variable {a b n : ℕ}

lemma blockU_ll (s : Par a) (t : Par b) (j k : Fin a) :
    blockU s t (Fin.castAdd b j) (Fin.castAdd b k) = s j k := by simp [blockU]
lemma blockU_lr (s : Par a) (t : Par b) (j : Fin a) (k : Fin b) :
    blockU s t (Fin.castAdd b j) (Fin.natAdd a k) = 1 := by simp [blockU]
lemma blockU_rl (s : Par a) (t : Par b) (j : Fin b) (k : Fin a) :
    blockU s t (Fin.natAdd a j) (Fin.castAdd b k) = 1 := by simp [blockU]
lemma blockU_rr (s : Par a) (t : Par b) (j k : Fin b) :
    blockU s t (Fin.natAdd a j) (Fin.natAdd a k) = t j k := by simp [blockU]

end StableAdams.ArithmeticFractureSquare.Coherent
