module

public import Mathlib.Topology.UnitInterval

@[expose] public section

/-
Copyright (c) 2026 Jiazhen Xia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jiazhen Xia

Adapted from https://github.com/jzxia/WhiteheadTheorem (Apache 2.0), by way of https://github.com/Vilin97/lean-pool.
-/

namespace StableAdams.GammaSpaceHomotopyTheory.Whitehead

/-!
# Multiplication on the unit interval

Multiplication on the unit interval `I` is continuous (`continuousMul`), and `zeroOne` is the set
`{0, 1} ⊆ ℝ`.
-/

namespace unitInterval
open _root_.unitInterval  

instance continuousMul : ContinuousMul I where
  continuous_mul := by
    apply Continuous.subtype_mk
    fun_prop

/-- `zeroOne` -/
abbrev zeroOne : Set ℝ := {0, 1}
instance : OfNat zeroOne 0 where ofNat := ⟨0, by norm_num⟩  -- typecheck `0` as an element of {0, 1}
instance : OfNat zeroOne 1 where ofNat := ⟨1, by norm_num⟩

end unitInterval

end StableAdams.GammaSpaceHomotopyTheory.Whitehead
