module

public import Mathlib.Data.Set.Operations
import Mathlib.Data.Finset.Attr
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.Measurability.Init
import Mathlib.Tactic.NormNum.Abs
import Mathlib.Tactic.NormNum.DivMod
import Mathlib.Tactic.NormNum.OfScientific
import Mathlib.Tactic.NormNum.Pow
import Mathlib.Tactic.TypeStar

@[expose] public section

/-
Copyright (c) 2026 Jiazhen Xia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jiazhen Xia

Adapted from https://github.com/jzxia/WhiteheadTheorem (Apache 2.0), by way of
https://github.com/Vilin97/lean-pool.
-/

namespace StableAdams.GammaSpaceHomotopyTheory.Whitehead


set_option backward.privateInPublic true




/- A pointed map from `(X, x₀)` to `(Y, y₀)` is a function `f : X → Y` such that `f x₀ = y₀`. -/
/-- `IsPointedMap` -/
class IsPointedMap {X Y : Type*} [Inhabited X] [Inhabited Y] (f : X → Y) : Prop where
  map_default : f default = default

namespace ExactSeq

/- The sequence `X --f-> Y --g-> Z` of pointed sets is said to be exact at `Y`
if `Ker g = Im f`. -/
/-- `IsExactAt` -/
def IsExactAt {X Y Z : Type*} [Inhabited Z]
    (f : X → Y) (g : Y → Z) : Prop :=
  g ⁻¹' {default} = Set.range f

lemma isExactAt_of_ker_supset_im_of_ker_subset_im
    {X Y Z : Type*} [Inhabited X] [Inhabited Y] [Inhabited Z]
    {f : X → Y} {g : Y → Z} [IsPointedMap f] [IsPointedMap g]
    (hsup : ∀ y, (∃ x, f x = y) → g y = default)
    (hsub : ∀ y, (g y = default) → ∃ x, f x = y) :
    IsExactAt f g := by
  apply Set.eq_of_subset_of_subset
  · intro y hy
    exact Set.mem_range.mpr <| hsub y <| Set.mem_preimage.mp hy
  · intro y hy
    exact Set.mem_preimage.mpr <| Set.mem_singleton_iff.mpr <| hsup y <| Set.mem_range.mp hy

/-!
Given an exact sequence
`A --a-> B --b-> C --c-> D --d-> E`
of five pointed sets, if `a` is surjective and `d` is injective, then `C = 0`.
*proof.*
- `Ker b = Im a = B` (since `a` is surjective)
- Hence `Im b = 0`
- `0 = Ker d = Im c` (since `d` is injective)
- Hence `Ker c = C`
- Use `Ker c = Im b` to conclude `C = 0`.
-/

variable {A B C D E : Type*}
variable [Inhabited A] [Inhabited B] [Inhabited C] [Inhabited D] [Inhabited E]

end ExactSeq

end StableAdams.GammaSpaceHomotopyTheory.Whitehead
