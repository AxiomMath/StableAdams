module

public import StableAdams.CategoryTheory.Operad.Terms
public import Mathlib.CategoryTheory.Category.Pointed

@[expose] public section

/-!
# The non-basepoint elements of a pointed set

`Pos S` is the subtype `{s // s ≠ *}` of the elements of a pointed set `S` other than its
basepoint.
-/

open CategoryTheory Equiv Function

universe u

noncomputable section

namespace StableAdams.GammaSpaceHomotopyTheory.HammockWordSplitting.OpTerms

open StableAdams.GammaSpaceHomotopyTheory.RelativeCategoryHammocks StableAdams.GammaSpaceHomotopyTheory.RelativeCategoryHammocks.SetOperad

variable {O : ℕ → Type u} (St : Str O) [Unique (O 0)]

variable {S : Pointed.{u}}

variable {St}

/-! ### The non-basepoint elements -/

/-- The non-basepoint elements. -/
abbrev Pos (S : Pointed.{u}) : Type u := {s : S // s ≠ S.point}

end StableAdams.GammaSpaceHomotopyTheory.HammockWordSplitting.OpTerms

end
