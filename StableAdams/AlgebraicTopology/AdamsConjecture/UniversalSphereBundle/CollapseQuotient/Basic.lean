module

public import StableAdams.AlgebraicTopology.AdamsConjecture.UniversalSphereBundle.FiberSequence.Naturality
public import Mathlib.Order.CompletePartialOrder
import Mathlib.CategoryTheory.Adhesive.Basic
import Mathlib.CategoryTheory.Limits.Shapes.Countable
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The rigid collapse union and the retractive rigid quotient of the actual bundle

For a block `A : Finset (Fin n)` of the actual rigid model (`E_T = B(X_T^I × GL_I^+, GL^I × GL_I^+)` for `T ⊆ A`,
base `B = E_∅`, zero section `zsec`, projection `rigidRetrGL A ∅`):

* `rigidCollapse I A`: the corrected collapse collection, the proper `T ⊊ A` with `T = ∅` (the pointed `{0}`) or some
  `t ∈ A \ T` of positive rank `I t ≠ 0`;
* `collapseUnion I A`: the actual union `L = B ∪ ⋃_{T ∈ 𝒞} E_T ⊆ E_A` (subcomplex), where `B` is the
  image of the zero section (`le_collapseUnion_zsec`, `le_collapseUnion`);
* `rigidQuot I A`: the retractive rigid quotient `Q = E_A ⊔_L B` (actual pushout of simplicial sets), with its
  projection `quotProj : Q ⟶ B`, zero section `quotSec : B ⟶ Q` and quotient map `quotMap : E_A ⟶ Q`;
  `quotSec_proj` (`p s = 1`), `quotMap_proj` (`p ∘ q = p_A`), `zsec_quotMap` (the zero section of `E_A` goes to the
  zero section of `Q`).
-/

open CategoryTheory Limits Opposite Simplicial StableAdams.ConnectiveComplexKTheory

noncomputable section

namespace StableAdams.ArithmeticFractureSquare.RigidGLSphereBundle

variable {n : ℕ} (I : Fin n → ℕ)

/-- **The corrected collapse collection** of a block `A`: proper `T ⊊ A` with `T = ∅` or a positive-rank
`t ∈ A \ T` (`d_I(T) = {0}`). -/
def rigidCollapse (A : Finset (Fin n)) : Set (Finset (Fin n)) :=
  {T | T ⊂ A ∧ (T = ∅ ∨ ∃ t ∈ A \ T, I t ≠ 0)}

variable (A : Finset (Fin n))

/-- `E_A` and `B = E_∅`. -/
abbrev EA : SSet.{0} := (rigidGL n I A).actionCat.singNerve
abbrev BB : SSet.{0} := (rigidGL n I ∅).actionCat.singNerve

/-- **The rigid collapse union** `L = B ∪ ⋃_{T ∈ 𝒞} E_T ⊆ E_A`. -/
def collapseUnion : (EA I A).Subcomplex :=
  SSet.Subcomplex.range (zsec (I := I) A) ⊔
    ⨆ T : {T : Finset (Fin n) // T ∈ rigidCollapse I A}, SSet.Subcomplex.range (rigidInclGL (I := I) T.2.1.1)

theorem le_collapseUnion_zsec : SSet.Subcomplex.range (zsec (I := I) A) ≤ collapseUnion I A := le_sup_left

theorem le_collapseUnion {T : Finset (Fin n)} (hT : T ∈ rigidCollapse I A) :
    SSet.Subcomplex.range (rigidInclGL (I := I) hT.1.1) ≤ collapseUnion I A :=
  le_sup_of_le_right (le_iSup (fun T : {T : Finset (Fin n) // T ∈ rigidCollapse I A} =>
    SSet.Subcomplex.range (rigidInclGL (I := I) T.2.1.1)) ⟨T, hT⟩)

/-- The retraction of `L` onto the base. -/
abbrev unionRetr : (collapseUnion I A : SSet.{0}) ⟶ BB I := (collapseUnion I A).ι ≫ rigidRetrGL A ∅

/-- **The retractive rigid quotient** `Q = E_A ⊔_L B`. -/
abbrev rigidQuot : SSet.{0} := pushout (collapseUnion I A).ι (unionRetr I A)

/-- The quotient map `E_A ⟶ Q`. -/
abbrev quotMap : EA I A ⟶ rigidQuot I A := pushout.inl _ _

/-- The zero section `B ⟶ Q`. -/
abbrev quotSec : BB I ⟶ rigidQuot I A := pushout.inr _ _

/-- The projection `Q ⟶ B`. -/
def quotProj : rigidQuot I A ⟶ BB I := pushout.desc (rigidRetrGL A ∅) (𝟙 _) (by simp [unionRetr])

@[reassoc (attr := simp)]
theorem quotMap_proj : quotMap I A ≫ quotProj I A = rigidRetrGL A ∅ := pushout.inl_desc _ _ _

/-- **The quotient is retractive**: `p ∘ s = 1`. -/
@[reassoc (attr := simp)]
theorem quotSec_proj : quotSec I A ≫ quotProj I A = 𝟙 _ := pushout.inr_desc _ _ _

/-- The pushout square identity `L ⟶ E_A ⟶ Q = L ⟶ B ⟶ Q`. -/
theorem quot_condition : (collapseUnion I A).ι ≫ quotMap I A = unionRetr I A ≫ quotSec I A := pushout.condition

/-- **The zero section of `E_A` goes to the zero section of `Q`.** -/
theorem zsec_quotMap : zsec (I := I) A ≫ quotMap I A = quotSec I A := by
  have h : zsec (I := I) A = SSet.Subcomplex.lift (zsec (I := I) A) (le_collapseUnion_zsec I A) ≫ (collapseUnion I A).ι :=
    rfl
  rw [h, Category.assoc, quot_condition, ← Category.assoc, unionRetr, ← Category.assoc, ← h, zsec_proj,
    Category.id_comp]

end StableAdams.ArithmeticFractureSquare.RigidGLSphereBundle
