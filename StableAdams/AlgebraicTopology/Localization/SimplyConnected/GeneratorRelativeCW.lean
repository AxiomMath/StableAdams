module

public import Mathlib.Combinatorics.Quiver.ReflQuiver
public import StableAdams.AlgebraicTopology.Localization.SphereDegreeGenerator.CellularChain.Basic
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The generators as relative CW pairs in universe `u`

The generators `j : A_j → B_j` of `StableAdams.ArithmeticFractureSquare.SphereDegree` live in `Type`, while the attachment
interface (`StableAdams.ArithmeticFractureSquare.CWCat.CatAttach`) attaches categorical relative CW pairs in `TopCat.{u}`
to a space `X : Type u`. Here the two-cell relative CW structure of `j_{s,n,k}`
(`SphereDegreeGen.jRelCW`) is rebuilt, from the same point-set cell data, on the lifted map
`ULift j : ULift A_j → ULift B_j` in `TopCat.{u}` (`jRelCWU`). Its relative cells sit in
dimensions `n + k` and `n + k + 1`, both `≥ 2`, so it has no cells of dimension `0` or `1`.
-/

open CategoryTheory HomotopicalAlgebra Topology Set Metric
open StableAdams.ArithmeticFractureSquare.SphereDegreeGen

noncomputable section

universe u

namespace StableAdams.ArithmeticFractureSquare.StrictLocalization

/-! ### Lifting continuous maps -/

/-- `ULift.up` as a continuous map. -/
def upC (X : Type) [TopologicalSpace X] : C(X, ULift.{u} X) := ⟨ULift.up, continuous_uliftUp⟩

/-- `ULift.down` as a continuous map. -/
def downC (X : Type) [TopologicalSpace X] : C(ULift.{u} X, X) := ⟨ULift.down, continuous_uliftDown⟩

/-- The lift `ULift f : ULift X → ULift Y` of a continuous map. -/
def uliftC {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] (f : C(X, Y)) :
    C(ULift.{u} X, ULift.{u} Y) :=
  (upC.{u} Y).comp (f.comp (downC.{u} X))

@[simp] theorem uliftC_apply {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] (f : C(X, Y))
    (x : ULift.{u} X) : uliftC.{u} f x = ULift.up (f x.down) := rfl

/-! ### One-cell attachments, lifted -/

section OneCell

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] [CompactSpace X] [T2Space Y]
  (f : C(X, Y)) (hf : Function.Injective f) {m : ℕ}
  (χ : C(closedBall (0 : Fin m → ℝ) 1, Y))
  (hbd : ∀ b : closedBall (0 : Fin m → ℝ) 1, ‖(b : Fin m → ℝ)‖ = 1 → χ b ∈ range f)
  (hinj : ∀ b b' : closedBall (0 : Fin m → ℝ) 1, ‖(b : Fin m → ℝ)‖ < 1 →
    ‖(b' : Fin m → ℝ)‖ < 1 → χ b = χ b' → b = b')
  (hdisj : ∀ b : closedBall (0 : Fin m → ℝ) 1, ‖(b : Fin m → ℝ)‖ < 1 → χ b ∉ range f)
  (hcov : ∀ y : Y, y ∈ range f ∨ y ∈ range χ)

omit [CompactSpace X] [T2Space Y] in
theorem uliftC_injective (hf : Function.Injective f) : Function.Injective (uliftC.{u} f) :=
  fun _a _b h =>
  ULift.ext (hf (congrArg ULift.down h))

omit [CompactSpace X] [T2Space Y] in
theorem mem_range_uliftC_iff (y : ULift.{u} Y) : y ∈ range (uliftC.{u} f) ↔ y.down ∈ range f :=
  ⟨fun ⟨x, hx⟩ => ⟨x.down, by rw [← hx]; rfl⟩, fun ⟨x, hx⟩ => ⟨ULift.up x, by
    rw [uliftC_apply, hx]⟩⟩

/-- **A one-cell attachment recognized in `Type`, lifted to `TopCat.{u}`.** -/
def uliftOneCell : AttachCells.{u} (TopCat.RelativeCWComplex.basicCell m)
    (TopCat.ofHom (uliftC.{u} f)) :=
  oneCellAttachCells (uliftC.{u} f) (uliftC_injective f hf) ((upC.{u} Y).comp χ)
    (fun b hb => (mem_range_uliftC_iff f _).2 (hbd b hb))
    (fun b b' hb hb' h => hinj b b' hb hb' (congrArg ULift.down h))
    (fun b hb h => hdisj b hb ((mem_range_uliftC_iff f _).1 h))
    (fun y => by
      rcases hcov y.down with h | ⟨b, hb⟩
      · exact Or.inl ((mem_range_uliftC_iff f y).2 h)
      · exact Or.inr ⟨b, ULift.ext hb⟩)

end OneCell

/-! ### The two-cell structure of `ULift j_{s,n,k}` -/

section Generator

variable (s : ℤ) (n : ℕ) [NeZero n] (k : ℕ)

/-- `ULift j_{s,n,k}` as a morphism of `TopCat.{u}`. -/
abbrev jU : TopCat.of (ULift.{u} (SphereDegree.jSource.{u} s n k)) ⟶
    TopCat.of (ULift.{u} (SphereDegree.jTarget.{u} s n k)) :=
  TopCat.ofHom (uliftC.{u} (SphereDegree.jMap.{u} s n k))

theorem uliftC_f₁_comp_f₂ : TopCat.ofHom (uliftC.{u} (f₁.{u} s n k)) ≫
    TopCat.ofHom (uliftC.{u} (f₂.{u} s n k)) = jU.{u} s n k := rfl

/-- **The relative CW structure of `ULift j_{s,n,k}`** in `TopCat.{u}`: one `(n + k)`-cell and one
`(n + k + 1)`-cell, with the characteristic maps of `SphereDegreeGen.jRelCW`. -/
def jRelCWU : TopCat.RelativeCWComplex.{u} (jU.{u} s n k) :=
  twoStepRelCW (n + k) (uliftC_f₁_comp_f₂.{u} s n k)
    (uliftOneCell.{u} (f₁.{u} s n k) (f₁_injective.{u} s n k) (χ₁'.{u} s n k) (hbd₁.{u} s n k)
      (hinj₁.{u} s n k) (hdisj₁.{u} s n k) (hcov₁.{u} s n k))
    (uliftOneCell.{u} (f₂.{u} s n k) (f₂_injective.{u} s n k) (χ₂.{u} s n k) (hbd₂.{u} s n k)
      (χ₂_inj.{u} s n k) (hdisj₂.{u} s n k) (hcov₂.{u} s n k))

theorem isEmpty_jRelCWU_attachCells {m : ℕ} (h₁ : m ≠ n + k) (h₂ : m ≠ n + k + 1)
    (h : ¬ IsMax m) : IsEmpty ((jRelCWU.{u} s n k).attachCells m h).ι :=
  isEmpty_twoStepRelCW_attachCells (n + k) _ _ _ h₁ h₂ h

/-- **No relative cells of dimension `0` or `1`** when `n ≥ 2`. -/
theorem jRelCWU_low (hn : 2 ≤ n) :
    IsEmpty ((jRelCWU.{u} s n k).attachCells 0 (not_isMax 0)).ι ∧
      IsEmpty ((jRelCWU.{u} s n k).attachCells 1 (not_isMax 1)).ι :=
  ⟨isEmpty_jRelCWU_attachCells.{u} s n k (by omega) (by omega) _,
    isEmpty_jRelCWU_attachCells.{u} s n k (by omega) (by omega) _⟩

end Generator

end StableAdams.ArithmeticFractureSquare.StrictLocalization
