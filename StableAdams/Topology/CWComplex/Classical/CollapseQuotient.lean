module

public import StableAdams.Topology.CWComplex.Classical.Collapse
public import Aesop.BuiltinRules
public import Mathlib.Topology.Compactness.CompactlyGeneratedSpace
import Mathlib.Tactic.Linter.HaveILetI
import Mathlib.Topology.Connected.Separation
import Mathlib.Topology.UniformSpace.Uniformizable
import StableAdams.Topology.CWComplex.Attachment.Basic
import StableAdams.Topology.CWComplex.HomotopyExtension.RelCWComplex
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Collapsing a CW subcomplex: separation and the cells

For a CW complex `C` in a Hausdorff space and a
nonempty subcomplex `E`, and any quotient map `π : C → Q` identifying exactly the points of `E`:

* `Q` is Hausdorff (`t2Space`); a CW complex in a Hausdorff space is compactly generated
  (`uCompactlyGeneratedSpace_complex`);
* the CW structure `cwComplex` has the new `0`-cell `pt` (closed cell `{pt}`) and the old cells
  outside `E`, with the original characteristic maps followed by `π`.
-/

open Topology Set Metric CategoryTheory Limits

universe u

noncomputable section

set_option linter.unusedSectionVars false

namespace StableAdams.GammaSpaceHomotopyTheory.DegreewiseHammockComparison.CWCollapse

open Topology.RelCWComplex StableAdams.ArithmeticFractureSquare.NDR StableAdams.ArithmeticFractureSquare.CWHEP

variable {X : Type u} [TopologicalSpace X] [T2Space X] {C : Set X} [CWComplex C]
  {Q : Type u} [TopologicalSpace Q] {E : Subcomplex C} {π : C → Q}

/-! ### The subcomplex as a subspace -/

variable (E) in
/-- The subcomplex `E`, as a subspace of `C`. -/
abbrev sub : Set C := {c | (c : X) ∈ (E : Set X)}

/-! ### Hausdorffness -/

variable (E) in
/-- The map `E → *`. -/
def toPt : C(sub E, PUnit.{u + 1}) := ContinuousMap.const _ PUnit.unit

/-- **The collapse is Hausdorff**: it injects continuously into the Hausdorff pushout
`C ⊔_E *` of the closed HEP inclusion `E ⊂ C`. -/
theorem t2Space (hπ : IsCollapse E π) : T2Space Q := by
  haveI : T2Space (Pushout (toPt E)) :=
    Pushout.t2Space_pushout (isClosedHEP_subcomplex (C := C) (D := ∅) E)
  let g : Q → Pushout (toPt E) := fun z =>
    Pushout.inB (toPt E) (Function.surjInv hπ.surjective z)
  have hg : ∀ a, g (π a) = Pushout.inB (toPt E) a := by
    intro a
    have h := Function.surjInv_eq hπ.surjective (π a)
    rcases (hπ.eq_iff _ _).1 h with h' | ⟨h1, h2⟩
    · simp only [g, h']
    · simp only [g]
      rw [Pushout.inB_eq_inX (f := toPt E) ⟨_, h1⟩, Pushout.inB_eq_inX (f := toPt E) ⟨a, h2⟩]
  have hcont : Continuous g := by
    rw [hπ.isQuotientMap.continuous_iff]
    have : g ∘ π = Pushout.inB (toPt E) := funext hg
    rw [this]
    exact (Pushout.inB (toPt E)).continuous
  refine T2Space.of_injective_continuous (f := g) ?_ hcont
  intro z z' h
  obtain ⟨a, rfl⟩ := hπ.surjective z
  obtain ⟨b, rfl⟩ := hπ.surjective z'
  rw [hg, hg] at h
  by_cases ha : a ∈ sub E
  · by_cases hb : b ∈ sub E
    · exact hπ.eq_of_mem ha hb
    · have h2 : Pushout.inB (toPt E) b = Pushout.inX (toPt E) (toPt E ⟨a, ha⟩) :=
        h.symm.trans (Pushout.inB_eq_inX (f := toPt E) ⟨a, ha⟩)
      obtain ⟨hb', -⟩ := Pushout.inB_eq_inX_iff.1 h2
      exact absurd hb' hb
  · rw [Pushout.eq_of_inB_eq ha h]

/-! ### Compact generation -/

instance uCompactlyGeneratedSpace_empty : UCompactlyGeneratedSpace.{u} (∅ : Set X) :=
  uCompactlyGeneratedSpace_of_isClosed fun s _ => by
    rw [Set.eq_empty_of_isEmpty s]
    exact isClosed_empty

/-- A CW complex in a Hausdorff space is compactly generated. -/
theorem uCompactlyGeneratedSpace_complex : UCompactlyGeneratedSpace.{u} C :=
  uCompactlyGeneratedSpace_relCW (C := C) (D := ∅)

/-! ### The cells -/

section Cells

variable (hπ : IsCollapse E π) (hE : (E : Set X).Nonempty)

theorem cell_cwComplex (n : ℕ) :
    letI := cwComplex hπ hE
    RelCWComplex.cell (univ : Set Q) n = ({c : cell C n // c ∉ E.I n} ⊕ ULift.{u} (PLift (n = 0)))
    := rfl

/-- The basepoint `pt` is the new `0`-cell. -/
theorem closedCell_inr :
    letI := cwComplex hπ hE
    closedCell (C := (univ : Set Q)) 0 (Sum.inr ⟨⟨rfl⟩⟩) = {pt π hE} :=
  qmap_image_inr hπ hE _ (nonempty_closedBall.2 zero_le_one)

theorem openCell_inr :
    letI := cwComplex hπ hE
    openCell (C := (univ : Set Q)) 0 (Sum.inr ⟨⟨rfl⟩⟩) = {pt π hE} :=
  qmap_image_inr hπ hE _ (ball_nonempty 0)

theorem closedCell_inl {n : ℕ} (c : {c : cell C n // c ∉ E.I n}) :
    letI := cwComplex hπ hE
    closedCell (C := (univ : Set Q)) n (Sum.inl c) =
      π '' (Subtype.val ⁻¹' closedCell (C := C) n c.1) :=
  qmap_image_closedBall_inl hπ hE c

theorem openCell_inl {n : ℕ} (c : {c : cell C n // c ∉ E.I n}) :
    letI := cwComplex hπ hE
    openCell (C := (univ : Set Q)) n (Sum.inl c) =
      π '' (Subtype.val ⁻¹' openCell (C := C) n c.1) :=
  qmap_image_ball_inl hπ hE c

end Cells

end StableAdams.GammaSpaceHomotopyTheory.DegreewiseHammockComparison.CWCollapse
