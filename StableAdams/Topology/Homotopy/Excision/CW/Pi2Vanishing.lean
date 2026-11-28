module

public import StableAdams.Topology.Homotopy.Excision.SubspacePair
public import StableAdams.Topology.CWComplex.Classical.SubcomplexLattice
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic.Linter.HaveILetI
import Mathlib.Tactic.Positivity.Finset
import StableAdams.Topology.CWComplex.CellularApproximation.Relative
import StableAdams.Topology.Homotopy.RelativeHomotopyGroup.Compression

@[expose] public section

/-!
# Vanishing of `π₂` of a pair with high relative cells

`pi2_trivial`: for subcomplexes `P ≤ Q` of a Hausdorff relative CW complex whose relative cells all
have dimension `≥ 3`, every class of `π₂(Q, P)` (public relative cube group, any basepoint in `P`)
is trivial. By the cellular approximation input `StableAdams.ArithmeticFractureSquare.CWHEP.exists_compress`
for the nested relative CW structure `relCWOfNested` (whose relative `3`-skeleton is `P`), a
representative is homotopic rel boundary (the boundary already lies in `P`) to a map into `P`;
the compression criterion concludes.
-/

open Set Topology RelCWComplex
open scoped unitInterval Topology.Homotopy

universe u

noncomputable section

namespace StableAdams.GammaSpaceHomotopyTheory.HighCellRelativeExcision

open StableAdams.GammaSpaceHomotopyTheory.Whitehead StableAdams.GammaSpaceHomotopyTheory.RelativeHomotopyGroupStructure.RelGroup StableAdams.ArithmeticFractureSquare.CWCylinder

variable {X : Type u} [TopologicalSpace X] [T2Space X] {W D₀ : Set X} [RelCWComplex W D₀]

/-- The relative `3`-skeleton of `Q` over `P` is `P` when all relative cells have dimension
`≥ 3`. -/
theorem skeletonLT_three_subset {P Q : Subcomplex W} (hPQ : P ≤ Q)
    (hdim : ∀ n (i : cell W n), i ∈ Q.I n → i ∉ P.I n → 3 ≤ n) {x : X}
    (hx : x ∈ (@skeletonLT X _ _ (Q : Set X) (P : Set X) (relCWOfNested hPQ) 3 : Set X)) :
    x ∈ (P : Set X) := by
  letI := relCWOfNested hPQ
  rcases mem_skeletonLT_iff.1 hx with hP | ⟨m, hm, j, -⟩
  · exact hP
  · have j' : {j : Q.I m // (j : cell W m) ∉ P.I m} := j
    have := hdim m j'.1.1 j'.1.2 j'.2
    have hm' : m < 3 := by exact_mod_cast hm
    omega

theorem pi2_trivial {P Q : Subcomplex W} (hPQ : P ≤ Q)
    (hdim : ∀ n (i : cell W n), i ∈ Q.I n → i ∉ P.I n → 3 ≤ n) (hPQs : (P : Set X) ⊆ Q)
    (p : X) (hp : p ∈ (P : Set X))
    (x : π_rel 2 (Q : Set X) (rel (P : Set X) Q) (bp hPQs p hp)) : x = 1 := by
  induction x using Quotient.inductionOn with
  | h f =>
  letI := relCWOfNested hPQ
  let b : C(Fin 2 → I, X) := ⟨fun y => ((f.1 y : (Q : Set X)) : X),
    continuous_subtype_val.comp f.1.continuous⟩
  obtain ⟨b', H, hHQ, hb'⟩ := StableAdams.ArithmeticFractureSquare.CWHEP.exists_compress (C' := (Q : Set X))
    (D' := (P : Set X)) 2 b (fun y => (f.1 y).2)
  have hb'P : ∀ y, b' y ∈ (P : Set X) := fun y => skeletonLT_three_subset hPQ hdim (hb' y)
  let g : C(I^Fin 2, (Q : Set X)) := ⟨fun y => ⟨b' y, hPQs (hb'P y)⟩,
    b'.continuous.subtype_mk _⟩
  have hbd : ∀ y ∈ (∂I^2), b y ∈ (skeletonLT (Q : Set X) ((2 + 1 : ℕ) : ℕ∞) : Set X) :=
    fun y hy => (skeletonLT (Q : Set X) _).base_subset (f.2.1 y hy)
  let H' : ContinuousMap.HomotopyRel f.1 g (∂I^2) :=
    { toFun := fun ty => ⟨H ty, hHQ ty⟩
      continuous_toFun := H.continuous.subtype_mk _
      map_zero_left := fun y => Subtype.ext (H.apply_zero y)
      map_one_left := fun y => Subtype.ext (H.apply_one y)
      prop' := fun t y hy => Subtype.ext (H.eq_fst t (hbd y hy)) }
  rw [RelHomotopyGroup.one_def]
  exact RelHomotopyGroup.compression_criterion_1 1 (Q : Set X) (rel (P : Set X) Q) _ f g
    (by rintro _ ⟨y, rfl⟩; exact hb'P y) H'

end StableAdams.GammaSpaceHomotopyTheory.HighCellRelativeExcision
