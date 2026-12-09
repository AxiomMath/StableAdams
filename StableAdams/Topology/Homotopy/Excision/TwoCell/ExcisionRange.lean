module

public import StableAdams.Topology.Homotopy.Excision.TwoCell.Triad
import Mathlib.Tactic.Measurability.Init
import Mathlib.Tactic.Positivity.Finset
import StableAdams.Topology.Homotopy.Excision.TwoCell.ExcisionMap

@[expose] public section

/-!
# Composing excision ranges along a tower of second-side cells

Partial ingredient of `proof-high-cell-relative-excision` (first paragraph: a finite second-side
cell family is added one cell at a time, factoring the actual inclusion into maps each surjective
or bijective in the range). NOT the record `high-cell-relative-excision`.

* `ExcRange g N`: the pair map `g` is surjective on `π_rel j` for `3 ≤ j ≤ N` and injective for
  `3 ≤ j < N` (`j = n + 3`).
* `ExcRange.comp`: ranges compose to the minimum.
* `excRange_eMap`: the two-cell excision gives `ExcRange e (r + s)`.
* `CellAttach` of the first layer over the next base is `attachDC` (pasting), and the next base is
  Hausdorff (`CellAttach.t2Space`), so the step can be iterated along `A = C₀ ⊆ C₁ ⊆ … ⊆ C_m`
  with `C_{i+1} = C_i ∪ D^{s_i + 1}`: the composite of the step maps
  `(D_i, C_i) → (D_{i+1}, C_{i+1})` has range `min_i (r + s_i)`.
-/

open Set CategoryTheory Limits
open scoped unitInterval

universe u v w

noncomputable section

namespace StableAdams.GammaSpaceHomotopyTheory.TwoCellRelativeExcision

open StableAdams.GammaSpaceHomotopyTheory.PuncturedCellRetraction StableAdams.GammaSpaceHomotopyTheory.Whitehead StableAdams.GammaSpaceHomotopyTheory.RelativeHomotopyGroupStructure.RelGroup

/-- **Excision range** of a based pair map. -/
def ExcRange {X : Type u} {Y : Type v} [TopologicalSpace X] [TopologicalSpace Y] {A : Set X}
    {B : Set Y} {a : A} {b : B} (g : BasedPairMap A B a b) (N : ℕ) : Prop :=
  (∀ n : ℕ, n + 3 ≤ N → Function.Surjective (RelHomotopyGroup.mapHom (n + 1) g)) ∧
    ∀ n : ℕ, n + 3 < N → Function.Injective (RelHomotopyGroup.mapHom (n + 1) g)

/-- Ranges compose to the minimum. -/
theorem ExcRange.comp {X : Type u} {Y : Type v} {Z : Type w} [TopologicalSpace X]
    [TopologicalSpace Y] [TopologicalSpace Z] {A : Set X} {B : Set Y} {C : Set Z} {a : A} {b : B}
    {c : C} {f : BasedPairMap A B a b} {g : BasedPairMap B C b c} {N M : ℕ} (hf : ExcRange f N)
    (hg : ExcRange g M) : ExcRange (g.comp f) (min N M) := by
  have hc : ∀ n, ⇑(RelHomotopyGroup.mapHom (n + 1) (g.comp f)) =
      ⇑(RelHomotopyGroup.mapHom (n + 1) g) ∘ ⇑(RelHomotopyGroup.mapHom (n + 1) f) := by
    intro n
    rw [← RelHomotopyGroup.mapHom_comp]
    rfl
  refine ⟨fun n hn => ?_, fun n hn => ?_⟩
  · rw [hc]; exact (hg.1 n (le_trans hn (min_le_right _ _))).comp
      (hf.1 n (le_trans hn (min_le_left _ _)))
  · rw [hc]; exact (hg.2 n (lt_of_lt_of_le hn (min_le_right _ _))).comp
      (hf.2 n (lt_of_lt_of_le hn (min_le_left _ _)))

namespace TwoCell

variable {E F : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] {K : Type u}
  {A B C D : TopCat.{u}} {iB : B ⟶ D} {iC : C ⟶ D} {r s : ℕ}

/-- The two-cell excision as an excision range `r + s`. -/
theorem excRange_eMap (hr : Module.finrank ℝ E = r + 1) (hs : Module.finrank ℝ F = s + 1)
    [T2Space A] (a₀ : A) (hB : CellAttach (E := E) (K := K) A B)
    (hC : CellAttach (E := F) (K := PUnit.{u + 1}) A C) (sq : IsPushout hB.j hC.j iB iC) :
    ExcRange (eMap hB hC sq a₀) (r + s) :=
  ⟨fun n hn => eMap_surjective hr hs sq a₀ n hn,
    fun n hn => eMap_injective hr hs sq a₀ n (by omega)⟩

end TwoCell

end StableAdams.GammaSpaceHomotopyTheory.TwoCellRelativeExcision
