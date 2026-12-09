module

public import StableAdams.Topology.Homotopy.Cube.PuncturedDisk
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import Mathlib.Data.Sym.Sym2.Init
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.NormNum.GCD
import Mathlib.Tactic.Positivity.Finset

@[expose] public section

/-!
# The punctured-cell deformation, with its support

Properties of the deformation `CellAttach.H` of the complement of the punctures used by the two-cell
excision argument: it starts at the identity (`H_zero'`), ends in the range of `j` (`H_one_mem`),
fixes the range of `j` (`H_fix'`), and moves points of the closed cells only within the closed
cells (`H_mem_range_Φ`).
-/

open Set Metric Topology CategoryTheory
open scoped unitInterval

universe u

noncomputable section

namespace StableAdams.GammaSpaceHomotopyTheory.PuncturedCellRetraction.CellAttach

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {K : Type u}
variable {W Z : TopCat.{u}} (A : CellAttach (E := E) (K := K) W Z) (v : K → E)
  (hv : ∀ k, ‖v k‖ < 1)

lemma H_zero' (x : ((A.punct v hv)ᶜ : Set Z)) : A.H v hv (x, 0) = x := by
  obtain ⟨y, rfl⟩ := A.surjective_Q v hv x
  rw [H_Q]
  rcases y with w | ⟨k, d⟩
  · rfl
  · change A.Q v hv (Sum.inr ⟨k, radial v hv k d 0⟩) = _
    have : radial v hv k d 0 = d := by
      apply Subtype.ext; apply Subtype.ext
      exact Radial.G_zero d.2
    rw [this]

lemma H_one_mem (x : ((A.punct v hv)ᶜ : Set Z)) : (A.H v hv (x, 1) : Z) ∈ Set.range A.j := by
  obtain ⟨y, rfl⟩ := A.surjective_Q v hv x
  rw [H_Q]
  rcases y with w | ⟨k, d⟩
  · exact ⟨w, rfl⟩
  · exact A.Φ_mem_range_j (Radial.G_one (hv k) d.2)

lemma H_fix' (x : ((A.punct v hv)ᶜ : Set Z)) (t : I) (hx : (x : Z) ∈ Set.range A.j) :
    A.H v hv (x, t) = x := by
  obtain ⟨w, hw⟩ := hx
  have : x = A.Q v hv (Sum.inl w) := Subtype.ext hw.symm
  subst this
  rw [H_Q]
  rfl

/-- The deformation keeps the closed cells in the closed cells. -/
lemma H_mem_range_Φ (x : ((A.punct v hv)ᶜ : Set Z)) (t : I) (hx : (x : Z) ∈ Set.range A.Φ) :
    (A.H v hv (x, t) : Z) ∈ Set.range A.Φ := by
  obtain ⟨⟨k, d⟩, hd⟩ := hx
  have hne : (d : E) ≠ v k := by
    intro h
    apply x.2
    refine ⟨k, ?_⟩
    rw [← hd]
    change A.Φ ⟨k, ⟨v k, _⟩⟩ = A.Φ ⟨k, d⟩
    congr 2
    exact Subtype.ext h.symm
  have : x = A.Q v hv (Sum.inr ⟨k, ⟨d, hne⟩⟩) := Subtype.ext hd.symm
  rw [this, H_Q]
  exact ⟨_, rfl⟩

end StableAdams.GammaSpaceHomotopyTheory.PuncturedCellRetraction.CellAttach
