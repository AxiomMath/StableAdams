module

public import StableAdams.Topology.CWComplex.Classical.CGWHProduct
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The basepoint of a finite product of pointed CW complexes

For finitely many Hausdorff CW complexes `A j` whose basepoint subcomplexes are the points `a₀ j`,
the product of the basepoint subcomplexes (`prodSubcomplex`) is the basepoint of the product
(`coe_prodSubcomplex_pt`).
-/

open Set Topology StableAdams.GammaSpaceHomotopyTheory.RelativeCategoryHammocks.CWProduct

noncomputable section

universe u

namespace StableAdams.ConnectiveComplexKTheory.Principalization

variable {ι : Type} [Fintype ι] {A : ι → Type u} [∀ j, TopologicalSpace (A j)] [∀ j, T2Space (A j)]
  [∀ j, Topology.CWComplex (univ : Set (A j))]

/-- The product of the basepoint subcomplexes is the basepoint of the product. -/
theorem coe_prodSubcomplex_pt (a₀ : ∀ j, A j) (pt : ∀ j, Topology.CWComplex.Subcomplex (univ : Set (A j)))
    (hpt : ∀ j, (pt j : Set (A j)) = {a₀ j}) :
    (prodSubcomplex pt : Set (P A)) = {(show P A from a₀)} := by
  rw [coe_prodSubcomplex]
  ext y
  simp only [mem_preimage, mem_univ_pi, hpt, mem_singleton_iff]
  exact ⟨fun h => funext h, fun h j => congrFun h j⟩

variable {C : ι → Type u} [∀ j, TopologicalSpace (C j)] [∀ j, T2Space (C j)]
  [∀ j, Topology.CWComplex (univ : Set (C j))] {T : ι → Type u} [∀ j, TopologicalSpace (T j)]

end StableAdams.ConnectiveComplexKTheory.Principalization
