module

public import StableAdams.Topology.CWComplex.Classical.CGWHProduct
public import StableAdams.Topology.CWComplex.Classical.SubcomplexLattice
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Coordinate fat wedges are CW subcomplexes

Let `Y : ι → Type u` be a finite family of Hausdorff CW complexes with chosen zero-cell basepoints,
recorded as singleton subcomplexes `pt j` with carrier `{y₀ j}`. In the actual CGWH product
`P Y = k(∏ⱼ Yⱼ)` with its product CW structure
(`StableAdams.GammaSpaceHomotopyTheory.RelativeCategoryHammocks.CWProduct`):

* `coordSub j`: the product subcomplex with `j`-th factor `pt j` (`coe_coordSub`: `{y | yⱼ = y₀ⱼ}`);
* **`fatWedge`**: their finite union, a closed CW subcomplex with carrier `{y | ∃ j, yⱼ = y₀ⱼ}`
  (`coe_fatWedge`);
* `fatWedgeRelCW`: the actual relative CW structure of `P Y` over the fat wedge (complementary
  cells).
-/

open Set Topology Topology.RelCWComplex StableAdams.GammaSpaceHomotopyTheory.RelativeCategoryHammocks.CWProduct StableAdams.ArithmeticFractureSquare.CWCylinder

noncomputable section

universe u v w

namespace StableAdams.ConnectiveComplexKTheory.Principalization

section FatWedge

variable {ι : Type v} [Fintype ι] [DecidableEq ι] {Y : ι → Type u} [∀ j, TopologicalSpace (Y j)]
  [∀ j, T2Space (Y j)] [∀ j, CWComplex (univ : Set (Y j))] (y₀ : ∀ j, Y j)
  (pt : ∀ j, CWComplex.Subcomplex (univ : Set (Y j))) (hpt : ∀ j, (pt j : Set (Y j)) = {y₀ j})

/-- The factor subcomplexes with `pt j` in coordinate `j` and everything elsewhere. -/
def coordFactors (j : ι) : ∀ k, CWComplex.Subcomplex (univ : Set (Y k)) :=
  Function.update (fun k => (⊤ : CWComplex.Subcomplex (univ : Set (Y k)))) j (pt j)

/-- The coordinate subcomplex `{y | yⱼ = y₀ⱼ}`. -/
def coordSub (j : ι) : CWComplex.Subcomplex (univ : Set (P Y)) := prodSubcomplex (coordFactors pt j)

include hpt in
theorem coe_coordSub (j : ι) : (coordSub pt j : Set (P Y)) = {y | toPi y j = y₀ j} := by
  rw [coordSub, StableAdams.GammaSpaceHomotopyTheory.RelativeCategoryHammocks.CWProduct.coe_prodSubcomplex]
  ext y
  simp only [mem_preimage, mem_univ_pi, mem_ofPred_eq]
  constructor
  · intro h
    have := h j
    rwa [coordFactors, Function.update_self, hpt] at this
  · intro h k
    by_cases hk : k = j
    · subst hk
      rw [coordFactors, Function.update_self, hpt]; exact h
    · rw [coordFactors, Function.update_of_ne hk]; exact mem_univ _

/-- **The coordinate fat wedge**, the union of the coordinate subcomplexes. -/
def fatWedge : CWComplex.Subcomplex (univ : Set (P Y)) := Finset.univ.sup (coordSub pt)

include hpt in
/-- **The fat wedge is `{y | ∃ j, yⱼ = y₀ⱼ}`** (for every finite `ι`, empty included). -/
theorem coe_fatWedge : (fatWedge pt : Set (P Y)) = {y | ∃ j, toPi y j = y₀ j} := by
  rw [fatWedge, Subcomplex.coe_finset_sup]
  ext y
  simp [coe_coordSub y₀ pt hpt]

/-- **The actual relative CW structure of the product over its fat wedge.** -/
@[instance_reducible]
def fatWedgeRelCW : RelCWComplex (univ : Set (P Y)) (fatWedge pt : Set (P Y)) :=
  StableAdams.ArithmeticFractureSquare.CWHEP.relCWComplexOfSubcomplex (fatWedge pt)

end FatWedge

end StableAdams.ConnectiveComplexKTheory.Principalization
