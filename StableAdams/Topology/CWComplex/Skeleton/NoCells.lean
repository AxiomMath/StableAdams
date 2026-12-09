module

public import StableAdams.Topology.CWComplex.Skeleton.QuotientWedge
public import StableAdams.Topology.Homotopy.WeakHomotopyEquivalence.ProductCoproduct
public import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Skeleton steps with no cells

A dimension step with an empty family of cells (e.g. every odd step of a CW complex with only even cells) has trivial
cofiber.

* **`quot_eq_pt`**: if `A = T` (every point lies in `A`), the ordinary quotient `T/A` is the single collapsed point;
  **`quotUnitHomeo : T/A ≃ₜ PUnit`**;
* **`sQToZ`**, **`sQToZ_weak`**: `Sing (T/A) ⟶ ∗` is a weak equivalence (both are terminal);
* **`catAttach_base_surjective`**: an attachment of an empty family adds nothing.
-/

open CategoryTheory Limits MonoidalCategory Simplicial Topology Set HomotopicalAlgebra
open StableAdams.ArithmeticFractureSquare.NDR StableAdams.ArithmeticFractureSquare.CWHEP StableAdams.ArithmeticFractureSquare.CWCat StableAdams.SimplicialSpaceRealization StableAdams.ArithmeticFractureSquare.StrictFibreGluing
open StableAdams.RetractiveCofiber.RetractiveSpanBar StableAdams.RetractiveCofiber.OrdinarySpanFibre
open StableAdams.AlgebraicPermutativeCategories.SimplicialSymmetricSpectra
open scoped ZeroObject

attribute [-instance] CategoryTheory.catToReflQuiver

noncomputable section

namespace StableAdams.ConnectiveComplexKTheory.CWTransport

section General

variable (T : TopCat.{0}) (A : Set T) (p : T) (hp : p ∈ A) (hA : ∀ t, t ∈ A)

include hA in
theorem quot_eq_pt (x : quot T A) : x = quotPt T A := by
  induction x using Pushout.ind with
  | hB b => exact quotMap_mem T A b (hA b)
  | hX _ => rfl

include hA in
/-- `T/A ≃ₜ ∗` when `A = T`. -/
def quotUnitHomeo : quot T A ≃ₜ PUnit.{1} where
  toFun _ := PUnit.unit
  invFun _ := quotPt T A
  left_inv x := (quot_eq_pt T A hA x).symm
  right_inv _ := rfl
  continuous_toFun := continuous_const
  continuous_invFun := continuous_const

include hA in
theorem isTerminal_singQuot : Nonempty (IsTerminal (TopCat.toSSet.obj (quot T A))) :=
  ⟨IsTerminal.isTerminalObj TopCat.toSSet _
    (TopCat.isTerminalPUnit.ofIso (TopCat.isoOfHomeo (quotUnitHomeo T A hA)).symm)⟩

/-- `Sing (T/A) ⟶ ∗`. -/
def sQToZ : sQ T A ⟶ zP :=
  Under.homMk (SSet.stdSimplex.isTerminalObj₀.from _) (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _)

include hA in
theorem sQToZ_isIso : IsIso (sQToZ T A).right := by
  obtain ⟨h⟩ := isTerminal_singQuot T A hA
  exact ⟨⟨h.from _, h.hom_ext _ _, SSet.stdSimplex.isTerminalObj₀.hom_ext _ _⟩⟩

include hA in
theorem sQToZ_weak : StableAdams.GammaSpaceHomotopyTheory.SSetW.IsWeakEquivalence (sQToZ T A).right := by
  have := sQToZ_isIso T A hA
  unfold StableAdams.GammaSpaceHomotopyTheory.SSetW.IsWeakEquivalence
  exact StableAdams.SimplicialSpaceRealization.isWeak_of_homeomorph (TopCat.homeoOfIso (SSet.toTop.mapIso (asIso (sQToZ T A).right)))

end General

section Empty

theorem catAttach_base_surjective {ι : Type} [IsEmpty ι] {A B : ι → TopCat.{0}} {j : ∀ i, A i ⟶ B i}
    {X : Type} [TopologicalSpace X] (hj : ∀ i, IsEmbedding (j i)) (a : ∀ i, C(A i, X)) :
    ∀ y, y ∈ attBase hj a := by
  intro y
  rcases Pushout.cases y with ⟨x, rfl⟩ | ⟨b, -, -⟩
  · exact ⟨x, rfl⟩
  · exact isEmptyElim b.1

variable (m : ℕ) {P Q : TopCat.{0}} {φ : P ⟶ Q} (x₀ : P)

end Empty

end StableAdams.ConnectiveComplexKTheory.CWTransport
