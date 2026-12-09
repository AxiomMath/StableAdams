module

public import StableAdams.AlgebraicTopology.Completion.Rational.UniqueDivisibility
import Mathlib.Tactic.Lemma
import StableAdams.AlgebraicTopology.SimplicialModule.MappingSpace.BoundaryExtension
import StableAdams.AlgebraicTopology.SimplicialSet.KanComplex.Contractible
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Connectivity of `Tot` from the normalized pieces

For a linear cosimplicial simplicial set `Z` (`L : LinearStructure R Z`, any ring `R`):

* `tot0Iso L : Tot_0 Z ≅ U (M 0)`;
* `subsingleton_π₀_of_lift`: a simplicial set whose map to the point lifts against
  `∂Δ[1] ⟶ Δ[1]` has at most one component;
* **`subsingleton_π₀_tot`**: if `H_0(M 0) = 0` and `H_j(N^{s+1}) = 0` for all `j ≤ s + 1`, then
  `Tot Z` has at most one component (`Tot ⟶ Tot_0` lifts against `∂Δ[1]` by the tower, and
  `Tot_0 = U (M 0)` is connected).
-/

open CategoryTheory Limits Opposite Simplicial MonoidalCategory CartesianMonoidalCategory

universe u

noncomputable section

namespace StableAdams.ArithmeticFractureSquare.BKCompleteness.Principal

open StableAdams.ArithmeticFractureSquare.Totalization StableAdams.ArithmeticFractureSquare.Reedy StableAdams.ArithmeticFractureSquare.SimplicialModel
  StableAdams.ArithmeticFractureSquare.BKCompleteness.Normalized StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.KanQuillen StableAdams.GammaSpaceHomotopyTheory.KanQuillen.Milnor
  StableAdams.ArithmeticFractureSquare.BKCompleteness SSet

variable {R : Type u} [Ring R] {Z : CosimplicialObject SSet.{u}} (L : LinearStructure R Z)

/-- `Tot_0 Z ≅ Z^0 ≅ U M^0`. -/
def tot0Iso : (TotS 0).obj Z ≅ SimplicialModel.U (L.M 0) :=
  asIso (totStageTop Z 0) ≪≫ mapSZeroIso _ ≪≫ (L.e 0).symm

/-- **One component from lifting against `∂Δ[1]`.** -/
lemma subsingleton_π₀_of_lift {G : SSet.{u}}
    (hp : HasLiftingProperty (∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex).ι (terminal.from G)) :
    Subsingleton G.π₀ where
  allEq a b := by
    obtain ⟨x₀, rfl⟩ := π₀.mk_surjective a
    obtain ⟨x₁, rfl⟩ := π₀.mk_surjective b
    obtain ⟨φ, h₁, h₀⟩ := boundary₁_exists_desc x₀ x₁
    have sq : CommSq φ (∂Δ[1]).ι (terminal.from G) (terminal.from _) :=
      ⟨terminal.hom_ext _ _⟩
    have e := Edge.mk' (yonedaEquiv sq.lift)
    rw [← yonedaEquiv_δ_comp, ← yonedaEquiv_δ_comp, ← boundary.ι_ι_assoc, ← boundary.ι_ι_assoc,
      sq.fac_left, h₁, h₀] at e
    rw [yonedaEquiv_const, yonedaEquiv_const] at e
    exact π₀.sound e

/-- **`Tot Z` has one component** once `H_0(M 0) = 0` and `H_j(N^{s+1}) = 0` for `j ≤ s + 1`. -/
theorem subsingleton_π₀_tot (h0 : Subsingleton ((moore (L.M 0)).homology 0))
    (hN : ∀ s j, j ≤ s + 1 → Subsingleton ((moore (normS L s)).homology j)) :
    Subsingleton (Tot.obj Z).π₀ := by
  have hT : HasLiftingProperty (∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex).ι ((totToTotS 0).app Z) :=
    hasLiftingProperty_totToTotS_of_tower Z _ 0 fun j =>
      hasLiftingProperty_totSSucc_of_homology L (0 + j) 1 fun i hi => hN _ _ (by omega)
  have hU : HasLiftingProperty (∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex).ι
      (terminal.from (SimplicialModel.U (L.M 0))) :=
    hasLiftingProperty_boundary_U 1 fun m hm => by
      obtain rfl : m = 0 := by omega
      exact h0
  have hI : HasLiftingProperty (∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex).ι (tot0Iso L).hom :=
    inferInstance
  have hc : terminal.from (Tot.obj Z) =
      (totToTotS 0).app Z ≫ (tot0Iso L).hom ≫ terminal.from (SimplicialModel.U (L.M 0)) :=
    terminal.hom_ext _ _
  refine subsingleton_π₀_of_lift ?_
  rw [hc]
  infer_instance

end StableAdams.ArithmeticFractureSquare.BKCompleteness.Principal
