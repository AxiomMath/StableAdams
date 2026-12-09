module

public import StableAdams.AlgebraicTopology.SimplicialSet.Realization.SingularSet.SingularFunctorModels
public import Mathlib.Combinatorics.Quiver.ReflQuiver
public import Mathlib.Order.CompletePartialOrder
import Mathlib.Tactic.Lemma
import StableAdams.AlgebraicTopology.SimplicialSet.Realization.SerreFibration.KanFibration
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The legacy topological fibration predicate and its inputs

Adapted from the fibrations of J. Riou's topological model
structure (`topcat-model-category` `6c0c356`:
`TopCat.modelCategory.J` and `packageTopCat`, whose fibrations are `J'.rlp`): a map of spaces is a fibration when it has the right
lifting property with respect to the realized horn inclusions `L_o(Λ[n+1, i] ⟶ Δ[n+1])`.
Simplicial fibrations are Mathlib's `SSet.modelCategoryQuillen` fibrations (`J.rlp`).

* `fibration_toSSet_map_iff`: `Fibration (R_o g) ↔ TopFibration g`;
* `topFibration_realization_map`: for a Kan fibration `p`, `L_o p` is a fibration
  (via theorem `StableAdams.GammaSpaceHomotopyTheory.Serre.fibration_toSSet_toTop`).
-/

open CategoryTheory HomotopicalAlgebra MorphismProperty

universe u

namespace StableAdams.GammaSpaceHomotopyTheory.Models.CoordinateSimplex

open SSet.modelCategoryQuillen

/-- Adapted from `TopCat.modelCategory.J` (Riou `6c0c356`): the realized horn inclusions. -/
def J : MorphismProperty TopCat.{u} :=
  ⨆ n, ofHoms (fun i ↦ realization.map (SSet.horn.{u} (n + 1) i).ι)

/-- The fibrations of Riou's topological model structure (`fibrations := J.rlp`). -/
def TopFibration {E B : TopCat.{u}} (p : E ⟶ B) : Prop := J.rlp p

/-- Adapted from `TopCat.modelCategory.rlp_J_iff` (Riou `6c0c356`). -/
lemma rlp_J_iff {E B : TopCat.{u}} (p : E ⟶ B) :
    J.rlp p ↔ SSet.modelCategoryQuillen.J.rlp (toSSet.map p) := by
  constructor
  · intro hp _ _ _ h
    rw [← sSetTopAdj.hasLiftingProperty_iff]
    apply hp
    simp only [SSet.modelCategoryQuillen.J, J, iSup_iff] at h ⊢
    obtain ⟨n, ⟨i⟩⟩ := h
    exact ⟨n, ⟨i⟩⟩
  · intro hp _ _ _ h
    simp only [J, iSup_iff] at h
    obtain ⟨n, ⟨i⟩⟩ := h
    rw [sSetTopAdj.hasLiftingProperty_iff]
    apply hp
    simp only [SSet.modelCategoryQuillen.J, iSup_iff]
    exact ⟨n, ⟨i⟩⟩

/-- **`Fibration (R_o g) ↔ Fibration g`** for the source's installed predicates. -/
theorem fibration_toSSet_map_iff {E B : TopCat.{u}} (g : E ⟶ B) :
    Fibration (toSSet.map g) ↔ TopFibration g := by
  rw [HomotopicalAlgebra.fibration_iff, fibrations_eq, TopFibration, rlp_J_iff]

/-- **`L_o(p)` is a fibration for every Kan fibration `p`.** -/
theorem topFibration_realization_map {E B : SSet.{u}} (p : E ⟶ B) [Fibration p] :
    TopFibration (realization.map p) := by
  have e : CategoryTheory.Arrow.mk (toSSet.map (realization.map p)) ≅
      CategoryTheory.Arrow.mk (TopCat.toSSet.map (SSet.toTop.map p)) :=
    CategoryTheory.Arrow.isoOfNatIso (NatIso.hcomp realizationIsoBaseline toSSetIsoBaseline)
      (CategoryTheory.Arrow.mk p)
  rw [← fibration_toSSet_map_iff, HomotopicalAlgebra.fibration_iff,
    (fibrations SSet.{u}).arrow_mk_iso_iff e, ← HomotopicalAlgebra.fibration_iff]
  exact Serre.fibration_toSSet_toTop p

end StableAdams.GammaSpaceHomotopyTheory.Models.CoordinateSimplex
