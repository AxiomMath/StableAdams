module

public import StableAdams.AlgebraicTopology.ModelCategory.KanQuillen.RiouWeakEquivalence
import StableAdams.AlgebraicTopology.SimplicialSet.Realization.SingularSet.MilnorUnit
import StableAdams.AlgebraicTopology.SimplicialSet.Realization.SingularSet.AdjunctionModels
import StableAdams.AlgebraicTopology.SimplicialSet.KanComplex.HomotopyGroup.BasepointBijective
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Riou's `W` agrees with the selected weak equivalences on Kan complexes
-/

open CategoryTheory Simplicial

universe u

namespace StableAdams.GammaSpaceHomotopyTheory.SimplicialModelFunctionComplex

open SSet

/-- For maps of Kan complexes, Riou's `W` is the homotopy-set test `KanW`. -/
theorem riouW_iff_kanW {X Y : SSet.{u}} [KanComplex X] [KanComplex Y] (f : X ⟶ Y) :
    Models.Riou.W f ↔ KanW f := by
  rw [Models.Riou.W_iff', KanW]
  refine and_congr Iff.rfl (forall_congr' fun n => forall_congr' fun x => ?_)
  exact Models.Riou.bijective_riou_iff_kanCx _ _ _ _ _

/-- The baseline unit of a Kan complex satisfies Riou's `W`. -/
theorem riouW_unit (X : SSet.{u}) [KanComplex X] : Models.Riou.W (sSetTopAdj.unit.app X) :=
  (riouW_iff_kanW _).2 (KanQuillen.kanW_unit X)

/-- **Kan predicate comparison.** For a map of Kan complexes, Riou's `W` holds iff the map is a
weak equivalence of the selected Kan–Quillen model (its realization is a weak homotopy
equivalence). -/
theorem riouW_iff_isWeakEquivalence {K L : SSet.{u}} [KanComplex K] [KanComplex L] (f : K ⟶ L) :
    Models.Riou.W f ↔ SSetW.IsWeakEquivalence f := by
  have hnat : f ≫ sSetTopAdj.unit.app L = sSetTopAdj.unit.app K ≫
      TopCat.toSSet.map (SSet.toTop.map f) := by
    have := sSetTopAdj.unit.naturality f
    simp only [Functor.id_map, Functor.comp_map] at this
    exact this
  rw [← Models.Riou.W.postcomp_iff f _ (riouW_unit L), hnat,
    Models.Riou.W.precomp_iff _ _ (riouW_unit K), riouW_iff_kanW, kanW_sing_iff]
  rfl

/-- The legacy predicate agrees with the selected weak equivalences on all maps. -/
theorem legacyWSSet_iff_isWeakEquivalence {K L : SSet.{u}} (f : K ⟶ L) :
    Models.CoordinateSimplex.WSSet f ↔ SSetW.IsWeakEquivalence f := by
  rw [Models.CoordinateSimplex.WSSet_iff, Models.CoordinateSimplex.WTop_iff_isWeakHomotopyEquivalence]
  unfold SSetW.IsWeakEquivalence
  let eK := TopCat.homeoOfIso (Models.theta.app K)
  let eL := TopCat.homeoOfIso (Models.theta.app L)
  have hnat : (eL : C(_, _)).comp (Models.CoordinateSimplex.realization.map f).hom =
      (SSet.toTop.map f).hom.comp (eK : C(_, _)) :=
    congrArg TopCat.Hom.hom (Models.theta.hom.naturality f)
  constructor
  · intro h
    have h' := ((IsWeakHomotopyEquivalence.of_homeomorph eL).comp h).comp
      (IsWeakHomotopyEquivalence.of_homeomorph eK.symm)
    rw [hnat] at h'
    have e : ((SSet.toTop.map f).hom.comp (eK : C(_, _))).comp
        (eK.symm : C(SSet.toTop.obj K, Models.CoordinateSimplex.realization.obj K)) =
        (SSet.toTop.map f).hom := by
      ext x
      simp
    rwa [e] at h'
  · intro h
    refine IsWeakHomotopyEquivalence.of_comp_left (IsWeakHomotopyEquivalence.of_homeomorph eL) ?_
    rw [hnat]
    exact h.comp (IsWeakHomotopyEquivalence.of_homeomorph eK)

end StableAdams.GammaSpaceHomotopyTheory.SimplicialModelFunctionComplex
