module

import all StableAdams.AlgebraicTopology.AdamsConjecture.GeneratorDegree.RankOneTorus.ZeroSectionTorusHomeomorph
import all StableAdams.AlgebraicTopology.AdamsConjecture.GeneratorDegree.RankOneTorus.SingularFiberInclusion
import all StableAdams.AlgebraicTopology.GammaSpace.MappingTorus.Realization.SimplicialTorusMap
public import StableAdams.AlgebraicTopology.AdamsConjecture.GeneratorDegree.RankOneTorus.SingularFiberInclusion
public import StableAdams.Topology.Homotopy.MappingTorus.MapWeakEquivalence
public import StableAdams.AlgebraicTopology.AdamsConjecture.GeneratorDegree.TorusToOrbits.SimplicialTorusToCylinder
public import StableAdams.AlgebraicTopology.AdamsConjecture.GeneratorDegree.TorusToOrbits.SingularUnitNaturality

@[expose] public section

open CategoryTheory StableAdams.GammaSpaceHomotopyTheory StableAdams.ArithmeticFractureSquare
open StableAdams.ArithmeticFractureSquare.ClassicalAdams.ClosedMappingTorus
open StableAdams.ArithmeticFractureSquare.ClassicalAdams.SegalInterval

noncomputable section

namespace StableAdams.PLocalStableAdamsConjecture

set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 8192
set_option maxHeartbeats 2200000
set_option quotPrecheck false

open private f b fibre from StableAdams.AlgebraicTopology.AdamsConjecture.GeneratorDegree.RankOneTorus.ZeroSectionTorusHomeomorph
open private singularReal from StableAdams.AlgebraicTopology.AdamsConjecture.GeneratorDegree.RankOneTorus.SingularFiberInclusion
open private realized_equivariance from StableAdams.AlgebraicTopology.GammaSpace.MappingTorus.Realization.SimplicialTorusMap

variable (p q : ℕ) [Fact p.Prime] [Fact q.Prime]

private abbrev singAdamsReal := realizedEnd (singularReal.map (f p q))

private abbrev fibreUnit := sSetTopAdj.unit.app (fibre p q)

private abbrev fibreCounit := sSetTopAdj.counit.app (SSet.toTop.obj (fibre p q))

private theorem fibreCounit_equivariant (x : SSet.toTop.obj (singularReal.obj (fibre p q))) :
    fibreCounit p q (singAdamsReal p q x) = b p q (fibreCounit p q x) :=
  ConcreteCategory.congr_hom (sSetTopAdj.counit.naturality (SSet.toTop.map (f p q))) x

/-- Apply the realization–singular unit fibrewise on the actual original torus. -/
def placOriginalRankOneTorusSingularize :
    C(Torus (b p q), Torus (singAdamsReal p q)) :=
  map (b p q) (singAdamsReal p q) (SSet.toTop.map (fibreUnit p q)).hom
    (realized_equivariance (f p q) (singularReal.map (f p q)) (fibreUnit p q)
      (sSetTopAdj.unit.naturality (f p q)))

/-- The actual rank-one torus counit uses the ordinary directed interval on both sides. -/
def placOriginalRankOneTorusSingularCounit :
    C(Torus (singAdamsReal p q), Torus (b p q)) :=
  map (singAdamsReal p q) (b p q) (fibreCounit p q).hom (fibreCounit_equivariant p q)

theorem placOriginalRankOneTorusSingularCounit_unit :
    (placOriginalRankOneTorusSingularCounit p q).comp (placOriginalRankOneTorusSingularize p q) =
      ContinuousMap.id (Torus (b p q)) := by
  have h (x : SSet.toTop.obj (fibre p q)) :
      fibreCounit p q (SSet.toTop.map (fibreUnit p q) x) = x :=
    ConcreteCategory.congr_hom (sSetTopAdj.left_triangle_components (fibre p q)) x
  apply continuousMap_ext (b p q)
  · intro x
    exact congrArg (vertex (b p q)) (h x)
  · intro t x
    exact congrArg (fun y => cylinder (b p q) (t, y)) (h x)

private theorem endTorus_hasCWType {K : SSet.{1}} (d : K ⟶ K) :
    CWHEP.HasCWType (Torus (realizedEnd d)) := by
  obtain ⟨Z, hZ, hT2, A, hA, ⟨e⟩⟩ := RealizationCW.hasCWType (simplicialEndPushout d)
  exact ⟨Z, hZ, hT2, A, hA, ⟨(realizedEndTorusHomeo d).toHomotopyEquiv.trans e⟩⟩

/-- The exact torus unit and torus counit give a homotopy equivalence of ordinary spaces. -/
def placOriginalRankOneTorusSingularEquiv :
    ContinuousMap.HomotopyEquiv (Torus (b p q)) (Torus (singAdamsReal p q)) := by
  let L := placOriginalRankOneTorusSingularize p q
  let R := placOriginalRankOneTorusSingularCounit p q
  let hRL := placOriginalRankOneTorusSingularCounit_unit p q
  have hR : StableAdams.GammaSpaceHomotopyTheory.IsWeakHomotopyEquivalence R :=
    isWeak_map_of_vertex _ _ _ (fibreCounit_equivariant p q)
      (KanQuillen.isWeakHomotopyEquivalence_counit (SSet.toTop.obj (fibre p q)))
  let H := CWHEP.homotopyEquiv_of_weakEquivalence_cwType
    (endTorus_hasCWType (singularReal.map (f p q))) (endTorus_hasCWType (f p q)) R
    (SingularCounitTriad.isCubicalWeakEquivalence_of_isWeakHomotopyEquivalence hR)
  let e := H.choose
  have he : e.toFun = R := H.choose_spec
  have hLeft : (e.invFun.comp R).Homotopic (ContinuousMap.id (Torus (singAdamsReal p q))) :=
    he ▸ e.left_inv
  have hL : L.Homotopic e.invFun := by
    have h := hLeft.symm.comp (ContinuousMap.Homotopic.refl L)
    rw [ContinuousMap.id_comp, ContinuousMap.comp_assoc, hRL, ContinuousMap.comp_id] at h
    exact h
  refine ⟨L, R, ?_, ?_⟩
  · rw [hRL]
  · exact (hL.comp (ContinuousMap.Homotopic.refl R)).trans hLeft

end StableAdams.PLocalStableAdamsConjecture
