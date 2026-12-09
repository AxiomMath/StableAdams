module

public import StableAdams.AlgebraicTopology.AdamsConjecture.AnalyticSphere.ActionBarEdgeRealization
import all StableAdams.AlgebraicTopology.AdamsConjecture.AnalyticSphere.ActionBarSharp
public import StableAdams.Topology.Homotopy.SerreFibration.SingularSet.KanFibration
public import StableAdams.AlgebraicTopology.LocalCoefficient.SerreFibration.Monodromy
public import StableAdams.AlgebraicTopology.ModelCategory.KanQuillen.ModelStructure
public import StableAdams.AlgebraicTopology.AdamsConjecture.RankOne.NormalizerBar.BaseVertex
public import StableAdams.AlgebraicTopology.AdamsConjecture.FractureSquare.RationalFiber.RealizedFiberInclusion
import StableAdams.AlgebraicTopology.AdamsConjecture.GeneratorDegree.RankOneFiber.FullSupportSection
import StableAdams.AlgebraicTopology.Completion.ModP.EilenbergMacLane.Torsion
import StableAdams.AlgebraicTopology.SingularHomology.HomotopyFiber.ConstantPathInclusion.HomotopyCartesian
import StableAdams.AlgebraicTopology.SingularHomology.HomotopyFiber.Monodromy.Track

@[expose] public section

/-!
# Monodromy of the specified analytic normalizer edge

The two vertices of the label edge are the actual bar vertex. The
monodromy of this loop sends the inserted fibre class to the class
obtained by the right action of the label.
-/

open CategoryTheory Simplicial HomotopicalAlgebra StableAdams.GammaSpaceHomotopyTheory StableAdams.ArithmeticFractureSquare
open StableAdams.ArithmeticFractureSquare.PointNerve StableAdams.ArithmeticFractureSquare.ClassicalAdams.RankOneFull StableAdams.AlgebraicPermutativeCategories
open StableAdams.GammaSpaceHomotopyTheory.RealizationPiZero StableAdams.GammaSpaceHomotopyTheory.Spectrum
open StableAdams.ArithmeticFractureSquare.Serre StableAdams.ArithmeticFractureSquare.SerreSingularTransport StableAdams.ArithmeticFractureSquare.SimplicialModel
open StableAdams.ArithmeticFractureSquare.RigidReedyU.AbsFib
open scoped unitInterval

noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace StableAdams.RankOneFiberDegree

attribute [local instance] StableAdams.GammaSpaceHomotopyTheory.KanQuillen.modelCategory

variable {X : SimplexCategoryᵒᵖ ⥤ TopCat.{0}} {H : Type}
  [TopologicalSpace H] [Group H] [IsTopologicalGroup H]

private theorem labelEdge_vertex (g : H) (i : Fin 2) (t : I)
    (ht : intervalHomeo t = simplex
      ((CircleQuotient.vertex.{0} i).app _ (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋0⦌)))
      (default : stdSimplex ℝ (Fin 1))) :
    realizedAnalyticActionBarLabelEdge g t = vertex (analyticBarUnitVertex H) := by
  change SSet.toTop.map (analyticActionBarLabelEdge g) (intervalHomeo t) = _
  rw [ht, simplex_naturality]
  have : Subsingleton ((diagSing (topDiag (trivTopAct H))) _⦋0⦌) := analyticBarZero_subsingleton H
  let u := (analyticActionBarLabelEdge g).app _ ((CircleQuotient.vertex.{0} i).app _
    (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋0⦌)))
  change simplex u default = vertex (analyticBarUnitVertex H)
  have hu : u = analyticBarUnitVertex H := Subsingleton.elim _ _
  rw [hu]
  exact (TopCat.toSSetObj₀Equiv_eq_toSSetObjEquivSet _ _).symm

theorem realizedAnalyticActionBarLabelEdge_zero (g : H) :
    realizedAnalyticActionBarLabelEdge g 0 = vertex (analyticBarUnitVertex H) :=
  labelEdge_vertex g 1 0 intervalHomeo_zero

theorem realizedAnalyticActionBarLabelEdge_one (g : H) :
    realizedAnalyticActionBarLabelEdge g 1 = vertex (analyticBarUnitVertex H) :=
  labelEdge_vertex g 0 1 intervalHomeo_one

open private analyticSphereBarIncl_comm barVertexMap from StableAdams.AlgebraicTopology.AdamsConjecture.AnalyticSphere.ActionBarSharp

private theorem actionBarInclusion_const (A : TopSimpAct X H) :
    diagSingMap (fibIncl A) ≫ diagSingMap (forgetCoord A).topDiagHom =
      SSet.const (analyticBarUnitVertex H) := by
  simpa only [barVertexMap, SSet.comp_const] using analyticSphereBarIncl_comm A

/-- Insert the object coordinate into the actual path fibre over the
identity-labelled vertex of the analytic bar. -/
def analyticActionBarFibreInclusion (A : TopSimpAct X H) :=
  realizedConstFibreInclusion (diagSingMap (fibIncl A)) (diagSingMap (forgetCoord A).topDiagHom)
    (analyticBarUnitVertex H) (actionBarInclusion_const A)

/-- The marked analytic insertion identifies the whole homotopy fibre. -/
theorem analyticActionBarFibreInclusion_weak (A : TopSimpAct X H) :
    IsCubicalWeakEquivalence (analyticActionBarFibreInclusion A) :=
  realizedConstFibreInclusion_weak_of_homotopyCartesian _ _ _ _
    (analyticSphereBarIncl_homotopyCartesian A)

/-- The path corresponding to the label acts on the inserted fibre by
the literal right action. -/
theorem analyticActionBarLabelEdge_monodromy (R : Type) [CommRing R] (n : ℕ)
    (A : TopSimpAct X H) (g : H) :
    let p := (SSet.toTop.map (diagSingMap (forgetCoord A).topDiagHom)).hom
    let q := TopCat.ofHom (endpointMap p)
    let : Fibration (TopCat.toSSet.map q) := isKanFibration_toSSet_map q (isSerreFibration_endpointMap p)
    let j := nH R n (TopCat.toSSet.map (TopCat.ofHom (analyticActionBarFibreInclusion A)))
    j ≫ (monodromy' R n q (realizedAnalyticActionBarLabelEdge g)
      (realizedAnalyticActionBarLabelEdge_zero g) (realizedAnalyticActionBarLabelEdge_one g)).hom =
      nH R n (TopCat.toSSet.map (SSet.toTop.map (diagSingMap (analyticActionBarAct A g)))) ≫ j := by
  let p := (SSet.toTop.map (diagSingMap (forgetCoord A).topDiagHom)).hom
  let b := vertex (analyticBarUnitVertex H)
  let β := realizedAnalyticActionBarLabelEdge g
  let T := realizedAnalyticActionBarEdgeCylinder A g
  let h := realizedAnalyticActionBarEdgeCylinder_proj A g
  let h₀ := realizedAnalyticActionBarLabelEdge_zero g
  let h₁ := realizedAnalyticActionBarLabelEdge_one g
  let a := (SSet.toTop.map (diagSingMap (analyticActionBarAct A g))).hom
  let j := analyticActionBarFibreInclusion A
  have he₀ : homotopyFibreTrackEndAt p β T h 0 b h₀ = j := by
    apply ContinuousMap.ext
    intro x
    apply Subtype.ext
    dsimp only [j, T]
    unfold homotopyFibreTrackEndAt analyticActionBarFibreInclusion realizedConstFibreInclusion
    simp only [cmp₀, realizedAnalyticActionBarEdgeCylinder_zero]
    rfl
  have he₁ : homotopyFibreTrackEndAt p β T h 1 b h₁ = j.comp a := by
    apply ContinuousMap.ext
    intro x
    apply Subtype.ext
    dsimp only [j, T, a]
    unfold homotopyFibreTrackEndAt analyticActionBarFibreInclusion realizedConstFibreInclusion
    simp only [cmp₀, realizedAnalyticActionBarEdgeCylinder_one, dsm_comp, Functor.map_comp]
    rfl
  have hm := homotopyFibreTrack_monodromy_at p β T h R n b b h₀ h₁
  dsimp only at hm
  rw [he₀, he₁, TopCat.ofHom_comp, TopCat.toSSet.map_comp, nH_comp] at hm
  exact hm

end StableAdams.RankOneFiberDegree
