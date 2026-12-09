module

public import StableAdams.AlgebraicTopology.AdamsConjecture.FractureSquare.RationalFiber.FiberInclusion
public import StableAdams.AlgebraicTopology.AdamsConjecture.FractureSquare.RationalFiber.RealizedFiberInclusion
import StableAdams.AlgebraicTopology.FractureSquare.FracturePullback.Zigzag
import StableAdams.AlgebraicTopology.AdamsConjecture.FractureSquare.SectionedFibration.FiberType.Localization
import StableAdams.AlgebraicTopology.SimplicialSet.Realization.SingularCounit.CWTriad
import StableAdams.AlgebraicTopology.SingularHomology.HomotopyFiber.ConstantPathInclusion.WeakEquivalence
import StableAdams.AlgebraicTopology.AdamsConjecture.FractureSquare.RationalFiber.UnitCounit
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory Simplicial StableAdams.ArithmeticFractureSquare StableAdams.ArithmeticFractureSquare.Serre StableAdams.ArithmeticFractureSquare.PathModels
open StableAdams.ArithmeticFractureSquare.RigidReedyU.AbsFib StableAdams.ArithmeticFractureSquare.RigidReedyU.PlTop
open StableAdams.ArithmeticFractureSquare.BKCompleteness StableAdams.ArithmeticFractureSquare.ModP
open StableAdams.GammaSpaceHomotopyTheory.RealizationPiZero

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
universe u

namespace StableAdams.RankOneFiberDegree

theorem rationalSourceFibreInclusion_weak_of_kan
    {F E B : SSet.{u}} [SSet.KanComplex F] [SSet.KanComplex E] [SSet.KanComplex B]
    [SimplyConnectedSpace (SSet.toTop.obj F)]
    [SimplyConnectedSpace (SSet.toTop.obj E)]
    [SimplyConnectedSpace (SSet.toTop.obj B)]
    (j : F ⟶ E) (p : E ⟶ B) (x : F _⦋0⦌) (b : B _⦋0⦌)
    (hz : j ≫ p = SSet.const b)
    (hw : IsCubicalWeakEquivalence (realizedConstFibreInclusion j p b hz)) :
    IsCubicalWeakEquivalence (rationalSourceFibreInclusion j p b hz) := by
  have hF := pi01_of_sc F
  have hE := pi01_of_sc E
  have hB := pi01_of_sc B
  have hweak : ∀ (c : SSet.toTop.obj B)
      (hc : ∀ z, SSet.toTop.map p (SSet.toTop.map j z) = c), c = vertex b →
      IsCubicalWeakEquivalence
        (cmp₀ (SSet.toTop.map j).hom (SSet.toTop.map p).hom c hc) := by
    intro c hc he
    subst c
    exact hw
  have hrat := rationalCompletion_fibre_const j p x b hz
    hF.1 hF.2 hE.1 hE.2 hB.1 hB.2
    (hweak _ _ (realPt_eq_unit B b))
  have hj :
      (sSetTopAdj.counit.app (rationalRealization.obj E)).hom.comp
          (rationalSourceRealization.map j).hom =
        (rationalRealization.map j).hom.comp
          (sSetTopAdj.counit.app (rationalRealization.obj F)).hom :=
    congrArg TopCat.Hom.hom (sSetTopAdj.counit.naturality (rationalRealization.map j))
  have hp :
      (rationalRealization.map p).hom.comp
          (sSetTopAdj.counit.app (rationalRealization.obj E)).hom =
        (sSetTopAdj.counit.app (rationalRealization.obj B)).hom.comp
          (rationalSourceRealization.map p).hom :=
    congrArg TopCat.Hom.hom
      (sSetTopAdj.counit.naturality (rationalRealization.map p)).symm
  have hb : (sSetTopAdj.counit.app (rationalRealization.obj B))
      (rationalSourcePoint B b) = aU B (realPt B b) := by
    have h := congrArg (fun f ↦ f (vertex b)) (rationalSourceUnit_counit B)
    change (sSetTopAdj.counit.app (rationalRealization.obj B))
      (rationalSourceUnit B (vertex b)) = aU B (vertex b) at h
    rw [rationalSourceUnit_vertex] at h
    simpa only [realPt_eq_unit, vertex] using h
  exact (constantFibreInclusion_weak_iff
    (rationalSourceRealization.map j).hom (rationalSourceRealization.map p).hom
    (rationalRealization.map j).hom (rationalRealization.map p).hom
    (sSetTopAdj.counit.app (rationalRealization.obj F)).hom
    (sSetTopAdj.counit.app (rationalRealization.obj E)).hom
    (sSetTopAdj.counit.app (rationalRealization.obj B)).hom
    (rationalSourcePoint B b) (aU B (realPt B b))
    (rationalSource_zero_of_const j p b hz)
    (rationalCompletion_zero_of_const j p b hz).2 hj hp hb
    (SingularCounitTriad.isCubicalWeakEquivalence_counit _)
    (SingularCounitTriad.isCubicalWeakEquivalence_counit _)
    (SingularCounitTriad.isCubicalWeakEquivalence_counit _)).mpr hrat

end StableAdams.RankOneFiberDegree
