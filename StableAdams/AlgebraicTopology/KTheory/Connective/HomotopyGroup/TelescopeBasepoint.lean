module

public import StableAdams.AlgebraicTopology.KTheory.Connective.HomotopyGroup.Pi2Telescope
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The telescope basepoint is the telescope point of the rank-zero framed object

* `subsingleton_realStd0`, `realBase_eq_vertex`: the realized basepoint of a pointed simplicial set is the realized
  vertex of its base `0`-simplex (`RealizationPiZero.vertex_naturality`);
* `counit_vertex`: the realization counit sends the vertex of the constant singular `0`-simplex at `a` to `a`
  (right triangle identity of `sSetTopAdj`);
* **`telTopBase_eq`**: `telTopBase = telPt frBase` (`frTelMap_base`).
-/

noncomputable section

open CategoryTheory Opposite Simplicial StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.RealizationPiZero StableAdams.ConnectiveComplexKTheory StableAdams.ConnectiveComplexKTheory.KGeom
  StableAdams.ConnectiveComplexKTheory.KGeom.Virtual.SInv StableAdams.SectionedFibrationClassification

namespace StableAdams.ArithmeticFractureSquare.ClassicalAdams.Stable

instance subsingleton_std0 : Subsingleton (stdSimplex ℝ (Fin 1)) :=
  ⟨fun a b => by
    ext i
    fin_cases i
    have ha := a.2.2; have hb := b.2.2
    simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton] at ha hb
    simp [ha, hb]⟩

instance subsingleton_realStd0 : Subsingleton (SSet.toTop.obj (Δ[0] : SSet.{0})) :=
  (RealizationPiZero.stdSimplexHomeo 0).symm.injective.subsingleton

/-- The unique vertex of `Δ[0]`. -/
def x0 : (Δ[0] : SSet.{0}) _⦋0⦌ := SSet.yonedaEquiv (𝟙 _)

theorem realBase_eq_vertex (X : PtSSet.{0}) :
    PtSSet.realBase X = vertex ((PtSSet.basepoint X).app _ x0) := by
  rw [vertex_naturality]
  unfold PtSSet.realBase
  congr 1
  exact Subsingleton.elim _ _

/-- **The counit at the vertex of a constant singular `0`-simplex.** -/
theorem counit_vertex (T : TopCat.{0}) (a : T) :
    (sSetTopAdj.counit.app T).hom (vertex (TopCat.toSSetObj₀Equiv.symm a)) = a := by
  have h := ConcreteCategory.congr_hom
    (NatTrans.congr_app (sSetTopAdj.right_triangle_components T) (op ⦋0⦌)) (TopCat.toSSetObj₀Equiv.symm a)
  simp only [NatTrans.comp_app, ConcreteCategory.comp_apply, NatTrans.id_app] at h
  have h2 : TopCat.toSSetObj₀Equiv ((TopCat.toSSet.map (sSetTopAdj.counit.app T)).app (op ⦋0⦌)
      ((sSetTopAdj.unit.app (TopCat.toSSet.obj T)).app (op ⦋0⦌) (TopCat.toSSetObj₀Equiv.symm a))) = a := by
    rw [h]
    exact Equiv.apply_symm_apply _ _
  unfold vertex
  refine Eq.trans ?_ h2
  rfl

theorem frTelMap_base :
    frTelMap.app _ ((PtSSet.basepoint (GammaSpaceRigidSections.ptSing frCat frBase)).app _ x0) =
      TopCat.toSSetObj₀Equiv.symm (telPt (show FrOb from frBase)) := by
  change idSingIso.hom.app _ (telFun.singNerveMap.app _ (frCat.singBase frBase _)) = _
  rw [ContArrowFunctor.singNerveMap_base]
  rfl

/-- **The telescope basepoint is the telescope point of the rank-zero framed object.** -/
theorem telTopBase_eq : telTopBase = telPt (show FrOb from frBase) := by
  unfold telTopBase telBase
  rw [realBase_eq_vertex]
  have hv := vertex_naturality (K := frCat.singNerve) frTelMap
    ((PtSSet.basepoint (GammaSpaceRigidSections.ptSing frCat frBase)).app _ x0)
  erw [← hv, frTelMap_base]
  exact counit_vertex _ _

end StableAdams.ArithmeticFractureSquare.ClassicalAdams.Stable
