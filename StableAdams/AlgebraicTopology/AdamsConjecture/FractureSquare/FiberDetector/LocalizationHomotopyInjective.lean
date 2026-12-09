module

public import StableAdams.AlgebraicTopology.AdamsConjecture.FractureSquare.FiberDetector.LocalizationRationalFiber
public import StableAdams.AlgebraicTopology.SimplicialSet.Realization.SingularSet.MilnorFiber
import StableAdams.AlgebraicTopology.SimplicialSet.Realization.SingularCounit.CWTriad
import StableAdams.Topology.Homotopy.WeakHomotopyEquivalence.TwoOutOfThree
import StableAdams.AlgebraicTopology.FractureSquare.RationalProjection.HomotopyGroupInjective
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory Simplicial StableAdams.GammaSpaceHomotopyTheory StableAdams.ArithmeticFractureSquare StableAdams.ConnectiveComplexKTheory.GammaSpaceRigidSections
open StableAdams.ArithmeticFractureSquare.ModP StableAdams.ArithmeticFractureSquare.BKCompleteness StableAdams.ArithmeticFractureSquare.SimplicialModel
open StableAdams.ArithmeticFractureSquare.RigidReedyU StableAdams.ArithmeticFractureSquare.RigidReedyU.PLoc

noncomputable section
universe u
namespace StableAdams.RankOneFiberDegree

private theorem realizedSingularMap_pi_injective {X Y : TopCat.{u}} (f : X ⟶ Y)
    (k : ℕ) (z : SSet.toTop.obj (TopCat.toSSet.obj X))
    (h : Function.Injective (StableAdams.CubicalRelativeHomotopy.HomotopyGroup.map (N := Fin k) f.hom
      (x := (sSetTopAdj.counit.app X).hom z) rfl)) :
    Function.Injective (StableAdams.CubicalRelativeHomotopy.HomotopyGroup.map (N := Fin k)
      (SSet.toTop.map (TopCat.toSSet.map f)).hom (x := z) rfl) := by
  let g := (SSet.toTop.map (TopCat.toSSet.map f)).hom
  let c := (sSetTopAdj.counit.app X).hom
  let d := (sSetTopAdj.counit.app Y).hom
  have sq : d.comp g = f.hom.comp c := congrArg TopCat.Hom.hom (sSetTopAdj.counit.naturality f)
  have hp : d (g z) = f.hom (c z) := DFunLike.congr_fun sq z
  have comm (v : HomotopyGroup (Fin k) _ z) :
      StableAdams.CubicalRelativeHomotopy.HomotopyGroup.map d hp (StableAdams.CubicalRelativeHomotopy.HomotopyGroup.map g rfl v) =
      StableAdams.CubicalRelativeHomotopy.HomotopyGroup.map f.hom rfl (StableAdams.CubicalRelativeHomotopy.HomotopyGroup.map c rfl v) := by
    rw [StableAdams.CubicalRelativeHomotopy.HomotopyGroup.map_comp_apply, StableAdams.CubicalRelativeHomotopy.HomotopyGroup.map_comp_apply]
    apply StableAdams.CubicalRelativeHomotopy.HomotopyGroup.map_congr sq
  intro v w hv
  apply ((SingularCounitTriad.isCubicalWeakEquivalence_counit X).2.2 k z).injective
  exact h ((comm v).symm.trans ((congrArg (StableAdams.CubicalRelativeHomotopy.HomotopyGroup.map d hp) hv).trans (comm w)))

theorem realizedPLRationalProjection_pi_injective_at (p : ℕ) [Fact p.Prime]
    (G : RigSObj.{u}) (n : ℕ) (J : Vec n) (S : RS n)
    (x : (SR.obj ((G.X.sec n J).obj S)) _⦋0⦌)
    (h0 : Subsingleton (SR.obj ((G.X.sec n J).obj S)).π₀)
    (h1 : ∀ y, Subsingleton (KanCx.π (SR.obj ((G.X.sec n J).obj S)) 1 y))
    (hfg : ∀ i, FGπ (SR.obj ((G.X.sec n J).obj S)) x i) (k : ℕ)
    (htf : ∀ s : ℤ, s ≠ 0 → ∀ v : Additive (HomotopyGroup (Fin (k + 2))
      (SSet.toTop.obj (SR.obj ((G.X.sec n J).obj S))) (realPt _ x)), s • v = 0 → v = 0)
    (z : SSet.toTop.obj (((componentwisePLocalization p G).X.sec n J).obj S)) :
    Function.Injective (StableAdams.CubicalRelativeHomotopy.HomotopyGroup.map (N := Fin (k+2))
      (realizedPLRationalProjection p G n J S).hom (x := z) rfl) := by
  let K := SR.obj ((G.X.sec n J).obj S)
  let π := pURationalSourceProjection p K
  let c := (sSetTopAdj.counit.app (TopCat.of (PUp p K))).hom
  let _ := simplyConnected_PU p K x h0 h1 hfg
  let path := PathConnectedSpace.somePath ((thetaPU p K).hom (realPt K x)) (c z)
  have h := pURationalSourceProjection_pi_injective p K x h0 h1 hfg k htf
  apply realizedSingularMap_pi_injective (TopCat.ofHom π)
  change Function.Injective (homotopyGroupMap (Fin (k+2)) π (c z))
  have hcomp : Function.Injective (homotopyGroupMap (Fin (k+2)) π (c z) ∘
      changeBasePt (k+2) path) := by
    rw [homotopyGroupMap_comp_changeBasePt]
    exact (bijective_changeBasePt _ _).injective.comp h
  intro v w hv
  obtain ⟨a, rfl⟩ := (bijective_changeBasePt _ path).surjective v
  obtain ⟨b, rfl⟩ := (bijective_changeBasePt _ path).surjective w
  exact congrArg _ (hcomp hv)

end StableAdams.RankOneFiberDegree
