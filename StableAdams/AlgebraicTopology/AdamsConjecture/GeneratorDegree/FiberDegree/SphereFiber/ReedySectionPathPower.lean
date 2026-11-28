module

public import StableAdams.Topology.Homotopy.HomotopyGroup.BasepointChange
public import StableAdams.AlgebraicTopology.GammaSpace.RigidSection.FiberHomology.ReplacedProjection
import StableAdams.AlgebraicTopology.GammaSpace.RigidSection.ReedyReplacement.UnitEquivalence
import StableAdams.Topology.Homotopy.HomotopyPullback.Localization
import StableAdams.AlgebraicTopology.ClassifyingSpace.Unitary.GLInclusionRealization
import StableAdams.AlgebraicTopology.AdamsConjecture.FractureSquare.Connectivity.SectionSimplyConnected
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory StableAdams.GammaSpaceHomotopyTheory StableAdams.ConnectiveComplexKTheory.GammaSpaceRigidSections StableAdams.ArithmeticFractureSquare StableAdams.ArithmeticFractureSquare.Serre
open StableAdams.ArithmeticFractureSquare.RigidReedyU StableAdams.ArithmeticFractureSquare.RigidReedyU.Constr

noncomputable section
universe u
namespace StableAdams.RankOneFiberDegree

private theorem move_path_power {Y : Type u} [TopologicalSpace Y] [SimplyConnectedSpace Y]
    (g : C(Y,Y)) (d c : ℕ) [NeZero d] {y z : Y} (α : Path y z)
    (β : Path (g y) y) (h : ∀ v : HomotopyGroup (Fin d) _ y,
      basepointChange β d (StableAdams.CubicalRelativeHomotopy.HomotopyGroup.map g rfl v) = v ^ c)
    (δ : Path (g z) z) (w : HomotopyGroup (Fin d) _ z) :
    basepointChange δ d (StableAdams.CubicalRelativeHomotopy.HomotopyGroup.map g rfl w) = w ^ c := by
  obtain ⟨v, rfl⟩ := (basepointChange α d).surjective w
  have paths := basepointChange_congr (n := d) (SimplyConnectedSpace.paths_homotopic
    ((α.map g.continuous).trans δ) (β.trans α))
  rw [basepointChange_trans, basepointChange_trans] at paths
  change _ = (basepointChangeMulEquiv α d v) ^ c
  rw [← map_pow, ← h v, ← basepointChange_map]
  exact DFunLike.congr_fun paths _

/-- A sectionwise weak equivalence transports a power formula to arbitrary
points of a simply connected target, with any return path. -/
theorem sectionPathPower_of_weak {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    [PathConnectedSpace X] [SimplyConnectedSpace Y]
    (f : C(X,X)) (g : C(Y,Y)) (i : C(X,Y)) (hi : IsCubicalWeakEquivalence i)
    (sq : i.comp f = g.comp i) (d c : ℕ) [NeZero d]
    (h : ∀ x (δ : Path (f x) x) (v : HomotopyGroup (Fin d) _ x),
      basepointChange δ d (StableAdams.CubicalRelativeHomotopy.HomotopyGroup.map f rfl v) = v ^ c) :
    ∀ y (δ : Path (g y) y) (w : HomotopyGroup (Fin d) _ y),
      basepointChange δ d (StableAdams.CubicalRelativeHomotopy.HomotopyGroup.map g rfl w) = w ^ c := by
  intro y δ w
  obtain ⟨x, hxy⟩ := hi.1 y
  let α := PathConnectedSpace.somePath (f x) x
  have hp : i (f x) = g (i x) := DFunLike.congr_fun sq x
  let β := (α.map i.continuous).cast hp.symm rfl
  apply move_path_power g d c hxy.somePath β _ δ w
  intro t
  obtain ⟨v, rfl⟩ := (hi.2.2 d x).surjective t
  have hc := SerreLocal.mapHom_comp_eq i f g i sq rfl hp rfl rfl v
  have hn := basepointChange_map' i hp rfl α d (StableAdams.CubicalRelativeHomotopy.HomotopyGroup.map f rfl v)
  calc
    _ = basepointChange β d (StableAdams.CubicalRelativeHomotopy.HomotopyGroup.map i hp (StableAdams.CubicalRelativeHomotopy.HomotopyGroup.map f rfl v)) :=
      congrArg _ hc.symm
    _ = StableAdams.CubicalRelativeHomotopy.HomotopyGroup.map i rfl (basepointChange α d (StableAdams.CubicalRelativeHomotopy.HomotopyGroup.map f rfl v)) := hn
    _ = _ := (congrArg (StableAdams.CubicalRelativeHomotopy.HomotopyGroup.map i rfl) (h x α v)).trans
      ((StableAdams.CubicalRelativeHomotopy.HomotopyGroup.mapHom i rfl).map_pow v c)

theorem rfSectionPathPower {A : RigSObj.{u}} (f : A ⟶ A) (n : ℕ) (J : Vec n) (S : RS n)
    [SimplyConnectedSpace (SSet.toTop.obj ((A.X.sec n J).obj S))] (d c : ℕ) [NeZero d]
    (h : ∀ x (δ : Path ((realizedSectionMap f n J S).hom x) x) (v : HomotopyGroup (Fin d) _ x),
      basepointChange δ d (StableAdams.CubicalRelativeHomotopy.HomotopyGroup.map (realizedSectionMap f n J S).hom rfl v) = v ^ c) :
    let g := (realizedSectionMap (RF.map f) n J S).hom
    ∀ y (δ : Path (g y) y) (w : HomotopyGroup (Fin d) _ y),
      basepointChange δ d (StableAdams.CubicalRelativeHomotopy.HomotopyGroup.map g rfl w) = w ^ c := by
  let _ : SimplyConnectedSpace (SSet.toTop.obj ((((𝟭 RigSObj).obj A).X.sec n J).obj S)) :=
    inferInstanceAs (SimplyConnectedSpace (SSet.toTop.obj ((A.X.sec n J).obj S)))
  let _ := (section_simplyConnected_iff (.rel _ _ ⟨ηR.app A, isEquiv_ηR A⟩) n J S).mp inferInstance
  have sq := congrArg (fun t => (SSet.toTop.map t).hom) (ηR_φ_square f n J S)
  simp only [Functor.map_comp, TopCat.hom_comp] at sq
  exact sectionPathPower_of_weak _ _ (realizedSectionMap (ηR.app A) n J S).hom
    (StableAdams.ConnectiveComplexKTheory.isCubicalWeakEquivalence_toTop_map _ (isEquiv_ηR A n J S)) sq d c h

end StableAdams.RankOneFiberDegree
