module

import all Mathlib.CategoryTheory.Limits.Preserves.Basic
import all Mathlib.NumberTheory.Padics.Measure.Basic
import all TauCeti.Algebra.Star.Unitary
import all TauCeti.RepresentationTheory.Intertwining
import all TauCeti.Topology.Category.TopPair
import all TauCeti.Topology.Homotopy.HomotopyGroup.Product
import all TauCeti.Topology.PathSpace.Moore
public import StableAdams.Topology.Homotopy.HomotopyGroup.BasepointChange
public import StableAdams.AlgebraicTopology.Completion.ModP.EilenbergMacLane.Torsion
public import StableAdams.AlgebraicTopology.KTheory.ComplexProjectiveSpace.TensorPower
import StableAdams.AlgebraicTopology.KTheory.LambdaRing.TensorSemiring
import StableAdams.AlgebraicTopology.Localization.Acyclicity.HomologyEquivalenceTensor
import StableAdams.AlgebraicTopology.KTheory.BU.GrassmannianSimplyConnected
import StableAdams.AlgebraicTopology.KTheory.Connective.OrthogonalProjectionPi0
import StableAdams.AlgebraicTopology.KTheory.Grassmannian.HomotopyGroup.LiftToStage
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

open StableAdams.ConnectiveComplexKTheory StableAdams.ConnectiveComplexKTheory.KGeom StableAdams.ArithmeticFractureSquare StableAdams.ArithmeticFractureSquare.Serre
noncomputable section
namespace StableAdams.ArithmeticFractureSquare.ClassicalAdams.Stable

private def lineLabel : C(Ginf 1,MS) := ⟨Sigma.mk 1,continuous_sigmaMk⟩

private def lineRetract : C(MS,Ginf 1) :=
  ⟨fun z => if h : z.1 = 1 then reG h z.2 else lineG, continuous_sigma fun n => by
    by_cases h : n = 1
    · subst n
      simpa using (reG (rfl : 1 = 1)).continuous
    · simpa [h] using (continuous_const : Continuous (fun _ : Ginf n => lineG))⟩

private theorem lineHomotopic_of_class {X : Type} [TopologicalSpace X] [CompactSpace X]
    (f g : C(X,Ginf 1)) (h : (⟦lineLabel.comp f⟧ : VectS X) = ⟦lineLabel.comp g⟧) :
    f.Homotopic g := by
  have H := (ContinuousMap.Homotopic.refl lineRetract).comp (Quotient.exact h)
  exact ⟨H.some.cast (ContinuousMap.ext fun _ => rfl) (ContinuousMap.ext fun _ => rfl)⟩

private theorem constantLine_class {X : Type} [TopologicalSpace X] [CompactSpace X] (b : Ginf 1) :
    (⟦lineLabel.comp (ContinuousMap.const X b)⟧ : VectS X) = 1 :=
  Quotient.sound ((ContinuousMap.Homotopic.refl lineLabel).comp
    (⟨(PathConnectedSpace.somePath b lineG).toHomotopyConst⟩ :
      (ContinuousMap.const X b).Homotopic (ContinuousMap.const _ lineG)))

private def tensorFamily {X : Type} [TopologicalSpace X] [CompactSpace X]
    (f g : C(X,Ginf 1)) : C(X,Ginf 1) :=
  ⟨fun x => tensG (f x) (g x),continuous_tensG_compact f g⟩

private theorem tensorFamily_class {X : Type} [TopologicalSpace X] [CompactSpace X]
    (f g : C(X,Ginf 1)) : (⟦lineLabel.comp (tensorFamily f g)⟧ : VectS X) =
      ⟦lineLabel.comp f⟧ * ⟦lineLabel.comp g⟧ := rfl

private abbrev ret {X : Type} [TopologicalSpace X] (f : C(X,Ginf 1)) (x : X) (b : Ginf 1)
    (j : ℕ) (c : HomotopyGroup (Fin j) X x) :=
  basepointChange (PathConnectedSpace.somePath (f x) b) j (HomotopyGroup.map f rfl c)

private theorem ret_congr {X : Type} [TopologicalSpace X] {f g : C(X,Ginf 1)}
    (H : f.Homotopic g) (x : X) (b : Ginf 1) (j : ℕ) (c : HomotopyGroup (Fin j) X x) :
    ret f x b j c = ret g x b j c := by
  obtain ⟨H⟩ := H
  let path := homotopyTrack H x
  have e := basepointChange_congr (n := j) (SimplyConnectedSpace.paths_homotopic
    (PathConnectedSpace.somePath (f x) b) (path.trans (PathConnectedSpace.somePath (g x) b)))
  unfold ret
  rw [e,basepointChange_trans,Equiv.trans_apply,SimplyConnectedRComparison.map_eq_sffc01,
    basepointChange_homotopy,SimplyConnectedRComparison.map_eq_sffc01]

set_option backward.isDefEq.respectTransparency false in
private theorem diagonal_split {X : Type} [TopologicalSpace X] (x : X) (j : ℕ) [NeZero j]
    (c : HomotopyGroup (Fin j) X x) :
    HomotopyGroup.map ((ContinuousMap.id X).prodMk (ContinuousMap.id X)) (y := (x,x)) rfl c =
    HomotopyGroup.map ((ContinuousMap.id X).prodMk (ContinuousMap.const X x)) (y := (x,x)) rfl c *
      HomotopyGroup.map ((ContinuousMap.const X x).prodMk (ContinuousMap.id X)) (y := (x,x)) rfl c := by
  apply (HomotopyGroup.prodEquiv x x).injective
  apply Prod.ext
  · change HomotopyGroup.map ContinuousMap.fst rfl _ = HomotopyGroup.map ContinuousMap.fst rfl _
    erw [HomotopyGroup.map_mul,HomotopyGroup.map_comp_apply,HomotopyGroup.map_comp_apply,
      HomotopyGroup.map_comp_apply]
    change _ = _ * HomotopyGroup.map (ContinuousMap.const X x) rfl c
    erw [HomotopyGroup.map_continuousMap_const_apply_eq_one,mul_one]
    rfl
  · change HomotopyGroup.map ContinuousMap.snd rfl _ = HomotopyGroup.map ContinuousMap.snd rfl _
    erw [HomotopyGroup.map_mul,HomotopyGroup.map_comp_apply,HomotopyGroup.map_comp_apply,
      HomotopyGroup.map_comp_apply]
    change _ = HomotopyGroup.map (ContinuousMap.const X x) rfl c * _
    erw [HomotopyGroup.map_continuousMap_const_apply_eq_one,one_mul]
    rfl

private theorem ret_tensor {X : Type} [TopologicalSpace X] [CompactSpace X]
    (f g : C(X,Ginf 1)) (x : X) (b : Ginf 1) (j : ℕ) [NeZero j] (c : HomotopyGroup (Fin j) X x) :
    ret (tensorFamily f g) x b j c = ret f x b j c * ret g x b j c := by
  let μ := tensorFamily (f.comp (ContinuousMap.fst : C(X × X,X))) (g.comp ContinuousMap.snd)
  let d := (ContinuousMap.id X).prodMk (ContinuousMap.id X)
  let l := (ContinuousMap.id X).prodMk (ContinuousMap.const X x)
  let r := (ContinuousMap.const X x).prodMk (ContinuousMap.id X)
  have hL : (μ.comp l).Homotopic f := by
    apply lineHomotopic_of_class
    change (⟦lineLabel.comp (tensorFamily f (ContinuousMap.const X (g x)))⟧ : VectS X) = _
    rw [tensorFamily_class,constantLine_class,mul_one]
  have hR : (μ.comp r).Homotopic g := by
    apply lineHomotopic_of_class
    change (⟦lineLabel.comp (tensorFamily (ContinuousMap.const X (f x)) g)⟧ : VectS X) = _
    rw [tensorFamily_class,constantLine_class,one_mul]
  rw [← ret_congr hL x b j c,← ret_congr hR x b j c]
  have comp (u : C(X,X × X)) (z : X × X) (hu : u x = z) :
      ret (μ.comp u) x b j c = ret μ z b j (HomotopyGroup.map u hu c) := by
    subst z
    unfold ret
    rw [HomotopyGroup.map_comp_apply]
    rfl

  change ret (μ.comp d) x b j c = _
  rw [comp d (x,x) rfl,comp l (x,x) rfl,comp r (x,x) rfl,diagonal_split]
  unfold ret
  rw [HomotopyGroup.map_mul,basepointChange_mul]

private theorem ret_power_family {X : Type} [TopologicalSpace X] [CompactSpace X]
    (f : C(X,Ginf 1)) (x : X) (b : Ginf 1) (j : ℕ) [NeZero j] (c : HomotopyGroup (Fin j) X x)
    (q : ℕ) : ret ((stableProjectiveTensorPower q).comp f) x b j c = (ret f x b j c)^q := by
  induction q with
  | zero =>
    change basepointChange _ j (HomotopyGroup.map (ContinuousMap.const X lineG) rfl c) = _
    erw [HomotopyGroup.map_continuousMap_const_apply_eq_one,pow_zero]
    exact (basepointChangeMulEquiv _ j).map_one
  | succ q ih =>
    change ret (tensorFamily ((stableProjectiveTensorPower q).comp f) f) x b j c = _
    rw [ret_tensor,ih,pow_succ]

theorem stableProjectiveTensorPower_piTwo (q : ℕ) (x : Ginf 1)
    (δ : Path (stableProjectiveTensorPower q x) x) (c : HomotopyGroup (Fin 2) (Ginf 1) x) :
    basepointChange δ 2 (HomotopyGroup.map (stableProjectiveTensorPower q) rfl c) = c^q := by
  obtain ⟨N,P,rfl,d,rfl⟩ := grassmannianPi_lift_to_stage 1 2 x c
  let F := grassStage 1 N
  have h := ret_power_family F P (F P) 2 d q
  unfold ret at h
  rw [basepointChange_congr (SimplyConnectedSpace.paths_homotopic _ (Path.refl (F P))),
    basepointChange_refl,Equiv.refl_apply] at h
  rw [basepointChange_congr (SimplyConnectedSpace.paths_homotopic δ _),HomotopyGroup.map_comp_apply]
  exact h

end StableAdams.ArithmeticFractureSquare.ClassicalAdams.Stable
