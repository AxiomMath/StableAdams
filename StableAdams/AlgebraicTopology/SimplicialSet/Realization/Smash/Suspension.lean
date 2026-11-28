module

public import StableAdams.AlgebraicTopology.SimplicialSet.Realization.Smash.Homeomorph
public import StableAdams.Topology.CWComplex.Classical.ReducedSuspension
public import StableAdams.AlgebraicTopology.SimplicialSet.Realization.Hausdorff
public import StableAdams.AlgebraicTopology.SimplicialSet.Realization.CWComplex.Basic
public import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory Limits Opposite Simplicial Topology MonoidalCategory StableAdams.GammaSpaceHomotopyTheory
open scoped unitInterval Topology.Homotopy
set_option backward.isDefEq.respectTransparency false
universe u
noncomputable section
namespace StableAdams.SequentialMappingCone.SuspendedRealization
open PtSSet ReducedSuspensionCWStructure.Susp

variable (K : PtSSet.{u})

def cylinderMap : C(|toSSet.obj K| × I, Susp (realBase K)) where
  toFun p := Susp.mk (realBase K) (show KSpace (I × |toSSet.obj K|) from (p.2,p.1))
  continuous_toFun := (Susp.continuous_mk _).comp
    (cylHomeo.continuous.comp (continuous_id.subtype_mk (fun _ ↦ ⟨Set.mem_univ _, Set.mem_univ _⟩)))

def coordinateLoop (x : |toSSet.obj K|) : Path (Susp.pt (realBase K)) (Susp.pt (realBase K)) where
  toContinuousMap := (cylinderMap K).curry x
  source' := Susp.mk_eq_pt (Or.inl (Or.inl rfl))
  target' := Susp.mk_eq_pt (Or.inl (Or.inr rfl))

theorem continuous_coordinateLoop : Continuous (coordinateLoop K) :=
  continuous_induced_rng.2 (cylinderMap K).curry.continuous

def backProduct : C(|toSSet.obj K| × |toSSet.obj ptCircle.{u}|, Susp (realBase K)) where
  toFun p := (ProperModelDerivedPullback.BasedMap.ofPath (coordinateLoop K p.1)).1 (CircleRealization.circleHomeo p.2)
  continuous_toFun := continuous_eval.comp
    ((continuous_subtype_val.comp ((ProperModelDerivedPullback.continuous_ofPath _).comp
      ((continuous_coordinateLoop K).comp continuous_fst))).prodMk
        (CircleRealization.circleHomeo.continuous.comp continuous_snd))

theorem backProduct_edge (x : |toSSet.obj K|) (t : I) :
    backProduct K (x,CircleRealization.edge t) =
      Susp.mk (realBase K) (show KSpace (I × _) from (t,x)) := by
  change (ProperModelDerivedPullback.BasedMap.ofPath (coordinateLoop K x)).1
    (CircleRealization.circleHomeo (CircleRealization.edge t)) = _
  rw [CircleRealization.circleHomeo_edge]
  rfl

theorem edge_surjective : Function.Surjective CircleRealization.edge.{u} := by
  intro z
  obtain ⟨t,ht⟩ := Quot.exists_rep (CircleRealization.circleHomeo z)
  refine ⟨t,CircleRealization.circleHomeo.injective ?_⟩
  rw [CircleRealization.circleHomeo_edge]
  exact ht

theorem backProduct_left (z : |toSSet.obj ptCircle.{u}|) :
    backProduct K (realBase K,z) = Susp.pt (realBase K) := by
  obtain ⟨t,rfl⟩ := edge_surjective z
  rw [backProduct_edge]
  exact Susp.mk_eq_pt (Or.inr rfl)

theorem backProduct_right (x : |toSSet.obj K|) :
    backProduct K (x,realBase ptCircle) = Susp.pt (realBase K) := by
  change (ProperModelDerivedPullback.BasedMap.ofPath (coordinateLoop K x)).1
    (CircleRealization.circleHomeo (realBase ptCircle)) = _
  rw [CircleRealization.circleHomeo_realBase]
  exact Susp.mk_eq_pt (Or.inl (Or.inl rfl))

def backSmash : C(TopSmash (realBase K) (realBase ptCircle.{u}), Susp (realBase K)) where
  toFun := Quot.lift (fun p : KSpace (|toSSet.obj K| × |toSSet.obj ptCircle.{u}|) ↦
    backProduct K (show _ × _ from p)) (by
      rintro p q ⟨hp,hq⟩
      have value (p : KSpace (|toSSet.obj K| × |toSSet.obj ptCircle.{u}|))
          (h : (show _ × _ from p).1 = realBase K ∨ (show _ × _ from p).2 = realBase ptCircle) :
          backProduct K (show _ × _ from p) = Susp.pt (realBase K) := by
        rcases p with ⟨x,y⟩
        rcases h with h | h
        · change x = realBase K at h
          rw [h,backProduct_left]
        · change y = realBase ptCircle at h
          rw [h,backProduct_right]
      exact (value p hp).trans (value q hq).symm)
  continuous_toFun := continuous_quot_lift _ ((backProduct K).continuous.comp (continuous_ofKSpace _))

theorem edge_base_zero : CircleRealization.edge.{u} 0 = realBase ptCircle :=
  CircleRealization.circleHomeo.injective
    ((CircleRealization.circleHomeo_edge 0).trans CircleRealization.circleHomeo_realBase.symm)

theorem inColl_wedge (p : I × |toSSet.obj K|) (hp : InColl (realBase K) p) :
    p.2 = realBase K ∨ CircleRealization.edge p.1 = realBase ptCircle := by
  rcases hp with (h | h) | h
  · exact Or.inr (congrArg CircleRealization.edge h |>.trans edge_base_zero)
  · exact Or.inr ((congrArg CircleRealization.edge h).trans
      (CircleRealization.edge_zero_eq_one.symm.trans edge_base_zero))
  · exact Or.inl h

def forwardSmash : C(Susp (realBase K), TopSmash (realBase K) (realBase ptCircle.{u})) where
  toFun := Quot.lift (fun p : KSpace (I × |toSSet.obj K|) ↦
    TopSmash.mk (show KSpace (_ × _) from ((show I × _ from p).2,
      CircleRealization.edge (show I × _ from p).1))) (by
    rintro p q ⟨hp,hq⟩
    exact Quot.sound ⟨inColl_wedge K (show I × _ from p) hp,
      inColl_wedge K (show I × _ from q) hq⟩)
  continuous_toFun := continuous_quot_lift _ (TopSmash.continuous_mk.comp
    (ProperModelDerivedPullback.continuous_kMap1 (⟨fun p ↦ (p.2,CircleRealization.edge p.1),
      continuous_snd.prodMk (CircleRealization.edge.continuous.comp continuous_fst)⟩ :
      C(I × |toSSet.obj K|, |toSSet.obj K| × |toSSet.obj ptCircle.{u}|))))

def homeomorph : Susp (realBase K) ≃ₜ |toSSet.obj (smash K ptCircle)| :=
  (show Susp (realBase K) ≃ₜ TopSmash (realBase K) (realBase ptCircle) from
    { toFun := forwardSmash K
      invFun := backSmash K
      left_inv := by
        intro z
        obtain ⟨⟨t,x⟩,rfl⟩ := Quot.exists_rep z
        exact backProduct_edge K x t
      right_inv := by
        intro z
        obtain ⟨⟨x,y⟩,rfl⟩ := Quot.exists_rep z
        obtain ⟨t,rfl⟩ := edge_surjective y
        change forwardSmash K (backProduct K (x,CircleRealization.edge t)) = _
        rw [backProduct_edge]
        rfl
      continuous_toFun := (forwardSmash K).continuous
      continuous_invFun := (backSmash K).continuous }).trans (realizationSmashHomeo K ptCircle).symm

theorem homeomorph_mk (t : I) (x : |toSSet.obj K|) :
    homeomorph K (Susp.mk (realBase K) (show KSpace (I × _) from (t,x))) =
      (realizationSmashHomeo K ptCircle).symm
        (TopSmash.mk (show KSpace (_ × _) from (x,CircleRealization.edge t))) := rfl

end StableAdams.SequentialMappingCone.SuspendedRealization
