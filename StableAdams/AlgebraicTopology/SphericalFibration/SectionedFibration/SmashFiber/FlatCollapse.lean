module

public import StableAdams.Topology.Category.CGWH.Smash.Iterated.Flattening
public import StableAdams.AlgebraicTopology.SimplicialSet.Realization.SingularCounit.CollapsedFiniteUnion
import StableAdams.Tactic.Extensions

@[expose] public section

open Topology Set StableAdams.ArithmeticFractureSquare.NDR StableAdams.SimplicialSpaceRealization
open StableAdams.ArithmeticFractureSquare.StrictFibreGluing StableAdams.GammaSpaceHomotopyTheory.OperadicCoendMonad.SmashCoh
noncomputable section
universe u

namespace StableAdams.SectionedSmashFibration

variable {ι : Type} [Nonempty ι] (P : ι → PSpace.{u})

def flatCollapseTo :
    C(pushP (collapseAttach (StableAdams.GammaSpaceHomotopyTheory.KSpace (∀ i, (P i).X)) {x | Fat P x}), Flat P) :=
  ⟨Pushout.desc Flat.mk (fun _ => Flat.base P) (fun x => Flat.mk_eq_base x.property),
    Pushout.continuous_of Flat.continuous_mk continuous_const⟩

def flatCollapseFrom : Flat P →
    pushP (collapseAttach (StableAdams.GammaSpaceHomotopyTheory.KSpace (∀ i, (P i).X)) {x | Fat P x}) :=
  Quot.lift (fun x => Pushout.inB _ x) (by
    intro x y h
    exact (Pushout.inB_eq_inX (f := collapseAttach _ {x | Fat P x}) ⟨x, h.1⟩).trans
      (Pushout.inB_eq_inX (f := collapseAttach _ {x | Fat P x}) ⟨y, h.2⟩).symm)

omit [Nonempty ι] in
theorem continuous_flatCollapseFrom : Continuous (flatCollapseFrom P) :=
  continuous_quot_lift _ (Pushout.inB _).continuous

def flatCollapseHomeo :
    pushP (collapseAttach (StableAdams.GammaSpaceHomotopyTheory.KSpace (∀ i, (P i).X)) {x | Fat P x}) ≃ₜ Flat P where
  toFun := flatCollapseTo P
  invFun := flatCollapseFrom P
  left_inv z := by
    induction z using Pushout.ind with
    | hB x => rfl
    | hX x =>
      change Pushout.inB (collapseAttach (StableAdams.GammaSpaceHomotopyTheory.KSpace (∀ i, (P i).X)) {x | Fat P x}) (fun i => (P i).pt) = Pushout.inX _ x
      exact Pushout.inB_eq_inX (f := collapseAttach _ {x | Fat P x})
        ⟨_, ⟨Classical.arbitrary ι, rfl⟩⟩
  right_inv z := by
    induction z using Quot.ind with | mk x => rfl
  continuous_toFun := (flatCollapseTo P).continuous
  continuous_invFun := continuous_flatCollapseFrom P

theorem flatCollapseHomeo_left (x : StableAdams.GammaSpaceHomotopyTheory.KSpace (∀ i, (P i).X)) :
    flatCollapseHomeo P (Pushout.inB _ x) = Flat.mk x := rfl

theorem flatCollapseHomeo_point (x : PUnit.{u + 1}) :
    flatCollapseHomeo P (Pushout.inX _ x) = Flat.base P := rfl

end StableAdams.SectionedSmashFibration
