module

public import StableAdams.AlgebraicTopology.AdamsConjecture.CorrectedBar.ForgettingHomotopyCartesian
public import StableAdams.AlgebraicTopology.SphericalFibration.SelfEquivalence.GradedPermutativeCategory
public import StableAdams.AlgebraicTopology.GammaSpace.May.RigidSection.RestrictedCategory
public import StableAdams.AlgebraicTopology.BarConstruction.TwoSided.FiberProjection.CoefficientForgettingSquare
public import StableAdams.AlgebraicTopology.BarConstruction.TwoSided.CompactlyGenerated.MonoidBarContraction
import StableAdams.AlgebraicTopology.HomotopyLimit.HomotopyPullback.Realization
import StableAdams.Topology.Homotopy.WeakHomotopyEquivalence.TwoOutOfThree
import StableAdams.Topology.Compactness.CompactlyGenerated.Kification
import StableAdams.AlgebraicTopology.BarConstruction.TwoSided.CorrectedMap.KContinuous
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Rigid sections: the coefficient-forgetting squares of the actual auxiliary bar at every rigid section

For a rigid subset `S`, the actual inverse-pair rigid section `𝓜_I^{±,S}(A)` (`rigidK P I S`) has the literal
coordinates `V_I(S) × H_I^±` (`rigidObHomeo`, `rigidMorHomeo₂`) with the restricted action `rigidAct`.

* `rigidAction S`: the restricted action as a `KRightAction` (derived from the actual coordinate action through basepoint
  insertion `insC`); `fibActS S`, `rigid_hα`: it is the diagonal of the action on `V_I(S)` and on `H_I^±`;
* **`weq_kactC_rigid`**: for the actual self-equivalence data, every label acts on `k(V_I(S))` by a weak homotopy
  equivalence;
* **`rigid_forget_square_hc`**: the coefficient-forgetting projection square of `B(V_I(S) × H_I^±, M^I × H_I^±, -)` over
  `B(H_I^±, M^I × H_I^±, -)` is homotopy cartesian.
-/

open CategoryTheory StableAdams.SectionedFibrationClassification StableAdams.SectionedFibrationClassification.KBar StableAdams.SectionedFibrationClassification.InversePair StableAdams.ConnectiveComplexKTheory.Principalization
open StableAdams.ConnectiveComplexKTheory.ContData StableAdams.ConnectiveComplexKTheory.GammaSpaceRigidSections StableAdams.BlockQuotientDescent StableAdams.PrincipalizationUnitCorrection
open StableAdams.ConnectiveComplexKTheory.ForwardMay

noncomputable section

universe u

namespace StableAdams.SectionedFibrationClassification.CBar

attribute [local instance] StableAdams.GammaSpaceHomotopyTheory.KanQuillen.modelCategory

section Generic

variable (P : FixedSmashData.{u}) {A : Type} [DecidableEq A] [LinearOrder A] [Fintype A] {a₀ : A}
  (I : NatGrade A a₀) (S : RigidSubset A a₀)

/-- Basepoint insertion of rigid coordinates into the full coordinates. -/
def insC (p : RigidObCoord P I S) : ObCoordT P I := (insertPt S p.1, p.2)

theorem insC_injective : Function.Injective (insC P I S) := fun p q h =>
  Prod.ext ((restrictS_insertPt S p.1).symm.trans
      ((congrArg (fun c : ObCoordT P I => restrictS S c.1) h).trans (restrictS_insertPt S q.1)))
    (congrArg (fun c : ObCoordT P I => c.2) h)

theorem insC_act (p : RigidObCoord P I S) (x : LabCoordT P I) :
    insC P I S (rigidAct S p x) = actSp (insC P I S p) x := (actSp_insert S p x).symm

theorem rigidAct_eq (p : RigidObCoord P I S) (x : LabCoordT P I) :
    rigidAct S p x = (restrictS S (actSp (insC P I S p) x).1, (actSp (insC P I S p) x).2) := by
  rw [← insC_act]
  exact Prod.ext (restrictS_insertPt S _).symm rfl

omit [DecidableEq A] [LinearOrder A] [Fintype A] in
theorem continuous_restrictS :
    Continuous (restrictS (P := P) (I := I) S) :=
  continuous_pi fun s => continuous_apply s.1

theorem continuous_rigidAct :
    Continuous fun p : KSpace (RigidObCoord P I S × LabCoordT P I) =>
      rigidAct S (show RigidObCoord P I S × LabCoordT P I from p).1
        (show RigidObCoord P I S × LabCoordT P I from p).2 := by
  have h0 : Continuous fun p : KSpace (RigidObCoord P I S × LabCoordT P I) =>
      (insC P I S (show RigidObCoord P I S × LabCoordT P I from p).1,
        (show RigidObCoord P I S × LabCoordT P I from p).2) :=
    ((((continuous_insertPt S).comp continuous_fst).prodMk continuous_snd).comp
      (continuous_fst.comp continuous_kspace_val)).prodMk (continuous_snd.comp continuous_kspace_val)
  have h1 := (StableAdams.MatrixPolarDecomposition.TopologyFrontier.kification_mapping_iff (KSpace (RigidObCoord P I S × LabCoordT P I))
    (ObCoordT P I × LabCoordT P I) _).1 h0
  have h2 := (coordinateAction P I).continuous_act
  have h3 := h2.comp h1
  have h4 : Continuous fun p : KSpace (RigidObCoord P I S × LabCoordT P I) =>
      ((restrictS S (actSp (insC P I S (show RigidObCoord P I S × LabCoordT P I from p).1)
          (show RigidObCoord P I S × LabCoordT P I from p).2).1,
        (actSp (insC P I S (show RigidObCoord P I S × LabCoordT P I from p).1)
          (show RigidObCoord P I S × LabCoordT P I from p).2).2) : RigidObCoord P I S) :=
    ((continuous_restrictS P I S).comp (continuous_fst.comp h3)).prodMk (continuous_snd.comp h3)
  exact h4.congr fun p => (rigidAct_eq P I S _ _).symm

/-- **The restricted action on the rigid coordinates** `V_I(S) × H_I^±`. -/
def rigidAction : KRightAction (RigidObCoord P I S) (LabCoordT P I) where
  act := rigidAct S
  act_one p := insC_injective P I S ((insC_act P I S p 1).trans ((coordinateAction P I).act_one (insC P I S p)))
  act_mul p x y := insC_injective P I S (by
    rw [insC_act, insC_act, insC_act]
    exact (coordinateAction P I).act_mul _ _ _)
  continuous_mul := (coordinateAction P I).continuous_mul
  continuous_act := continuous_rigidAct P I S

theorem continuous_fibActS :
    Continuous fun p : KSpace (VS P I S × LabCoordT P I) =>
      (rigidAct S ((show VS P I S × LabCoordT P I from p).1, highOne P I)
        (show VS P I S × LabCoordT P I from p).2).1 := by
  have h0 : Continuous fun p : KSpace (VS P I S × LabCoordT P I) =>
      (((show VS P I S × LabCoordT P I from p).1, highOne P I), (show VS P I S × LabCoordT P I from p).2) :=
    ((continuous_fst.comp continuous_kspace_val).prodMk continuous_const).prodMk
      (continuous_snd.comp continuous_kspace_val)
  have h1 := (StableAdams.MatrixPolarDecomposition.TopologyFrontier.kification_mapping_iff (KSpace (VS P I S × LabCoordT P I))
    (RigidObCoord P I S × LabCoordT P I) _).1 h0
  have h3 := (continuous_rigidAct P I S).comp h1
  exact continuous_fst.comp h3

/-- **The labels act on `V_I(S)`** through `M^I`. -/
def fibActS : KRightAction (VS P I S) (LabCoordT P I) where
  act v x := (rigidAct S (v, highOne P I) x).1
  act_one v := congrArg Prod.fst ((rigidAction P I S).act_one (v, highOne P I))
  act_mul v x y := by
    have h := congrArg Prod.fst ((rigidAction P I S).act_mul (v, highOne P I) x y)
    exact h
  continuous_mul := (coordinateAction P I).continuous_mul
  continuous_act := continuous_fibActS P I S

/-- **The restricted action is factorwise.** -/
theorem rigid_hα (p : VS P I S × HighU P I) (g : LabCoordT P I) :
    (rigidAction P I S).act p g = ((fibActS P I S).act p.1 g, (higherAct P I).act p.2 g) := rfl

end Generic

section SelfEq

variable (X : SmashPow.PtSSet.{u}) {A : Type} [DecidableEq A] [LinearOrder A] [Fintype A] {a₀ : A}
  (I : NatGrade A a₀) (S : RigidSubset A a₀)

/-- The action of one label on `V_I(S)` as a product of homotopy equivalences. -/
def fibHES (γ : LabCoordT (selfEqFixedSmash X) I) :
    ContinuousMap.HomotopyEquiv (VS (selfEqFixedSmash X) I S) (VS (selfEqFixedSmash X) I S) :=
  ContinuousMap.HomotopyEquiv.piCongrRight fun s =>
    (isPtdHE_coord X (I s.1) (show SEq (rpt X (I s.1)) from γ.1 s.1)).homotopyEquiv

/-- **Every label acts on the `k`-ified rigid fibre factor `V_I(S)` by a weak homotopy equivalence.** -/
theorem weq_kactC_rigid (γ : LabCoordT (selfEqFixedSmash X) I) :
    StableAdams.GammaSpaceHomotopyTheory.IsWeakHomotopyEquivalence (KB.kactC (αF := fibActS (selfEqFixedSmash X) I S) γ) := by
  have h0 : StableAdams.GammaSpaceHomotopyTheory.IsWeakHomotopyEquivalence (fibHES X I S γ).toFun :=
    StableAdams.GammaSpaceHomotopyTheory.IsWeakHomotopyEquivalence.of_homotopyEquiv _
  have h1 := (StableAdams.GammaSpaceHomotopyTheory.RestrictedEndRoofComparison.isWeakHomotopyEquivalence_kC_iff (fibHES X I S γ).toFun).2 h0
  exact h1

/-- **The coefficient-forgetting projection square at the rigid section `S` is homotopy cartesian.** -/
theorem rigid_forget_square_hc {Y Y' : Type u} [TopologicalSpace Y] [TopologicalSpace Y']
    {β : KLeftAction (LabCoordT (selfEqFixedSmash X) I) Y} {β' : KLeftAction (LabCoordT (selfEqFixedSmash X) I) Y'}
    (c : C(Y, Y')) (hc : ∀ g y, c (β.act g y) = β'.act g (c y)) :
    StableAdams.GammaSpaceHomotopyTheory.ProperModelDerivedPullback.IsHomotopyCartesian StableAdams.GammaSpaceHomotopyTheory.ProperModelDerivedPullback.sSetFact
      (KB.kCoefForget (higherAct (selfEqFixedSmash X) I) c hc).functor.singNerveMap
      (KB.kExtraProj (β := β') (rigid_hα (selfEqFixedSmash X) I S)).functor.singNerveMap
      (KB.kExtraProj (β := β) (rigid_hα (selfEqFixedSmash X) I S)).functor.singNerveMap
      (KB.kCoefForget (rigidAction (selfEqFixedSmash X) I S) c hc).functor.singNerveMap
      (KB.kforget_proj_w (rigid_hα (selfEqFixedSmash X) I S) c hc).symm :=
  KB.kforget_square_hc (rigid_hα (selfEqFixedSmash X) I S) c hc (weq_kactC_rigid X I S)

end SelfEq

section Coord

variable (P : FixedSmashData.{u}) {A : Type} [DecidableEq A] [LinearOrder A] [Fintype A] {a₀ : A}
  (I : NatGrade A a₀) (S : RigidSubset A a₀)

/-- The point-coefficient bar `B(V_I(S) × H_I^±, M^I × H_I^±, *)` of the restricted action. -/
abbrev rigidPtBar : KArrowCat.{u} := (rigidAction P I S).twoSidedCat (pointAction (LabCoordT P I))

/-- **Coordinates to the actual rigid section** `B(V_I(S) × H_I^±, M^I × H_I^±, *) → 𝓜_I^{±,S}(A)`. -/
def rigCoordF : KArrowFunctor (rigidPtBar P I S) (rigidK P I S) where
  obMap o := (rigidObHomeo P I S).symm (show RigidObCoord P I S × PUnit.{u + 1} from o).1
  morMap m := (rigidMorHomeo₂ P I S).symm
    (((show RigidObCoord P I S × (LabCoordT P I × PUnit.{u + 1}) from m).1,
      (show RigidObCoord P I S × (LabCoordT P I × PUnit.{u + 1}) from m).2.1) : RigidMorCoord P I S)
  continuous_obMap := (rigidObHomeo P I S).symm.continuous.comp
    ((StableAdams.MatrixPolarDecomposition.TopologyFrontier.kification_mapping_iff (KSpace (RigidObCoord P I S × PUnit.{u + 1}))
      (RigidObCoord P I S) _).1 (continuous_fst.comp continuous_kspace_val))
  continuous_morMap := (rigidMorHomeo₂ P I S).symm.continuous.comp
    ((StableAdams.MatrixPolarDecomposition.TopologyFrontier.kification_mapping_iff
      (KSpace (RigidObCoord P I S × (LabCoordT P I × PUnit.{u + 1}))) (RigidMorCoord P I S) _).1
      ((continuous_fst.prodMk (continuous_fst.comp continuous_snd)).comp continuous_kspace_val))
  src_morMap m := by
    apply (rigidObHomeo P I S).injective
    have h1 := (rigidK_src_coord S ((rigidMorHomeo₂ P I S).symm
      (((show RigidObCoord P I S × (LabCoordT P I × PUnit.{u + 1}) from m).1,
        (show RigidObCoord P I S × (LabCoordT P I × PUnit.{u + 1}) from m).2.1) : RigidMorCoord P I S))).symm
    have h2 := congrArg (fun z : KSpace (RigidMorCoord P I S) => (show RigidMorCoord P I S from z).1)
      ((rigidMorHomeo₂ P I S).apply_symm_apply
        (((show RigidObCoord P I S × (LabCoordT P I × PUnit.{u + 1}) from m).1,
          (show RigidObCoord P I S × (LabCoordT P I × PUnit.{u + 1}) from m).2.1) : RigidMorCoord P I S))
    have h3 := ((rigidObHomeo P I S).apply_symm_apply
      (show RigidObCoord P I S from (show RigidObCoord P I S × (LabCoordT P I × PUnit.{u + 1}) from m).1)).symm
    exact (h1.trans h2).trans h3
  tgt_morMap m := by
    apply (rigidObHomeo P I S).injective
    have h1 := rigidK_tgt_coord S ((rigidMorHomeo₂ P I S).symm
      (((show RigidObCoord P I S × (LabCoordT P I × PUnit.{u + 1}) from m).1,
        (show RigidObCoord P I S × (LabCoordT P I × PUnit.{u + 1}) from m).2.1) : RigidMorCoord P I S))
    have h2 := congrArg (fun z : KSpace (RigidMorCoord P I S) =>
        rigidAct S (show RigidMorCoord P I S from z).1 (show RigidMorCoord P I S from z).2)
      ((rigidMorHomeo₂ P I S).apply_symm_apply
        (((show RigidObCoord P I S × (LabCoordT P I × PUnit.{u + 1}) from m).1,
          (show RigidObCoord P I S × (LabCoordT P I × PUnit.{u + 1}) from m).2.1) : RigidMorCoord P I S))
    have h3 := ((rigidObHomeo P I S).apply_symm_apply
      (show RigidObCoord P I S from rigidAct S (show RigidObCoord P I S × (LabCoordT P I × PUnit.{u + 1}) from m).1
        (show RigidObCoord P I S × (LabCoordT P I × PUnit.{u + 1}) from m).2.1)).symm
    exact (h1.trans h2).trans h3
  morMap_ident o := by
    apply (rigidMorHomeo₂ P I S).injective
    have h1 := (rigidMorHomeo₂ P I S).apply_symm_apply
      ((((show RigidObCoord P I S × PUnit.{u + 1} from o).1), (1 : LabCoordT P I)) : RigidMorCoord P I S)
    have h2 := rigidK_ident_coord S ((rigidObHomeo P I S).symm (show RigidObCoord P I S × PUnit.{u + 1} from o).1)
    have h3 := (rigidObHomeo P I S).apply_symm_apply (show RigidObCoord P I S × PUnit.{u + 1} from o).1
    refine h1.trans (h2.trans ?_).symm
    exact Prod.ext h3 rfl
  morMap_comp f g hfg := by
    apply (rigidMorHomeo₂ P I S).injective
    have h1 := (rigidMorHomeo₂ P I S).apply_symm_apply
      ((((show RigidObCoord P I S × (LabCoordT P I × PUnit.{u + 1}) from f).1,
        (show RigidObCoord P I S × (LabCoordT P I × PUnit.{u + 1}) from f).2.1 *
          (show RigidObCoord P I S × (LabCoordT P I × PUnit.{u + 1}) from g).2.1)) : RigidMorCoord P I S)
    have hf := (rigidMorHomeo₂ P I S).apply_symm_apply
      (((show RigidObCoord P I S × (LabCoordT P I × PUnit.{u + 1}) from f).1,
        (show RigidObCoord P I S × (LabCoordT P I × PUnit.{u + 1}) from f).2.1) : RigidMorCoord P I S)
    have hg := (rigidMorHomeo₂ P I S).apply_symm_apply
      (((show RigidObCoord P I S × (LabCoordT P I × PUnit.{u + 1}) from g).1,
        (show RigidObCoord P I S × (LabCoordT P I × PUnit.{u + 1}) from g).2.1) : RigidMorCoord P I S)
    have h3 := congrArg₂ (fun zf zg : KSpace (RigidMorCoord P I S) =>
      (((show RigidMorCoord P I S from zf).1,
        ((fun t => (show RigidMorCoord P I S from zf).2.1 t * (show RigidMorCoord P I S from zg).2.1 t,
          fun T => (show RigidMorCoord P I S from zf).2.2 T * (show RigidMorCoord P I S from zg).2.2 T) :
            LabCoordT P I)) : RigidMorCoord P I S)) hf hg
    refine h1.trans (Eq.trans ?_ h3).symm
    exact rigidK_comp_coord S _ _ _

/-- **Coordinates of the actual rigid section** `𝓜_I^{±,S}(A) → B(V_I(S) × H_I^±, M^I × H_I^±, *)`. -/
def rigCoordG : KArrowFunctor (rigidK P I S) (rigidPtBar P I S) where
  obMap a := show RigidObCoord P I S × PUnit.{u + 1} from
    ((show RigidObCoord P I S from rigidObHomeo P I S a), PUnit.unit)
  morMap f := show RigidObCoord P I S × (LabCoordT P I × PUnit.{u + 1}) from
    ((show RigidMorCoord P I S from rigidMorHomeo₂ P I S f).1,
      (show RigidMorCoord P I S from rigidMorHomeo₂ P I S f).2, PUnit.unit)
  continuous_obMap := by
   have := (rigidK P I S).cgOb
   exact (StableAdams.MatrixPolarDecomposition.TopologyFrontier.kification_mapping_iff (rigidK P I S).Ob
    (RigidObCoord P I S × PUnit.{u + 1}) _).1
    ((continuous_kspace_val.comp (rigidObHomeo P I S).continuous).prodMk continuous_const)
  continuous_morMap := by
   have := (rigidK P I S).cgMor
   exact (StableAdams.MatrixPolarDecomposition.TopologyFrontier.kification_mapping_iff (rigidK P I S).Mor
    (RigidObCoord P I S × (LabCoordT P I × PUnit.{u + 1})) _).1
    (((continuous_fst.comp (continuous_kspace_val.comp (rigidMorHomeo₂ P I S).continuous))).prodMk
      ((continuous_snd.comp (continuous_kspace_val.comp (rigidMorHomeo₂ P I S).continuous)).prodMk
        continuous_const))
  src_morMap f := by
    have h := rigidK_src_coord S f
    change (((show RigidMorCoord P I S from rigidMorHomeo₂ P I S f).1, PUnit.unit) :
      RigidObCoord P I S × PUnit.{u + 1}) = _
    rw [h]
  tgt_morMap f := by
    have h := rigidK_tgt_coord S f
    change ((rigidAct S (show RigidMorCoord P I S from rigidMorHomeo₂ P I S f).1
      (show RigidMorCoord P I S from rigidMorHomeo₂ P I S f).2, PUnit.unit) :
        RigidObCoord P I S × PUnit.{u + 1}) = _
    rw [← h]
  morMap_ident a := by
    have h := rigidK_ident_coord S a
    change (((show RigidMorCoord P I S from rigidMorHomeo₂ P I S ((rigidK P I S).ident a)).1,
      (show RigidMorCoord P I S from rigidMorHomeo₂ P I S ((rigidK P I S).ident a)).2, PUnit.unit) :
        RigidObCoord P I S × (LabCoordT P I × PUnit.{u + 1})) = _
    rw [h]; rfl
  morMap_comp f g hfg := by
    have h := rigidK_comp_coord S f g hfg
    change (((show RigidMorCoord P I S from rigidMorHomeo₂ P I S ((rigidK P I S).comp f g hfg)).1,
      (show RigidMorCoord P I S from rigidMorHomeo₂ P I S ((rigidK P I S).comp f g hfg)).2, PUnit.unit) :
        RigidObCoord P I S × (LabCoordT P I × PUnit.{u + 1})) = _
    rw [h]; rfl

theorem rigCoordF_comp_G : (rigCoordF P I S).comp (rigCoordG P I S) = KArrowFunctor.id _ := by
  refine KCK.KCorrK.functor_ext (funext fun o => ?_) (funext fun m => ?_)
  · have h := congrArg (fun z : KSpace (RigidObCoord P I S) => (show RigidObCoord P I S from z))
      ((rigidObHomeo P I S).apply_symm_apply (show RigidObCoord P I S × PUnit.{u + 1} from o).1)
    exact Prod.ext h rfl
  · have hm := (rigidMorHomeo₂ P I S).apply_symm_apply
        (((show RigidObCoord P I S × (LabCoordT P I × PUnit.{u + 1}) from m).1,
          (show RigidObCoord P I S × (LabCoordT P I × PUnit.{u + 1}) from m).2.1) : RigidMorCoord P I S)
    have e1 : (show RigidObCoord P I S × (LabCoordT P I × PUnit.{u + 1}) from
        ((rigCoordF P I S).comp (rigCoordG P I S)).morMap m).1 =
        (show RigidObCoord P I S × (LabCoordT P I × PUnit.{u + 1}) from m).1 :=
      congrArg (fun z : KSpace (RigidMorCoord P I S) => (show RigidMorCoord P I S from z).1) hm
    have e2 : (show RigidObCoord P I S × (LabCoordT P I × PUnit.{u + 1}) from
        ((rigCoordF P I S).comp (rigCoordG P I S)).morMap m).2.1 =
        (show RigidObCoord P I S × (LabCoordT P I × PUnit.{u + 1}) from m).2.1 :=
      congrArg (fun z : KSpace (RigidMorCoord P I S) => (show RigidMorCoord P I S from z).2) hm
    exact Prod.ext e1 (Prod.ext e2 rfl)

theorem rigCoordG_comp_F : (rigCoordG P I S).comp (rigCoordF P I S) = KArrowFunctor.id _ := by
  refine KCK.KCorrK.functor_ext (funext fun a => ?_) (funext fun f => ?_)
  · exact (rigidObHomeo P I S).symm_apply_apply a
  · exact (rigidMorHomeo₂ P I S).symm_apply_apply f

/-- **The coordinate identification is an isomorphism of singular nerves**, hence weak. -/
theorem isWeak_rigCoordF : StableAdams.GammaSpaceHomotopyTheory.SSetW.IsWeakEquivalence (rigCoordF P I S).singNerveMap := by
  have h1 : (rigCoordF P I S).singNerveMap ≫ (rigCoordG P I S).singNerveMap = 𝟙 _ := by
    rw [← KArrowFunctor.singNerveMap_comp, rigCoordF_comp_G, KArrowFunctor.singNerveMap_id]
  have h2 : (rigCoordG P I S).singNerveMap ≫ (rigCoordF P I S).singNerveMap = 𝟙 _ := by
    rw [← KArrowFunctor.singNerveMap_comp, rigCoordG_comp_F, KArrowFunctor.singNerveMap_id]
  have : IsIso (rigCoordF P I S).singNerveMap := ⟨⟨_, h1, h2⟩⟩
  exact StableAdams.GammaSpaceHomotopyTheory.SSetW.isWeakEquivalence_of_isIso _

end Coord

end StableAdams.SectionedFibrationClassification.CBar
