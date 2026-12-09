module

public import StableAdams.AlgebraicTopology.AdamsConjecture.CorrectedBar.RigidSections.ForgettingHomotopyCartesian
public import StableAdams.AlgebraicTopology.GammaSpace.May.InversePair.RigidSection
import Mathlib.RingTheory.WittVector.IsPoly
import Mathlib.Tactic.Basify
import StableAdams.Topology.Compactness.CompactlyGenerated.Kification
import StableAdams.AlgebraicTopology.BarConstruction.TwoSided.CorrectedMap.KContinuous
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Rigid naturality of the coordinate identification of the actual inverse-pair rigid sections

For rigid subsets `T ⊆ S`:

* `restrBar h`: the restriction `B(V_I(S) × H_I^±, M^I × H_I^±, *) → B(V_I(T) × H_I^±, M^I × H_I^±, *)`,
  `(v, k) ↦ (v|_T, k)`, a continuous internal functor;
* `rigidK_mor_ext`: arrows of `𝓜_I^{±,S}(A)` are determined by their source and their label coordinates;
* `labels_resetEnrMor`: the actual reset keeps the label coordinates of arrows (`outCoord_resetMor`);
* **`rigCoord_retr`**: the coordinate identification `rigCoordF` intertwines the restriction with the actual rigid
  structure map `rigMapE (retr h)` of the inverse-pair rigid diagram (support `T` acts by the reset `r_T`):
  `rigCoordF S ⋙ rigMapE (retr h) = restrBar h ⋙ rigCoordF T`, as continuous internal functors.
-/

open CategoryTheory StableAdams.SectionedFibrationClassification StableAdams.SectionedFibrationClassification.KBar StableAdams.SectionedFibrationClassification.InversePair StableAdams.ConnectiveComplexKTheory.Principalization
open StableAdams.ConnectiveComplexKTheory.ForwardMay StableAdams.ConnectiveComplexKTheory.MayGamma

noncomputable section

universe u

namespace StableAdams.SectionedFibrationClassification.CBar

variable {P : FixedSmashData.{u}} {A : Type} [DecidableEq A] [LinearOrder A] [Fintype A] {a₀ : A}
  {I : NatGrade A a₀}

/-- Restriction of the singleton coordinates to `T ⊆ S`. -/
def restrV {S T : RigidSubset A a₀} (h : T.carrier ⊆ S.carrier) (v : VS P I S) : VS P I T :=
  fun s => v ⟨s.1, h s.2⟩

omit [DecidableEq A] [LinearOrder A] [Fintype A] in
theorem continuous_restrV {S T : RigidSubset A a₀} (h : T.carrier ⊆ S.carrier) :
    Continuous (restrV (P := P) (I := I) h) :=
  continuous_pi fun _ => continuous_apply _

variable (P I) in
/-- **The restriction of rigid point-coefficient bars.** -/
def restrBar {S T : RigidSubset A a₀} (h : T.carrier ⊆ S.carrier) :
    KArrowFunctor (rigidPtBar P I S) (rigidPtBar P I T) where
  obMap o := show RigidObCoord P I T × PUnit.{u + 1} from
    ((restrV h (show RigidObCoord P I S × PUnit.{u + 1} from o).1.1,
      (show RigidObCoord P I S × PUnit.{u + 1} from o).1.2), PUnit.unit)
  morMap m := show RigidObCoord P I T × (LabCoordT P I × PUnit.{u + 1}) from
    ((restrV h (show RigidObCoord P I S × (LabCoordT P I × PUnit.{u + 1}) from m).1.1,
      (show RigidObCoord P I S × (LabCoordT P I × PUnit.{u + 1}) from m).1.2),
      (show RigidObCoord P I S × (LabCoordT P I × PUnit.{u + 1}) from m).2.1, PUnit.unit)
  continuous_obMap := (StableAdams.MatrixPolarDecomposition.TopologyFrontier.kification_mapping_iff (KSpace (RigidObCoord P I S × PUnit.{u + 1}))
    (RigidObCoord P I T × PUnit.{u + 1}) _).1
    (((((continuous_restrV h).comp continuous_fst).prodMk continuous_snd).comp
      (continuous_fst.comp continuous_kspace_val)).prodMk continuous_const)
  continuous_morMap := (StableAdams.MatrixPolarDecomposition.TopologyFrontier.kification_mapping_iff
    (KSpace (RigidObCoord P I S × (LabCoordT P I × PUnit.{u + 1})))
    (RigidObCoord P I T × (LabCoordT P I × PUnit.{u + 1})) _).1
    (((((continuous_restrV h).comp continuous_fst).prodMk continuous_snd).comp
      (continuous_fst.comp continuous_kspace_val)).prodMk
      ((continuous_fst.comp (continuous_snd.comp continuous_kspace_val)).prodMk continuous_const))
  src_morMap _ := rfl
  tgt_morMap _ := rfl
  morMap_ident _ := rfl
  morMap_comp _ _ _ := rfl

/-- Arrows of the rigid section are determined by their source and label coordinates. -/
theorem rigidK_mor_ext {S : RigidSubset A a₀} {f g : (rigidK P I S).Mor}
    (hs : (rigidK P I S).src f = (rigidK P I S).src g)
    (hl : (show RigidMorCoord P I S from rigidMorHomeo₂ P I S f).2 =
      (show RigidMorCoord P I S from rigidMorHomeo₂ P I S g).2) : f = g := by
  apply (rigidMorHomeo₂ P I S).injective
  have h1 := (rigidK_src_coord S f).trans
    ((congrArg (fun a => (show RigidObCoord P I S from rigidObHomeo P I S a)) hs).trans
      (rigidK_src_coord S g).symm)
  exact Prod.ext h1 hl

omit [Fintype A] in
/-- **The actual reset keeps the label coordinates of arrows.** -/
theorem labels_resetEnrMor (U : RigidSubset A a₀) (f : EnrMor P I) :
    (show ObCoordT P I × LabCoordT P I from toMorSp (resetEnrMor U f)).2 =
      (show ObCoordT P I × LabCoordT P I from toMorSp f).2 := by
  change (((outCoord (resetMor U (show FwdMor P I from f))).1, fun T => show UnitsP _ from
      (outCoord (resetMor U (show FwdMor P I from f))).2 T) : LabCoordT P I) = _
  rw [outCoord_resetMor]
  rfl

omit [LinearOrder A] [Fintype A] in
/-- The coordinates of the reset of an inserted rigid object. -/
theorem restrictS_resetSp_insert {S T : RigidSubset A a₀} (h : T.carrier ⊆ S.carrier) (v : VS P I S)
    (k : HighU P I) :
    restrictS T (resetSp T ((insertPt S v, k) : ObCoordT P I)).1 = restrV h v := by
  funext s
  have hs : (s.1 : A) ∈ S.carrier := h s.2
  simp only [restrictS, resetSp, insertPt, restrV, s.2, hs, dite_true, ite_true]

/-- **The coordinate identification is natural for the actual rigid retractions.** -/
theorem rigCoord_retr {S T : RigidSubset A a₀} (h : T.carrier ⊆ S.carrier) :
    (rigCoordF P I S).comp (rigMapE P I (RigidSubset.retr h)) = (restrBar P I h).comp (rigCoordF P I T) := by
  have hob : ∀ o, ((rigCoordF P I S).comp (rigMapE P I (RigidSubset.retr h))).obMap o =
      ((restrBar P I h).comp (rigCoordF P I T)).obMap o := by
    intro o
    apply (rigidObHomeo P I T).injective
    have e1 := toSp_resetEnr (P := P) (I := I) T ((rigidObHomeo P I S).symm
      (show RigidObCoord P I S × PUnit.{u + 1} from o).1).1
    have e2 := toSp_rigidObHomeo_symm (P := P) (I := I) S (show RigidObCoord P I S × PUnit.{u + 1} from o).1
    have e3 := (rigidObHomeo P I T).apply_symm_apply
      (((restrV h (show RigidObCoord P I S × PUnit.{u + 1} from o).1.1,
        (show RigidObCoord P I S × PUnit.{u + 1} from o).1.2) : RigidObCoord P I T))
    refine Eq.trans ?_ e3.symm
    change ((restrictS T (show ObCoordT P I from toSp (resetEnr T ((rigidObHomeo P I S).symm
        (show RigidObCoord P I S × PUnit.{u + 1} from o).1).1)).1,
      (show ObCoordT P I from toSp (resetEnr T ((rigidObHomeo P I S).symm
        (show RigidObCoord P I S × PUnit.{u + 1} from o).1).1)).2) : RigidObCoord P I T) = _
    rw [e1, e2]
    exact Prod.ext (restrictS_resetSp_insert h _ _) rfl
  refine KCK.KCorrK.functor_ext (funext hob) (funext fun m => ?_)
  apply rigidK_mor_ext
  · rw [KArrowFunctor.src_morMap, KArrowFunctor.src_morMap]
    exact hob _
  · have l1 := labels_resetEnrMor (P := P) (I := I) T ((rigidMorHomeo₂ P I S).symm
      (((show RigidObCoord P I S × (LabCoordT P I × PUnit.{u + 1}) from m).1,
        (show RigidObCoord P I S × (LabCoordT P I × PUnit.{u + 1}) from m).2.1) : RigidMorCoord P I S)).1
    have l2 := congrArg (fun z : KSpace (RigidMorCoord P I S) => (show RigidMorCoord P I S from z).2)
      ((rigidMorHomeo₂ P I S).apply_symm_apply
        (((show RigidObCoord P I S × (LabCoordT P I × PUnit.{u + 1}) from m).1,
          (show RigidObCoord P I S × (LabCoordT P I × PUnit.{u + 1}) from m).2.1) : RigidMorCoord P I S))
    have l3 := congrArg (fun z : KSpace (RigidMorCoord P I T) => (show RigidMorCoord P I T from z).2)
      ((rigidMorHomeo₂ P I T).apply_symm_apply
        (((restrV h (show RigidObCoord P I S × (LabCoordT P I × PUnit.{u + 1}) from m).1.1,
          (show RigidObCoord P I S × (LabCoordT P I × PUnit.{u + 1}) from m).1.2),
          (show RigidObCoord P I S × (LabCoordT P I × PUnit.{u + 1}) from m).2.1) : RigidMorCoord P I T))
    exact (l1.trans l2).trans l3.symm

end StableAdams.SectionedFibrationClassification.CBar
