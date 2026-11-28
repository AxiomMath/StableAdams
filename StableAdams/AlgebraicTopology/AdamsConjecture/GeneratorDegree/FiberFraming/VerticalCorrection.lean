module

public import StableAdams.AlgebraicTopology.AdamsConjecture.GeneratorDegree.FiberFraming.MovingFrameEvaluation
public import StableAdams.AlgebraicTopology.AdamsConjecture.RankOne.FrameTransport.FramePathLifting
import StableAdams.AlgebraicTopology.SphericalFibration.Principalization.EquivalenceSubspace.OrbitMap
import StableAdams.AlgebraicTopology.AdamsConjecture.RankOne.FrameTransport.FrameCurve
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory Simplicial Topology StableAdams.SectionedFibrationClassification StableAdams.ConnectiveComplexKTheory.GammaSpaceRigidSections StableAdams.ConnectiveComplexKTheory.Principalization
open StableAdams.SectionedFibrationClassification.CBar StableAdams.ArithmeticFractureSquare.RigidReedyU.Constr
open StableAdams.ArithmeticFractureSquare.CompactTest StableAdams.ArithmeticFractureSquare.Serre
open scoped unitInterval

noncomputable section
universe u

namespace StableAdams.RankOneFiberDegree

variable (A : RigSObj.{u}) (X : SmashPow.PtSSet.{u}) (J : Vec 1)

private abbrev Y := rankOneFactors X J
private abbrev D := replacementDiagram A J ⋙ SSet.toTop
private abbrev P := PE (Y X J) (D A J)

variable (H : RigidHyp (Y X J) (D A J)) (b : Bse (D A J)) (f r : P A X J)
  (hf : bP (Y X J) (D A J) f = b) (hr : bP (Y X J) (D A J) r = b)

private abbrev atBase (s : P A X J) (hs : bP (Y X J) (D A J) s = b) (i : Fin 1) :=
  initialFrameMap (ContinuousMap.const I b) s hs i

def rankOneF3_vertical_label
    (inverse : ∀ i : Fin 1, C(Fib (D A J) (sing i) b, (Y X J).Y i))
    (hi : ∀ i, IsPtdHE (inverse i) (secF (D A J) (sing i) b) ((Y X J).y₀ i)) :
    GK (Y X J) :=
  WithGeneratedByTopology.equiv.symm
    ⟨fun i =>
      let m := (inverse i).comp (atBase A X J b r hr i)
      ⟨m, m.continuous.continuousGeneratedBy⟩,
      fun i => (initialFrameMap_pointed (ContinuousMap.const I b) r hr i).comp (hi i)⟩

theorem rankOneF3_vertical_label_apply
    (inverse : ∀ i : Fin 1, C(Fib (D A J) (sing i) b, (Y X J).Y i))
    (hi : ∀ i, IsPtdHE (inverse i) (secF (D A J) (sing i) b) ((Y X J).y₀ i))
    (i : Fin 1) (y : (Y X J).Y i) :
    gt (rankOneF3_vertical_label A X J b r hr inverse hi) i y =
      inverse i (atBase A X J b r hr i y) := rfl

variable (w : ∀ i : Fin 1, C(Fib (D A J) (sing i) b, (Y X J).Y i))
  (K : ∀ i : Fin 1, ((atBase A X J b f hf i).comp (w i)).HomotopyRel
    (ContinuousMap.id _) {secF (D A J) (sing i) b})
  (g : GK (Y X J))
  (hg : ∀ (i : Fin 1) (y : (Y X J).Y i), gt g i y = w i (atBase A X J b r hr i y))

include H hg in
theorem rankOneF3_vertical_correction :
    ∃ v : C(I, P A X J),
      v 0 = actP g f ∧ v 1 = r ∧
      (∀ t, bP (Y X J) (D A J) (v t) = b) ∧
      (∀ (i : Fin 1) (y : (Y X J).Y i) (t : I),
        (WithGeneratedByTopology.equiv (v t)).1.1 (sing i) (ins (Y X J) i y) =
          ((K i).toContinuousMap (t, atBase A X J b r hr i y)).val) ∧
      (let lift : C(ULift.{u} I, I) := ⟨ULift.down, continuous_uliftDown⟩
       TopCat.toSSet.map (TopCat.ofHom (v.comp lift)) ≫ rankOneF3_moving_frame A X J ≫
         (rigidEvalNat (RF.obj A) X J).app (zeroRS 1) =
       TopCat.toSSet.map (TopCat.ofHom (ContinuousMap.const (ULift.{u} I) b))) := by
  let β := ContinuousMap.const I b
  let L (i : Fin 1) : C((Y X J).Y i × I, (D A J).obj (sing i)) :=
    ⟨fun z => ((K i).toContinuousMap (z.2, atBase A X J b r hr i z.1)).val,
      continuous_subtype_val.comp ((K i).continuous.comp
        (continuous_snd.prodMk ((atBase A X J b r hr i).continuous.comp continuous_fst)))⟩
  have hL : ∀ i z, pr (D A J) (sing i) (L i z) = β z.2 :=
    fun i z => ((K i).toContinuousMap (z.2, atBase A X J b r hr i z.1)).property
  have hs : ∀ i t, L i ((Y X J).y₀ i, t) = sec (D A J) (sing i) (β t) := by
    intro i t
    change ((K i).toContinuousMap (t, atBase A X J b r hr i ((Y X J).y₀ i))).val = _
    rw [(initialFrameMap_pointed β r hr i).1]
    exact congrArg Subtype.val ((K i).eq_snd t rfl)
  have hw : ∀ i t, IsPtdHE (famAt β (L i) (hL i) t) ((Y X J).y₀ i)
      (secF (D A J) (sing i) (β t)) := by
    intro i t
    have he : famAt β (L i) (hL i) t = (slice (K i).toHomotopy t).comp
        (atBase A X J b r hr i) := rfl
    rw [he]
    exact (initialFrameMap_pointed β r hr i).comp (isPtdHE_slice (K i) t)
  let v := frameCurve β L hL hs hw H
  refine ⟨v, ?_, ?_, frameCurve_base β L hL hs hw H, ?_, ?_⟩
  · apply frame_ext
    · exact (frameCurve_base β L hL hs hw H 0).trans (hf.symm.trans (bF_actNat g _).symm)
    · intro i y
      rw [frameCurve_singleton β L hL hs hw H, actP_singleton]
      change ((K i).toContinuousMap (0, atBase A X J b r hr i y)).val = _
      exact (congrArg Subtype.val ((K i).apply_zero _)).trans
        (congrArg (fun z => (atBase A X J b f hf i z).val) (hg i y).symm)
  · apply frame_ext
    · exact (frameCurve_base β L hL hs hw H 1).trans hr.symm
    · intro i y
      rw [frameCurve_singleton β L hL hs hw H]
      change ((K i).toContinuousMap (1, atBase A X J b r hr i y)).val = _
      exact congrArg Subtype.val ((K i).apply_one _)
  · intro i y t
    exact frameCurve_singleton β L hL hs hw H t i y
  · exact rankOneF3_evaluate_transport_restriction A X J v β (frameCurve_base β L hL hs hw H)

end StableAdams.RankOneFiberDegree
