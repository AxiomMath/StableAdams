module

public import StableAdams.AlgebraicTopology.SphericalFibration.Principalization.Hypotheses
public import StableAdams.Topology.Homotopy.SerreFibration.PathInvariance
public import StableAdams.AlgebraicTopology.SphericalFibration.Principalization.SingletonDiagram.SingletonTuples
public import StableAdams.AlgebraicTopology.SphericalFibration.SectionedFibration.Principalization.ReedyRealization
import StableAdams.AlgebraicTopology.AdamsConjecture.RankOne.FrameTransport.FrameCurve
import StableAdams.AlgebraicTopology.SphericalFibration.SectionedFibration.Principalization.PathFiberEquivalence
import StableAdams.Tactic.Extensions

@[expose] public section

open Simplicial
open CategoryTheory Set Topology StableAdams.SectionedFibrationClassification StableAdams.ArithmeticFractureSquare.CompactTest
open StableAdams.ConnectiveComplexKTheory.Principalization StableAdams.ArithmeticFractureSquare.Serre
open StableAdams.RigidSubsetReedyRealization
open scoped unitInterval

noncomputable section
universe u

namespace StableAdams.RankOneFiberDegree

variable {Yf : CWFactors.{u} 1} {E : Rig 1 ⥤ TopCat.{u}}

def initialFrameMap (β : C(I, Bse E)) (p : PE Yf E) (hb : bP Yf E p = β 0)
    (i : Fin 1) : C(Yf.Y i, Fib E (sing i) (β 0)) :=
  ⟨fun y ↦ ⟨(WithGeneratedByTopology.equiv p).1.1 (sing i) (ins Yf i y),
      (pr_eval (WithGeneratedByTopology.equiv p).1 (sing i) (ins Yf i y)).trans hb⟩,
    ((toCM ((WithGeneratedByTopology.equiv p).1.1 (sing i))).continuous.comp
      (continuous_ins Yf i)).subtype_mk _⟩

theorem initialFrameMap_pointed (β : C(I, Bse E)) (p : PE Yf E)
    (hb : bP Yf E p = β 0) (i : Fin 1) :
    IsPtdHE (initialFrameMap β p hb i) (Yf.y₀ i) (secF E (sing i) (β 0)) :=
  isPtdHE_fib_congr _ (sing i) hb (sComp (WithGeneratedByTopology.equiv p).1 i)
    (initialFrameMap β p hb i) (fun _ ↦ rfl)
    ((isPtdHE_ins i).comp ((WithGeneratedByTopology.equiv p).2 (sing i)))

theorem realized_transport_frame_path (F : Rig 1 ⥤ SSet.{u})
    (H : RigidHyp Yf (F ⋙ SSet.toTop)) (β : C(I, Bse (F ⋙ SSet.toTop)))
    (p : PE Yf (F ⋙ SSet.toTop)) (hb : bP Yf (F ⋙ SSet.toTop) p = β 0) :
    ∃ (T : ∀ i : Fin 1, C(Fib (F ⋙ SSet.toTop) (sing i) (β 0) × I, |F.obj (sing i)|))
      (hT : ∀ i q, pr (F ⋙ SSet.toTop) (sing i) (T i q) = β q.2),
      (∀ i x, T i (x, 0) = x.val) ∧
      (∀ i t, T i (secF (F ⋙ SSet.toTop) (sing i) (β 0), t) =
        sec (F ⋙ SSet.toTop) (sing i) (β t)) ∧
      (∀ i t, IsPtdHE (famAt β (T i) (hT i) t)
        (secF (F ⋙ SSet.toTop) (sing i) (β 0))
        (secF (F ⋙ SSet.toTop) (sing i) (β t))) ∧
      ∃ c : C(I, PE Yf (F ⋙ SSet.toTop)),
        (∀ t, bP Yf (F ⋙ SSet.toTop) (c t) = β t) ∧ c 0 = p ∧
        ∀ (i : Fin 1) (t : I) (y : Yf.Y i),
          (WithGeneratedByTopology.equiv (c t)).1.1 (sing i) (ins Yf i y) =
            T i (initialFrameMap β p hb i y, t) := by
  classical
  choose T hT h0 hs hw using fun i : Fin 1 ↦
    realized_path_pointed_equivalences F (sing i) (H.ser (sing i)) β
  let L : ∀ i : Fin 1, C(Yf.Y i × I, |F.obj (sing i)|) := fun i ↦
    (T i).comp ((initialFrameMap β p hb i).prodMap (ContinuousMap.id I))
  have hL : ∀ i q, pr (F ⋙ SSet.toTop) (sing i) (L i q) = β q.2 :=
    fun i q ↦ hT i (initialFrameMap β p hb i q.1, q.2)
  have hLs : ∀ i t, L i (Yf.y₀ i, t) = sec (F ⋙ SSet.toTop) (sing i) (β t) := by
    intro i t
    change T i (initialFrameMap β p hb i (Yf.y₀ i), t) = _
    rw [(initialFrameMap_pointed β p hb i).1]
    exact hs i t
  have hLw : ∀ i t, IsPtdHE (famAt β (L i) (hL i) t)
      (Yf.y₀ i) (secF (F ⋙ SSet.toTop) (sing i) (β t)) := by
    intro i t
    exact (initialFrameMap_pointed β p hb i).comp (hw i t)
  let c := frameCurve β L hL hLs hLw H
  refine ⟨T, hT, h0, hs, hw, c, frameCurve_base β L hL hLs hLw H, ?_, ?_⟩
  · apply frame_ext
    · exact (frameCurve_base β L hL hLs hLw H 0).trans hb.symm
    · intro i y
      rw [frameCurve_singleton]
      exact h0 i (initialFrameMap β p hb i y)
  · intro i t y
    exact frameCurve_singleton β L hL hLs hLw H t i y

end StableAdams.RankOneFiberDegree
