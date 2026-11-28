module

public import StableAdams.AlgebraicTopology.AdamsConjecture.RankOne.FrameTransport.InverseCoordinates
public import StableAdams.Topology.MappingSpace.PathComponents
public import StableAdams.Topology.Homotopy.SerreFibration.PathInvariance
public import StableAdams.AlgebraicTopology.SphericalFibration.Principalization.SingletonDiagram.SingletonTuplesFibration
public import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory Set Topology StableAdams.SectionedFibrationClassification StableAdams.ArithmeticFractureSquare.CompactTest
open StableAdams.ConnectiveComplexKTheory.Principalization StableAdams.ArithmeticFractureSquare.Serre
open scoped unitInterval

noncomputable section
universe u

namespace StableAdams.RankOneFiberDegree

variable {Yf : CWFactors.{u} 1} {E : Rig 1 ⥤ TopCat.{u}}
  [∀ S, IsGeneratedBy tests.{u} (E.obj S)]

def singletonCurve (L : ∀ i : Fin 1, C(Yf.Y i × I, E.obj (sing i))) (i : Fin 1) :
    C(I, kHom.{u} (Yf.Y i) (E.obj (sing i))) :=
  expEquiv ⟨fun z ↦ L i (WithGeneratedByTopology.equiv z),
    (L i).continuous.comp WithGeneratedByTopology.continuous_equiv⟩

variable (β : C(I, Bse E)) (L : ∀ i : Fin 1, C(Yf.Y i × I, E.obj (sing i)))
  (hL : ∀ i q, pr E (sing i) (L i q) = β q.2)
  (hs : ∀ i t, L i (Yf.y₀ i, t) = sec E (sing i) (β t))

def tupleCurve : C(I, Tup Yf E) :=
  ⟨fun t ↦ WithGeneratedByTopology.equiv.symm
      ⟨(β t, fun i ↦ WithGeneratedByTopology.equiv (singletonCurve L i t)),
        fun i y ↦ hL i (y, t), fun i ↦ hs i t⟩,
    StableAdams.ArithmeticFractureSquare.CompactTest.continuous_symm_comp
      (Continuous.subtype_mk (β.continuous.prodMk (continuous_pi fun i ↦
        WithGeneratedByTopology.continuous_equiv.comp (singletonCurve L i).continuous)) _)⟩

omit [∀ S, IsGeneratedBy tests.{u} (E.obj S)] in
theorem tupleCurve_singleton (t : I) (i : Fin 1) (y : Yf.Y i) :
    fSing (ofTup (WithGeneratedByTopology.equiv (tupleCurve β L hL hs t))) i y =
      L i (y, t) := by
  change L i (coord Yf (ins Yf i y) (ci i), t) = _
  rw [coord_ins_ci]

variable (hw : ∀ i t, IsPtdHE (famAt β (L i) (hL i) t)
  (Yf.y₀ i) (secF E (sing i) (β t)))

def equivalenceCurve : C(I, QK Yf E) :=
  ⟨fun t ↦ WithGeneratedByTopology.equiv.symm
      ⟨ofTup (WithGeneratedByTopology.equiv (tupleCurve β L hL hs t)), fun i ↦ by
        have he : fSingF (ofTup (WithGeneratedByTopology.equiv
            (tupleCurve β L hL hs t))) i = famAt β (L i) (hL i) t := by
          ext y
          exact tupleCurve_singleton β L hL hs t i y
        rw [he]
        exact hw i t⟩,
    StableAdams.ArithmeticFractureSquare.CompactTest.continuous_symm_comp
      ((continuous_ofTup.comp (tupleCurve β L hL hs).continuous).subtype_mk _)⟩

def frameCurve (H : RigidHyp Yf E) : C(I, PE Yf E) :=
  ((frameHomeo H).symm : C(QK Yf E, PE Yf E)).comp (equivalenceCurve β L hL hs hw)

theorem frameCurve_base (H : RigidHyp Yf E) (t : I) :
    bP Yf E (frameCurve β L hL hs hw H t) = β t :=
  frameHomeo_inverse_base H _

theorem frameCurve_singleton (H : RigidHyp Yf E) (t : I) (i : Fin 1) (y : Yf.Y i) :
    (WithGeneratedByTopology.equiv (frameCurve β L hL hs hw H t)).1.1
      (sing i) (ins Yf i y) = L i (y, t) :=
  (frameHomeo_inverse_singleton H _ i y).trans (tupleCurve_singleton β L hL hs t i y)

end StableAdams.RankOneFiberDegree
