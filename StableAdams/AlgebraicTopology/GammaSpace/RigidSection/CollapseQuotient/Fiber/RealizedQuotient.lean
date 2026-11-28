module

public import StableAdams.AlgebraicTopology.GammaSpace.RigidSection.CollapseQuotient.Fiber.CollapseHomeomorph
public import StableAdams.AlgebraicTopology.GammaSpace.RigidSection.CollapseQuotient.Fiber.VertexFiber
public import StableAdams.AlgebraicTopology.GammaSpace.RigidSection.CollapseQuotient.SingularReplacement
public import StableAdams.AlgebraicTopology.SimplicialSet.Realization.SingularCounit.RetractivePushoutFiberCollapse
import StableAdams.AlgebraicTopology.GammaSpace.RigidSection.CollapseQuotient.Fiber.Carrier
import StableAdams.AlgebraicTopology.GammaSpace.RigidSection.CollapseQuotient.Fiber.SingularPieces
import StableAdams.AlgebraicTopology.SimplicialSet.Realization.ClosedEmbedding
import StableAdams.AlgebraicTopology.SimplicialSet.SharpMap.WeakPushoutExtension
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory Limits Simplicial Set Topology
open StableAdams.GammaSpaceHomotopyTheory StableAdams.SimplicialSpaceRealization StableAdams.ArithmeticFractureSquare.NDR StableAdams.ConnectiveComplexKTheory.GammaSpaceRigidSections
open StableAdams.SectionedFibrationClassification StableAdams.SectionedFibrationClassification.RigidSubset StableAdams.ArithmeticFractureSquare.GenericRetractiveQuotient
open StableAdams.ArithmeticFractureSquare.StrictFibreGluing StableAdams.ArithmeticFractureSquare.SharpRetractive
open StableAdams.ArithmeticFractureSquare.SerreSingularTransport

noncomputable section
universe u

namespace StableAdams.ArithmeticFractureSquare.CanonicalFibreSource

variable {m n : ℕ} (F : RS m ⥤ SSet.{u})
  (d : FinPt.of m ⟶ FinPt.of n) (I : Vec m) (U : RS m)

def quotientDiagram : Diagram.{u} where
  L := SSet.toTop.obj (collapseUnion F d I U : SSet.{u})
  E := SSet.toTop.obj (F.obj U)
  B := SSet.toTop.obj (F.obj (zeroRS m))
  Q := SSet.toTop.obj (quotient F d I U)
  i := SSet.toTop.map (collapseUnion F d I U).ι
  r := SSet.toTop.map (unionProjection F d I U)
  q := SSet.toTop.map (quotientMap F d I U)
  s := SSet.toTop.map (quotientSection F d I U)
  pE := SSet.toTop.map (projection F U)
  pQ := SSet.toTop.map (quotientProjection F d I U)
  pushout := (IsPushout.of_hasPushout (collapseUnion F d I U).ι
    (unionProjection F d I U)).map SSet.toTop
  q_proj := by rw [← Functor.map_comp, quotientMap_projection]
  s_proj := by rw [← Functor.map_comp, quotientSection_projection, CategoryTheory.Functor.map_id]

instance : T2Space (quotientDiagram F d I U).B := Hausdorff.t2Space _

theorem quotientDiagram_injective : Function.Injective (quotientDiagram F d I U).i :=
  (ClosedMono.isClosedEmbedding_toTop_map (collapseUnion F d I U).ι).injective

abbrev RealizedQuotientFibre (b : SSet.toTop.obj (F.obj (zeroRS m))) :=
  {x : SSet.toTop.obj (quotient F d I U) //
    SSet.toTop.map (quotientProjection F d I U) x = b}

def quotientFibreHomeo (b : SSet.toTop.obj (F.obj (zeroRS m))) :
    pushP (collapseAttach
      {x : SSet.toTop.obj (F.obj U) // SSet.toTop.map (projection F U) x = b}
      {x | x.1 ∈ realizedCarrier (collapseUnion F d I U)}) ≃ₜ
      RealizedQuotientFibre F d I U b :=
  fibrePushoutHomeo (quotientDiagram F d I U) b (quotientDiagram_injective F d I U)

theorem quotientFibreHomeo_left (b : SSet.toTop.obj (F.obj (zeroRS m)))
    (x : {x : SSet.toTop.obj (F.obj U) // SSet.toTop.map (projection F U) x = b}) :
    (quotientFibreHomeo F d I U b (Pushout.inB _ x)).1 =
      SSet.toTop.map (quotientMap F d I U) x.1 :=
  fibrePushoutHomeo_left (quotientDiagram F d I U) b (quotientDiagram_injective F d I U) x

theorem quotientFibreHomeo_point (b : SSet.toTop.obj (F.obj (zeroRS m))) :
    (quotientFibreHomeo F d I U b (Pushout.inX _ PUnit.unit)).1 =
      SSet.toTop.map (quotientSection F d I U) b :=
  fibrePushoutHomeo_point (quotientDiagram F d I U) b (quotientDiagram_injective F d I U)

theorem singularCollapseCarrier :
    realizedCarrier (collapseUnion (singularDiagram F) d I U) =
      (collapseIdx d I U).sup (fun c =>
        singularCarrier (SSet.toTop.obj (F.obj U)) (realizedCarrier (piece F U c))) := by
  rw [collapseUnion, realizedCarrier_finset_sup]
  apply Finset.sup_congr rfl
  intro c hc
  rw [singular_piece F U c (mem_collapseIdx d I U hc)]
  rfl

variable (b : SSet.toTop.obj (F.obj (zeroRS m)))

abbrev originalPieceFibre (c : Finset (Fin (m + 1))) :
    Set (fiberTop (SSet.toTop.map (projection F U)) b) :=
  (fiberTopι (SSet.toTop.map (projection F U)) b) ⁻¹' realizedCarrier (piece F U c)

theorem singularCollapse_preimage :
    pointFibreHomeo (SSet.toTop.map (projection F U)) b ⁻¹'
      {x | x.1 ∈ realizedCarrier (collapseUnion (singularDiagram F) d I U)} =
      sourceUnion (fiberTop (SSet.toTop.map (projection F U)) b)
        (collapseIdx d I U) (originalPieceFibre F U b) := by
  rw [singularCollapseCarrier]
  change pointFibreHomeo (SSet.toTop.map (projection F U)) b ⁻¹'
    (Subtype.val ⁻¹' (collapseIdx d I U).sup
      (fun c => singularCarrier _ (realizedCarrier (piece F U c)))) = _
  have h : Subtype.val ⁻¹' (collapseIdx d I U).sup
      (fun c => singularCarrier (SSet.toTop.obj (F.obj U)) (realizedCarrier (piece F U c))) =
      (collapseIdx d I U).sup
        (vertexCarrier (SSet.toTop.map (projection F U)) b ∘
          (fun c => realizedCarrier (piece F U c))) := by
    induction collapseIdx d I U using Finset.induction_on with
    | empty => rfl
    | insert c s hc ih =>
      rw [Finset.sup_insert, Finset.sup_insert]
      change Subtype.val ⁻¹' (singularCarrier _ (realizedCarrier (piece F U c)) ∪
        s.sup (fun c => singularCarrier _ (realizedCarrier (piece F U c)))) = _
      rw [Set.preimage_union, ih]
      rfl
  rw [h, pointFibreHomeo_finite_carrier]
  rfl

def singularQuotientSourceHomeo :
    pushP (collapseAttach
      (SSet.toTop.obj (TopCat.toSSet.obj (fiberTop (SSet.toTop.map (projection F U)) b)))
      (sourceUnion (fiberTop (SSet.toTop.map (projection F U)) b)
        (collapseIdx d I U) (originalPieceFibre F U b))) ≃ₜ
      RealizedQuotientFibre (singularDiagram F) d I U
        (RealizationPiZero.vertex (baseVertex F b)) :=
  (collapseHomeo (pointFibreHomeo (SSet.toTop.map (projection F U)) b)
    (sourceUnion (fiberTop (SSet.toTop.map (projection F U)) b)
      (collapseIdx d I U) (originalPieceFibre F U b))
    ({x | x.1 ∈ realizedCarrier (collapseUnion (singularDiagram F) d I U)} :
      Set (VertexFibre (SSet.toTop.map (projection F U)) b))
    (fun x => (Set.ext_iff.1 (singularCollapse_preimage F d I U b) x).symm)).trans
      (quotientFibreHomeo (singularDiagram F) d I U
        (RealizationPiZero.vertex (baseVertex F b)))

theorem singularQuotientSourceHomeo_left
    (x : SSet.toTop.obj (TopCat.toSSet.obj (fiberTop (SSet.toTop.map (projection F U)) b))) :
    (singularQuotientSourceHomeo F d I U b (Pushout.inB _ x)).1 =
      SSet.toTop.map (quotientMap (singularDiagram F) d I U)
        (SSet.toTop.map (TopCat.toSSet.map
          (fiberTopι (SSet.toTop.map (projection F U)) b)) x) := by
  change (quotientFibreHomeo (singularDiagram F) d I U _
    (Pushout.inB _ (pointFibreHomeo _ _ x))).1 = _
  rw [quotientFibreHomeo_left, pointFibreHomeo_val]

theorem singularQuotientSourceHomeo_point :
    (singularQuotientSourceHomeo F d I U b (Pushout.inX _ PUnit.unit)).1 =
      SSet.toTop.map (quotientSection (singularDiagram F) d I U)
        (RealizationPiZero.vertex (baseVertex F b)) := by
  exact quotientFibreHomeo_point (singularDiagram F) d I U _

end StableAdams.ArithmeticFractureSquare.CanonicalFibreSource
