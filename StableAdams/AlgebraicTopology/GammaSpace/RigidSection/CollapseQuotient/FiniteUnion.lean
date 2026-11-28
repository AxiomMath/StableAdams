module

public import StableAdams.AlgebraicTopology.GammaSpace.RigidSection.CollapseQuotient.SharpOnUnion
public import StableAdams.AlgebraicTopology.SimplicialSet.Realization.SingularCounit.RetractivePushoutFiberCollapse
import StableAdams.AlgebraicTopology.SimplicialSet.Realization.ClosedEmbedding
import StableAdams.AlgebraicTopology.SimplicialSet.SharpMap.WeakPushoutExtension
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory Limits Simplicial Topology
open StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.StrictSequentialSpectrumModel StableAdams.ConnectiveComplexKTheory.GammaSpaceRigidSections
open StableAdams.SectionedFibrationClassification StableAdams.SectionedFibrationClassification.RigidSubset
open StableAdams.ArithmeticFractureSquare.SharpRetractive StableAdams.ArithmeticFractureSquare.StrictFibreGluing
open StableAdams.ArithmeticFractureSquare.GenericRetractiveQuotient StableAdams.ArithmeticFractureSquare.NDR StableAdams.SimplicialSpaceRealization
open scoped Classical

noncomputable section
universe u

namespace StableAdams.ArithmeticFractureSquare.FiniteRigidQuotient

variable {m : ℕ} (F : RS m ⥤ SSet.{u}) (U : RS m)
  (s : Finset (Finset (Fin (m + 1))))

def union : (F.obj U).Subcomplex := s.sup (piece F U)

abbrev unionProjection : (union F U s : SSet.{u}) ⟶ F.obj (zeroRS m) :=
  (union F U s).ι ≫ projection F U

abbrev quotient : SSet.{u} := pushout (union F U s).ι (unionProjection F U s)
abbrev quotientMap : F.obj U ⟶ quotient F U s := pushout.inl _ _
abbrev quotientSection : F.obj (zeroRS m) ⟶ quotient F U s := pushout.inr _ _

def quotientProjection : quotient F U s ⟶ F.obj (zeroRS m) :=
  pushout.desc (projection F U) (𝟙 _) (Category.comp_id _).symm

@[reassoc (attr := simp)]
theorem quotientMap_projection :
    quotientMap F U s ≫ quotientProjection F U s = projection F U :=
  pushout.inl_desc _ _ _

@[reassoc (attr := simp)]
theorem quotientSection_projection :
    quotientSection F U s ≫ quotientProjection F U s = 𝟙 _ :=
  pushout.inr_desc _ _ _

def diagram : Diagram.{u} where
  L := SSet.toTop.obj (union F U s : SSet.{u})
  E := SSet.toTop.obj (F.obj U)
  B := SSet.toTop.obj (F.obj (zeroRS m))
  Q := SSet.toTop.obj (quotient F U s)
  i := SSet.toTop.map (union F U s).ι
  r := SSet.toTop.map (unionProjection F U s)
  q := SSet.toTop.map (quotientMap F U s)
  s := SSet.toTop.map (quotientSection F U s)
  pE := SSet.toTop.map (projection F U)
  pQ := SSet.toTop.map (quotientProjection F U s)
  pushout := (IsPushout.of_hasPushout (union F U s).ι (unionProjection F U s)).map SSet.toTop
  q_proj := by rw [← Functor.map_comp, quotientMap_projection]
  s_proj := by rw [← Functor.map_comp, quotientSection_projection, CategoryTheory.Functor.map_id]

instance : T2Space (diagram F U s).B := Hausdorff.t2Space _

theorem diagram_injective : Function.Injective (diagram F U s).i :=
  (ClosedMono.isClosedEmbedding_toTop_map (union F U s).ι).injective

abbrev RealizedFibre (b : SSet.toTop.obj (F.obj (zeroRS m))) :=
  {x : SSet.toTop.obj (quotient F U s) // SSet.toTop.map (quotientProjection F U s) x = b}

def fibreHomeo (b : SSet.toTop.obj (F.obj (zeroRS m))) :
    pushP (collapseAttach
      {x : SSet.toTop.obj (F.obj U) // SSet.toTop.map (projection F U) x = b}
      {x | x.1 ∈ realizedCarrier (union F U s)}) ≃ₜ RealizedFibre F U s b :=
  fibrePushoutHomeo (diagram F U s) b (diagram_injective F U s)

theorem fibreHomeo_left (b : SSet.toTop.obj (F.obj (zeroRS m)))
    (x : {x : SSet.toTop.obj (F.obj U) // SSet.toTop.map (projection F U) x = b}) :
    (fibreHomeo F U s b (Pushout.inB _ x)).1 = SSet.toTop.map (quotientMap F U s) x.1 :=
  fibrePushoutHomeo_left (diagram F U s) b (diagram_injective F U s) x

end StableAdams.ArithmeticFractureSquare.FiniteRigidQuotient
