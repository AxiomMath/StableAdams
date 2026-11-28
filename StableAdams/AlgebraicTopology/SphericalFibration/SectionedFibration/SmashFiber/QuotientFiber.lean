module

public import StableAdams.AlgebraicTopology.GammaSpace.RigidSection.CollapseQuotient.FiniteUnion
public import StableAdams.AlgebraicTopology.SphericalFibration.SectionedFibration.SmashFiber.QuotientComparison
import StableAdams.Topology.Homotopy.WeakHomotopyEquivalence.ProductCoproduct
import StableAdams.AlgebraicTopology.SphericalFibration.SectionedFibration.SmashFiber.FiberHEPSystem
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory Set Topology StableAdams.SectionedFibrationClassification
open StableAdams.SectionedFibrationClassification.RigidSubset StableAdams.ConnectiveComplexKTheory.Principalization
open StableAdams.ArithmeticFractureSquare.StrictFibreGluing StableAdams.ArithmeticFractureSquare.NDR StableAdams.SimplicialSpaceRealization

set_option backward.isDefEq.respectTransparency false

noncomputable section
universe u

namespace StableAdams.SectionedSmashFibration

variable {n : ℕ} (F : Rig n ⥤ SSet.{u}) (b : Bse (F ⋙ SSet.toTop)) (U : Rig n)
  (C : Finset (Finset (Fin (n + 1))))

theorem fibre_piece_carrier (c : Finset (Fin (n + 1))) :
    piece (fibreDiagram (F ⋙ SSet.toTop) b) U c =
      Subtype.val ⁻¹' realizedCarrier (StableAdams.ArithmeticFractureSquare.SharpRetractive.piece F U c) := by
  by_cases hc : (0 : Fin (n + 1)) ∈ c ∧ c ⊆ U.carrier
  · rw [piece_of _ _ _ hc.1 hc.2, StableAdams.ArithmeticFractureSquare.SharpRetractive.piece_of _ _ _ hc.1 hc.2,
      fibre_rangeIncl, realized_rangeIncl]
  · rw [piece, StableAdams.ArithmeticFractureSquare.SharpRetractive.piece, dite_eq_right hc, dite_eq_right hc,
      realizedCarrier_bot, Set.preimage_empty]

theorem fibre_union_carrier :
    C.sup (piece (fibreDiagram (F ⋙ SSet.toTop) b) U) =
      Subtype.val ⁻¹' realizedCarrier (StableAdams.ArithmeticFractureSquare.FiniteRigidQuotient.union F U C) := by
  rw [StableAdams.ArithmeticFractureSquare.FiniteRigidQuotient.union, realizedCarrier_finset_sup]
  induction C using Finset.induction_on with
  | empty => rfl
  | insert c s hc ih =>
    rw [Finset.sup_insert, Finset.sup_insert]
    change piece (fibreDiagram (F ⋙ SSet.toTop) b) U c ∪
      s.sup (piece (fibreDiagram (F ⋙ SSet.toTop) b) U) =
      (Subtype.val ⁻¹' (realizedCarrier (StableAdams.ArithmeticFractureSquare.SharpRetractive.piece F U c) ∪
        s.sup (fun c ↦ realizedCarrier (StableAdams.ArithmeticFractureSquare.SharpRetractive.piece F U c))) :
        Set (Fib (F ⋙ SSet.toTop) U b))
    rw [Set.preimage_union, fibre_piece_carrier, ih]

def collapseCongr {X : Type u} [TopologicalSpace X] {A B : Set X} (h : A = B) :
    pushP (collapseAttach X A) ≃ₜ pushP (collapseAttach X B) := by
  subst h
  exact Homeomorph.refl _

theorem collapseCongr_left {X : Type u} [TopologicalSpace X] {A B : Set X}
    (h : A = B) (x : X) :
    collapseCongr h (Pushout.inB _ x) = Pushout.inB _ x := by
  subst h
  rfl

def actualQuotientFibreHomeo :
    fibreQuotient F b U C ≃ₜ StableAdams.ArithmeticFractureSquare.FiniteRigidQuotient.RealizedFibre F U C b :=
  (collapseCongr (X := Fib (F ⋙ SSet.toTop) U b) (fibre_union_carrier F b U C)).trans
    (StableAdams.ArithmeticFractureSquare.FiniteRigidQuotient.fibreHomeo F U C b)

theorem actualQuotientFibreHomeo_left (x : Fib (F ⋙ SSet.toTop) U b) :
    (actualQuotientFibreHomeo F b U C (Pushout.inB _ x)).1 =
      SSet.toTop.map (StableAdams.ArithmeticFractureSquare.FiniteRigidQuotient.quotientMap F U C) x.1 := by
  change (StableAdams.ArithmeticFractureSquare.FiniteRigidQuotient.fibreHomeo F U C b
    (collapseCongr _ (Pushout.inB _ x))).1 = _
  rw [collapseCongr_left]
  exact StableAdams.ArithmeticFractureSquare.FiniteRigidQuotient.fibreHomeo_left F U C b x

variable (Yf : CWFactors.{u} n)
  (η : Ffun Yf ⟶ fibreDiagram (F ⋙ SSet.toTop) b)
  (hC : ∀ c ∈ C, (0 : Fin (n + 1)) ∈ c ∧ c ⊆ U.carrier)

def actualFibreComparison :
    C(coordinateQuotient Yf U C, StableAdams.ArithmeticFractureSquare.FiniteRigidQuotient.RealizedFibre F U C b) :=
  (actualQuotientFibreHomeo F b U C : C(_, _)).comp
    (quotientComparison Yf F b U C η hC)

theorem actualFibreComparison_left (x : Fobj Yf U) :
    (actualFibreComparison F b U C Yf η hC (Pushout.inB _ x)).1 =
      SSet.toTop.map (StableAdams.ArithmeticFractureSquare.FiniteRigidQuotient.quotientMap F U C) (η.app U x).1 :=
  actualQuotientFibreHomeo_left F b U C _

theorem actualFibreComparison_weak
    (hη : ∀ V : Rig n, V.carrier ⊆ U.carrier →
      StableAdams.GammaSpaceHomotopyTheory.IsWeakHomotopyEquivalence (η.app V).hom) :
    StableAdams.GammaSpaceHomotopyTheory.IsWeakHomotopyEquivalence (actualFibreComparison F b U C Yf η hC) :=
  (isWeak_of_homeomorph (actualQuotientFibreHomeo F b U C)).comp
    (quotientComparison_weak Yf F b U C η hC hη)

end StableAdams.SectionedSmashFibration
