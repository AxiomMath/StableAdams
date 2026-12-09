module

public import StableAdams.AlgebraicTopology.SphericalFibration.SectionedFibration.SmashFiber.CoordinateSubcomplex
public import StableAdams.AlgebraicTopology.SimplicialSet.Realization.SingularCounit.CollapsedFiniteUnion
public import StableAdams.AlgebraicTopology.SphericalFibration.SectionedFibration.FiberDiagram
import StableAdams.Topology.CWComplex.Attachment.Basic
import StableAdams.Topology.CWComplex.HomotopyExtension.RelCWComplex
import StableAdams.AlgebraicTopology.SimplicialSet.Realization.Fiber.SubcomplexInclusion
import StableAdams.AlgebraicTopology.SimplicialSet.Realization.CompactFactorization
import StableAdams.AlgebraicTopology.SphericalFibration.SectionedFibration.SmashFiber.FiberHEPSystem
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory Set Topology StableAdams.SectionedFibrationClassification
open StableAdams.SectionedFibrationClassification.RigidSubset StableAdams.ConnectiveComplexKTheory.Principalization
open StableAdams.ArithmeticFractureSquare.StrictFibreGluing StableAdams.ArithmeticFractureSquare.NDR
open StableAdams.SimplicialSpaceRealization

noncomputable section
universe u

namespace StableAdams.SectionedSmashFibration

theorem cwSystem_good_isClosedHEP {X : Type u} [TopologicalSpace X] [T2Space X]
    [CWComplex (univ : Set X)] {A : Set X} (h : A ∈ (cwSystem X).good) :
    IsClosedHEP.{u} A := by
  obtain ⟨D, rfl⟩ := h
  exact StableAdams.ArithmeticFractureSquare.CWHEP.isClosedHEP_of_homeomorph (Homeomorph.Set.univ X) rfl
    (StableAdams.ArithmeticFractureSquare.CWHEP.isClosedHEP_subcomplex D)

variable {n : ℕ} (Yf : CWFactors.{u} n) (F : Rig n ⥤ SSet.{u})
  (b : Bse (F ⋙ SSet.toTop)) (U : Rig n)
  (C : Finset (Finset (Fin (n + 1))))

theorem coordinate_union_isClosedHEP :
    IsClosedHEP.{u} (C.sup (piece (Ffun Yf) U)) :=
  cwSystem_good_isClosedHEP (X := Fobj Yf U) ((cwSystem (Fobj Yf U)).finset_sup C _
    fun c _ ↦ coordinate_piece_good Yf U c)

theorem fibre_union_isClosedHEP :
    IsClosedHEP.{u} (C.sup (piece (fibreDiagram (F ⋙ SSet.toTop) b) U)) := by
  obtain ⟨k, σ, w, hw, rfl⟩ := StableAdams.GammaSpaceHomotopyTheory.CompactFactor.exists_canon_point b
  let H := slicedSystem (F.map (retr0 U)) σ w hw
  have hgood : ∀ c : Finset (Fin (n + 1)),
      piece (fibreDiagram (F ⋙ SSet.toTop) (StableAdams.GammaSpaceHomotopyTheory.RealizationPiZero.simplex σ.1 w)) U c
        ∈ H.good := by
    intro c
    by_cases hc : (0 : Fin (n + 1)) ∈ c ∧ c ⊆ U.carrier
    · rw [piece_of _ _ _ hc.1 hc.2, fibre_rangeIncl, realized_rangeIncl]
      exact ⟨SSet.Subcomplex.range (F.map (incl hc.2)), rfl⟩
    · rw [piece, dite_eq_right hc]
      exact H.empty_mem
  obtain ⟨A, hA⟩ := H.finset_sup C _ (fun c _ ↦ hgood c)
  exact hA ▸ StableAdams.ArithmeticFractureSquare.SlicedSubcomplex.carrier_isClosedHEP _ _ _ A hw

variable (η : Ffun Yf ⟶ fibreDiagram (F ⋙ SSet.toTop) b)
  (hC : ∀ c ∈ C, (0 : Fin (n + 1)) ∈ c ∧ c ⊆ U.carrier)

abbrev coordinateQuotient :=
  pushP (collapseAttach (Fobj Yf U) (C.sup (piece (Ffun Yf) U)))

abbrev fibreQuotient :=
  pushP (collapseAttach (Fib (F ⋙ SSet.toTop) U b)
    (C.sup (piece (fibreDiagram (F ⋙ SSet.toTop) b) U)))

def quotientComparison : C(coordinateQuotient Yf U C, fibreQuotient F b U C) :=
  pushMap _ _ (ContinuousMap.id _) (η.app U).hom (union_mapsTo U η C hC) (fun _ ↦ rfl)

theorem quotientComparison_left (x : Fobj Yf U) :
    quotientComparison Yf F b U C η hC (Pushout.inB _ x) =
      Pushout.inB _ (η.app U x) := rfl

theorem quotientComparison_point (x : PUnit.{u + 1}) :
    quotientComparison Yf F b U C η hC (Pushout.inX _ x) =
      Pushout.inX _ x := rfl

theorem coordinate_fibre_union_weak
    (hη : ∀ V : Rig n, V.carrier ⊆ U.carrier →
      StableAdams.GammaSpaceHomotopyTheory.IsWeakHomotopyEquivalence (η.app V).hom) :
    StableAdams.GammaSpaceHomotopyTheory.IsWeakHomotopyEquivalence (unionMap U η C hC) := by
  obtain ⟨H, hH⟩ := exists_fibreSystem F b U
  exact unionMap_weak U η C hC (cwSystem (Fobj Yf U)) H
    (fun c _ ↦ coordinate_piece_good Yf U c) (fun c _ ↦ hH c) hη

theorem quotientComparison_weak
    (hη : ∀ V : Rig n, V.carrier ⊆ U.carrier →
      StableAdams.GammaSpaceHomotopyTheory.IsWeakHomotopyEquivalence (η.app V).hom) :
    StableAdams.GammaSpaceHomotopyTheory.IsWeakHomotopyEquivalence (quotientComparison Yf F b U C η hC) := by
  have hA := coordinate_union_isClosedHEP Yf U C
  have hB := fibre_union_isClosedHEP F b U C
  exact isWeak_pushMap _ _ (ContinuousMap.id _) (η.app U).hom (union_mapsTo U η C hC)
    (fun _ ↦ rfl) hA.1 hB.1 StableAdams.GammaSpaceHomotopyTheory.IsWeakHomotopyEquivalence.id
    (coordinate_fibre_union_weak Yf F b U C η hC hη) (hη U (Finset.Subset.refl _)) hA hB

end StableAdams.SectionedSmashFibration
