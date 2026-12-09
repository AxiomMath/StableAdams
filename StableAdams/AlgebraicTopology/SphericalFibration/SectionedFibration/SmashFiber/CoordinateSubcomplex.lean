module

public import StableAdams.AlgebraicTopology.SphericalFibration.SectionedFibration.SmashFiber.UnionMap
public import TauCeti.Topology.CWComplex.Classical.Subcomplex
import Mathlib.Tactic.Basify
import StableAdams.Topology.CWComplex.Classical.SubcomplexLattice
import StableAdams.AlgebraicTopology.SphericalFibration.Principalization.SingletonDiagram.CoordinateSubspace
import Std.Internal.Order.Automation
import Std.Tactic.BVDecide.Normalize.Prop
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory Set Topology StableAdams.SectionedFibrationClassification
open StableAdams.SectionedFibrationClassification.RigidSubset StableAdams.ConnectiveComplexKTheory.Principalization
open StableAdams.ArithmeticFractureSquare.StrictFibreGluing StableAdams.ArithmeticFractureSquare.CWCylinder

noncomputable section
universe u

namespace StableAdams.SectionedSmashFibration

def cwSystem (X : Type u) [TopologicalSpace X] [T2Space X]
    [CWComplex (univ : Set X)] : HEPSystem X where
  good := {S | ∃ A : CWComplex.Subcomplex (univ : Set X), (A : Set X) = S}
  empty_mem := ⟨⊥, rfl⟩
  union_mem := by
    rintro _ _ ⟨A, rfl⟩ ⟨B, rfl⟩
    exact ⟨A ⊔ B, rfl⟩
  inter_mem := by
    rintro _ _ ⟨A, rfl⟩ ⟨B, rfl⟩
    exact ⟨A ⊓ B, rfl⟩
  closed := by
    rintro _ ⟨A, rfl⟩
    exact A.closed
  relative := by
    rintro _ _ ⟨A, rfl⟩ ⟨B, rfl⟩
    have h := isClosedHEP_nested (E := A ⊓ B) (F := A) inf_le_left
    have he : {x : (A : Set X) | (x : X) ∈ ((A ⊓ B : CWComplex.Subcomplex univ) : Set X)} =
        Subtype.val ⁻¹' (B : Set X) := by
      ext x
      exact and_iff_right x.2
    rw [he] at h
    exact h

variable {n : ℕ} (Yf : CWFactors.{u} n) {S U : Rig n}

def coordinateSubcomplex (_h : S.carrier ⊆ U.carrier) :
    CWComplex.Subcomplex (univ : Set (Fobj Yf U)) :=
  StableAdams.GammaSpaceHomotopyTheory.RelativeCategoryHammocks.CWProduct.prodSubcomplex fun j : Crd U ↦
    if j.1.succ ∈ S.carrier then ⊤ else Yf.pt j.1

theorem coe_coordinateSubcomplex (h : S.carrier ⊆ U.carrier) :
    (coordinateSubcomplex Yf h : Set (Fobj Yf U)) = rangeIncl (Ffun Yf) h := by
  rw [coordinateSubcomplex, StableAdams.GammaSpaceHomotopyTheory.RelativeCategoryHammocks.CWProduct.coe_prodSubcomplex]
  change _ = Set.range (Fmap Yf (incl h))
  rw [range_Fmap_incl]
  ext x
  simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, true_implies, Set.mem_ofPred_eq]
  constructor
  · intro hx j hj
    simpa only [hj, ↓reduceIte, Yf.hpt, Set.mem_singleton_iff, coord] using hx j
  · intro hx j
    by_cases hj : j.1.succ ∈ S.carrier
    · simp only [hj, ↓reduceIte]
      exact Set.mem_univ _
    · simpa only [hj, ↓reduceIte, Yf.hpt, Set.mem_singleton_iff, coord] using hx j hj

theorem coordinate_piece_good (U : Rig n) (c : Finset (Fin (n + 1))) :
    piece (Ffun Yf) U c ∈ (cwSystem (Fobj Yf U)).good := by
  by_cases h : (0 : Fin (n + 1)) ∈ c ∧ c ⊆ U.carrier
  · rw [piece_of _ _ _ h.1 h.2]
    exact ⟨coordinateSubcomplex Yf h.2, coe_coordinateSubcomplex Yf h.2⟩
  · rw [piece, dite_eq_right h]
    exact (cwSystem (Fobj Yf U)).empty_mem

end StableAdams.SectionedSmashFibration
