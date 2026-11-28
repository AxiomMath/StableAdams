module

public import StableAdams.AlgebraicTopology.SphericalFibration.SectionedFibration.SmashFiber.InclusionRange
public import StableAdams.AlgebraicTopology.SimplicialSet.Realization.SingularCounit.HEPSystem
import StableAdams.AlgebraicTopology.SphericalFibration.SectionedFibration.CollapseQuotient.PieceIntersection
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory Set Topology StableAdams.SectionedFibrationClassification
open StableAdams.SectionedFibrationClassification.RigidSubset StableAdams.ConnectiveComplexKTheory.Principalization
open StableAdams.ArithmeticFractureSquare.StrictFibreGluing

noncomputable section
universe u

namespace StableAdams.SectionedSmashFibration

variable {n : ℕ} (D : Rig n ⥤ TopCat.{u}) (U : Rig n)

def piece (c : Finset (Fin (n + 1))) : Set (D.obj U) :=
  if h : (0 : Fin (n + 1)) ∈ c ∧ c ⊆ U.carrier then
    rangeIncl D (S := (⟨c, h.1⟩ : Rig n)) h.2
  else ∅

theorem piece_of (c : Finset (Fin (n + 1))) (h0 : (0 : Fin (n + 1)) ∈ c)
    (hc : c ⊆ U.carrier) :
    piece D U c = rangeIncl D (S := (⟨c, h0⟩ : Rig n)) hc :=
  dite_eq_left ⟨h0, hc⟩

theorem inf_piece {t : Finset (Finset (Fin (n + 1)))} (hn : t.Nonempty) :
    (∀ c ∈ t, (0 : Fin (n + 1)) ∈ c ∧ c ⊆ U.carrier) →
      t.inf (piece D U) = piece D U (t.inf id) := by
  refine Finset.Nonempty.cons_induction (motive := fun t _ =>
    (∀ c ∈ t, (0 : Fin (n + 1)) ∈ c ∧ c ⊆ U.carrier) →
      t.inf (piece D U) = piece D U (t.inf id)) ?_ ?_ hn
  · intro a _
    simp
  · intro a s ha hs ih hall
    have hs' : ∀ c ∈ s, (0 : Fin (n + 1)) ∈ c ∧ c ⊆ U.carrier :=
      fun c hc => hall c (Finset.mem_cons.2 (Or.inr hc))
    have haa := hall a (Finset.mem_cons_self a s)
    rw [Finset.cons_eq_insert, Finset.inf_insert, Finset.inf_insert, ih hs']
    have h0 := StableAdams.ArithmeticFractureSquare.RigidGLSphereBundle.inf_mem_zero (t := s) fun c hc => (hs' c hc).1
    have hU := StableAdams.ArithmeticFractureSquare.RigidGLSphereBundle.inf_sub U hs fun c hc => (hs' c hc).2
    rw [piece_of D U a haa.1 haa.2, piece_of D U _ h0 hU]
    change rangeIncl D haa.2 ∩ rangeIncl D hU = _
    rw [rangeIncl_inter]
    exact (piece_of D U _ (Finset.mem_inter.2 ⟨haa.1, h0⟩)
        (Finset.inter_subset_left.trans haa.2)).symm

variable {D} {E : Rig n ⥤ TopCat.{u}} (η : D ⟶ E)
  (C : Finset (Finset (Fin (n + 1))))
  (hC : ∀ c ∈ C, (0 : Fin (n + 1)) ∈ c ∧ c ⊆ U.carrier)

include hC in
theorem weakOn_union
    (HD : HEPSystem (D.obj U)) (HE : HEPSystem (E.obj U))
    (hD : ∀ c ∈ C, piece D U c ∈ HD.good)
    (hE : ∀ c ∈ C, piece E U c ∈ HE.good)
    (hη : ∀ V : Rig n, V.carrier ⊆ U.carrier →
      StableAdams.GammaSpaceHomotopyTheory.IsWeakHomotopyEquivalence (η.app V).hom) :
    WeakOn (η.app U).hom (C.sup (piece D U)) (C.sup (piece E U)) := by
  refine weakOn_finset_sup (η.app U).hom HD HE C (piece D U) (piece E U) hD hE ?_
  intro t ht hn
  have hall : ∀ c ∈ t, (0 : Fin (n + 1)) ∈ c ∧ c ⊆ U.carrier :=
    fun c hc => hC c (ht hc)
  rw [inf_piece D U hn hall, inf_piece E U hn hall]
  have h0 := StableAdams.ArithmeticFractureSquare.RigidGLSphereBundle.inf_mem_zero (t := t) fun c hc => (hall c hc).1
  have hU := StableAdams.ArithmeticFractureSquare.RigidGLSphereBundle.inf_sub U hn fun c hc => (hall c hc).2
  rw [piece_of D U _ h0 hU, piece_of E U _ h0 hU]
  exact weakOn_rangeIncl η hU (hη _ hU)

include hC in
theorem union_mapsTo :
    MapsTo (η.app U) (C.sup (piece D U)) (C.sup (piece E U)) := by
  have hle : C.sup (piece D U) ⊆ (η.app U) ⁻¹' C.sup (piece E U) := by
    refine Finset.sup_le fun c hc => ?_
    intro x hx
    have hh := hC c hc
    rw [piece_of D U c hh.1 hh.2] at hx
    have hy : η.app U x ∈ piece E U c := by
      rw [piece_of E U c hh.1 hh.2]
      exact mapsTo_rangeIncl η hh.2 hx
    exact (show piece E U c ⊆ C.sup (piece E U) from Finset.le_sup hc) hy
  exact hle

def unionMap : C({x : D.obj U // x ∈ C.sup (piece D U)},
    {x : E.obj U // x ∈ C.sup (piece E U)}) :=
  StableAdams.ArithmeticFractureSquare.StrictFibreGluing.restrict (η.app U).hom (union_mapsTo U η C hC)

theorem unionMap_val (x : {x : D.obj U // x ∈ C.sup (piece D U)}) :
    (unionMap U η C hC x).1 = η.app U x.1 := rfl

theorem unionMap_weak
    (HD : HEPSystem (D.obj U)) (HE : HEPSystem (E.obj U))
    (hD : ∀ c ∈ C, piece D U c ∈ HD.good)
    (hE : ∀ c ∈ C, piece E U c ∈ HE.good)
    (hη : ∀ V : Rig n, V.carrier ⊆ U.carrier →
      StableAdams.GammaSpaceHomotopyTheory.IsWeakHomotopyEquivalence (η.app V).hom) :
    StableAdams.GammaSpaceHomotopyTheory.IsWeakHomotopyEquivalence (unionMap U η C hC) := by
  obtain ⟨h, hw⟩ := weakOn_union U η C hC HD HE hD hE hη
  exact hw

end StableAdams.SectionedSmashFibration
