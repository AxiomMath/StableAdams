module

public import StableAdams.AlgebraicTopology.SphericalFibration.SectionedFibration.CollapseQuotient.Basic
public import Mathlib.Combinatorics.Quiver.ReflQuiver
public import Mathlib.Order.CompletePartialOrder
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory Limits Simplicial StableAdams.GammaSpaceHomotopyTheory StableAdams.SectionedFibrationClassification StableAdams.SectionedFibrationClassification.RigidSubset StableAdams.ConnectiveComplexKTheory.GammaSpaceRigidSections
open StableAdams.ArithmeticFractureSquare.RigidGLSphereBundle
open scoped Classical

noncomputable section
universe u
namespace StableAdams.ArithmeticFractureSquare.SharpRetractive

section Functor

variable {m : ℕ} (F : RS m ⥤ SSet.{u}) (U : RS m)

instance mono_map_incl {S T : RS m} (h : S.carrier ⊆ T.carrier) : Mono (F.map (incl h)) := by
  have e : F.map (incl h) ≫ F.map (retr h) = 𝟙 _ := by
    rw [← F.map_comp, RigS.incl_retr_self, F.map_id]
  exact mono_of_mono_fac e

/-- The pointed intersection `S ∩ T`. -/
abbrev rsInter (S T : RS m) : RS m := ⟨S.carrier ∩ T.carrier, Finset.mem_inter.2 ⟨S.base_mem, T.base_mem⟩⟩

/-- **`F(S) ∩ F(T) = F(S ∩ T)`** inside `F U`. -/
theorem range_incl_inf {S T : RS m} (hS : S.carrier ⊆ U.carrier) (hT : T.carrier ⊆ U.carrier) :
    SSet.Subcomplex.range (F.map (incl hS)) ⊓ SSet.Subcomplex.range (F.map (incl hT)) =
      SSet.Subcomplex.range (F.map (incl (S := rsInter S T) (T := U) (Finset.inter_subset_left.trans hS))) := by
  have eρ : (incl hS : S ⟶ U) ≫ retr hT =
      (retr Finset.inter_subset_left : S ⟶ rsInter S T) ≫ incl Finset.inter_subset_right :=
    RigidSubset.hom_ext (by
      change S.carrier ∩ T.carrier = (S.carrier ∩ T.carrier) ∩ (S.carrier ∩ T.carrier)
      rw [Finset.inter_self])
  have eT : (incl Finset.inter_subset_right : rsInter S T ⟶ T) ≫ incl hT =
      incl (Finset.inter_subset_left.trans hS) :=
    RigidSubset.hom_ext (by
      change (S.carrier ∩ T.carrier) ∩ T.carrier = S.carrier ∩ T.carrier
      exact Finset.inter_eq_left.2 Finset.inter_subset_right)
  have eS : (incl Finset.inter_subset_left : rsInter S T ⟶ S) ≫ incl hS =
      incl (Finset.inter_subset_left.trans hS) :=
    RigidSubset.hom_ext (by
      change (S.carrier ∩ T.carrier) ∩ S.carrier = S.carrier ∩ T.carrier
      exact Finset.inter_eq_left.2 Finset.inter_subset_left)
  refine le_antisymm ?_ ?_
  · intro k x hx
    obtain ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ := hx
    refine ⟨(F.map (retr Finset.inter_subset_left : S ⟶ rsInter S T)).app k a, ?_⟩
    have E1 : F.map (retr Finset.inter_subset_left : S ⟶ rsInter S T) ≫
        F.map (incl (Finset.inter_subset_left.trans hS)) =
          F.map (incl hS) ≫ F.map (retr hT) ≫ F.map (incl hT) := by
      rw [← F.map_comp, ← F.map_comp, ← F.map_comp, ← Category.assoc, eρ, Category.assoc, eT]
    change (F.map (retr Finset.inter_subset_left : S ⟶ rsInter S T) ≫
      F.map (incl (Finset.inter_subset_left.trans hS))).app k a = x
    rw [E1]
    change (F.map (incl hT)).app k ((F.map (retr hT)).app k ((F.map (incl hS)).app k a)) = x
    rw [ha, ← hb]
    change ((F.map (incl hT) ≫ F.map (retr hT)) ≫ F.map (incl hT)).app k b = (F.map (incl hT)).app k b
    rw [← F.map_comp, RigS.incl_retr_self, F.map_id, Category.id_comp]
  · intro k x hx
    obtain ⟨c, hc⟩ := hx
    refine ⟨⟨(F.map (incl Finset.inter_subset_left : rsInter S T ⟶ S)).app k c, ?_⟩,
      ⟨(F.map (incl Finset.inter_subset_right : rsInter S T ⟶ T)).app k c, ?_⟩⟩
    · rw [← hc]
      exact congrArg (fun φ => φ.app k c) (by rw [← F.map_comp, eS] :
        F.map (incl Finset.inter_subset_left : rsInter S T ⟶ S) ≫ F.map (incl hS) =
          F.map (incl (Finset.inter_subset_left.trans hS)))
    · rw [← hc]
      exact congrArg (fun φ => φ.app k c) (by rw [← F.map_comp, eT] :
        F.map (incl Finset.inter_subset_right : rsInter S T ⟶ T) ≫ F.map (incl hT) =
          F.map (incl (Finset.inter_subset_left.trans hS)))

/-- The piece `F(c) ⊆ F(U)` for a pointed `c ⊆ U` (and `⊥` otherwise). -/
def piece (c : Finset (Fin (m + 1))) : (F.obj U).Subcomplex :=
  if h : (0 : Fin (m + 1)) ∈ c ∧ c ⊆ U.carrier then
    SSet.Subcomplex.range (F.map (incl (S := (⟨c, h.1⟩ : RS m)) (T := U) h.2))
  else ⊥

theorem piece_of (c : Finset (Fin (m + 1))) (h0 : (0 : Fin (m + 1)) ∈ c) (hc : c ⊆ U.carrier) :
    piece F U c = SSet.Subcomplex.range (F.map (incl (S := (⟨c, h0⟩ : RS m)) (T := U) hc)) :=
  dite_eq_left_of_eq_true (eq_true ⟨h0, hc⟩)

theorem inf_mem_zero {t : Finset (Finset (Fin (m + 1)))} (hall : ∀ c ∈ t, (0 : Fin (m + 1)) ∈ c) :
    (0 : Fin (m + 1)) ∈ t.inf id :=
  Finset.singleton_subset_iff.1 (Finset.le_inf fun c hc => Finset.singleton_subset_iff.2 (hall c hc))

theorem inf_sub {t : Finset (Finset (Fin (m + 1)))} (hn : t.Nonempty) (hall : ∀ c ∈ t, c ⊆ U.carrier) :
    t.inf id ⊆ U.carrier := by
  obtain ⟨c, hc⟩ := hn
  exact (Finset.inf_le (f := id) hc).trans (hall c hc)

/-- **Finite intersections of pieces are pieces.** -/
theorem inf_piece {t : Finset (Finset (Fin (m + 1)))} (hn : t.Nonempty) :
    (∀ c ∈ t, (0 : Fin (m + 1)) ∈ c ∧ c ⊆ U.carrier) → t.inf (piece F U) = piece F U (t.inf id) := by
  refine Finset.Nonempty.cons_induction (motive := fun t _ =>
    (∀ c ∈ t, (0 : Fin (m + 1)) ∈ c ∧ c ⊆ U.carrier) → t.inf (piece F U) = piece F U (t.inf id)) ?_ ?_ hn
  · intro a _
    simp
  · intro a s ha hs ih hall
    have hs' : ∀ c ∈ s, (0 : Fin (m + 1)) ∈ c ∧ c ⊆ U.carrier :=
      fun c hc => hall c (Finset.mem_cons.2 (Or.inr hc))
    have haa := hall a (Finset.mem_cons_self a s)
    rw [Finset.cons_eq_insert, Finset.inf_insert, Finset.inf_insert, ih hs']
    have h0 := inf_mem_zero (t := s) fun c hc => (hs' c hc).1
    have hU := inf_sub U hs fun c hc => (hs' c hc).2
    rw [piece_of F U a haa.1 haa.2, piece_of F U _ h0 hU, range_incl_inf]
    exact (piece_of F U _ (Finset.mem_inter.2 ⟨haa.1, h0⟩) (Finset.inter_subset_left.trans haa.2)).symm

end Functor

variable {G : GradedGamma.{u}} {m n : ℕ}
  (d : FinPt.of m ⟶ FinPt.of n) (I : Vec m) (U : RS m)

/-- The indices of the pieces of the collapse union: the zero section and the corrected collapse collection. -/
def collapseIdx : Finset (Finset (Fin (m + 1))) :=
  U.carrier.powerset.filter fun c =>
    ∃ h0 : (0 : Fin (m + 1)) ∈ c, (⟨c, h0⟩ : RS m) = zeroRS m ∨ (⟨c, h0⟩ : RS m) ∈ rCollapse d I U

theorem mem_collapseIdx {c : Finset (Fin (m + 1))} (hc : c ∈ collapseIdx d I U) :
    (0 : Fin (m + 1)) ∈ c ∧ c ⊆ U.carrier := by
  obtain ⟨h1, h0, -⟩ := Finset.mem_filter.1 hc
  exact ⟨h0, Finset.mem_powerset.1 h1⟩

/-- **The collapse union is the finite union of its pieces.** -/
theorem rUnion_eq_sup (X : RigS G) : rUnion X d I U = (collapseIdx d I U).sup (piece (X.sec m I) U) := by
  refine le_antisymm (sup_le ?_ (iSup_le fun T => ?_)) (Finset.sup_le fun c hc => ?_)
  · have hmem : (zeroRS m).carrier ∈ collapseIdx d I U :=
      Finset.mem_filter.2 ⟨Finset.mem_powerset.2 (zeroRS_le m U), (zeroRS m).base_mem, Or.inl rfl⟩
    refine le_trans (le_of_eq ?_) (Finset.le_sup hmem)
    rw [piece_of _ U _ (zeroRS m).base_mem (zeroRS_le m U)]
  · have hmem : T.1.carrier ∈ collapseIdx d I U :=
      Finset.mem_filter.2 ⟨Finset.mem_powerset.2 T.2.1.1, T.1.base_mem, Or.inr T.2⟩
    refine le_trans (le_of_eq ?_) (Finset.le_sup hmem)
    rw [piece_of _ U _ T.1.base_mem T.2.1.1]
  · obtain ⟨h1, h0, hP⟩ := Finset.mem_filter.1 hc
    have hcU := Finset.mem_powerset.1 h1
    rw [piece_of _ U c h0 hcU]
    rcases hP with hz | hT
    · have hc0 : c = (zeroRS m).carrier := congrArg RigidSubset.carrier hz
      subst hc0
      exact le_rUnion_zsec X d I U
    · exact le_sup_of_le_right (le_iSup (fun T : {T : RS m // T ∈ rCollapse d I U} =>
        SSet.Subcomplex.range ((X.sec m I).map (incl T.2.1.1))) ⟨⟨c, h0⟩, hT⟩)


end StableAdams.ArithmeticFractureSquare.SharpRetractive
