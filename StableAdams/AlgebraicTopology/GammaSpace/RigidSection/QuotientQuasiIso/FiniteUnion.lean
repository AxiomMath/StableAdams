module

public import StableAdams.AlgebraicTopology.GammaSpace.RigidSection.QuotientQuasiIso.Subcomplex
import Mathlib.Tactic.Basify
import Mathlib.Tactic.TypeStar
import Std.Internal.Order.Automation
import Std.Tactic.BVDecide.Normalize.Prop
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory Limits
open StableAdams.ArithmeticFractureSquare.RigidReedyU.SecU

noncomputable section

namespace StableAdams.RigidQuotientQuasiIso

universe w v u

variable {C : Type u} [Category.{v} C] [Abelian C] [HasCoproducts.{w} C] (R : C)
  {X Y : SSet.{w}} (f : X ⟶ Y)

theorem quasiIsoOn_finset_sup {α : Type*} [DecidableEq α] (s : Finset α) :
    ∀ (A : α → X.Subcomplex) (B : α → Y.Subcomplex),
      (∀ t ⊆ s, t.Nonempty → QuasiIsoOn R f (t.inf A) (t.inf B)) →
      QuasiIsoOn R f (s.sup A) (s.sup B) := by
  induction s using Finset.induction_on with
  | empty => intro A B _; simpa using quasiIsoOn_bot R f
  | insert b s hb ih =>
    intro A B hyp
    rw [Finset.sup_insert, Finset.sup_insert]
    have hb' : QuasiIsoOn R f (A b) (B b) :=
      (hyp {b} (by simp) (by simp)).congr R f
        (Finset.inf_singleton) (Finset.inf_singleton)
    have hs : QuasiIsoOn R f (s.sup A) (s.sup B) :=
      ih A B fun t ht hn ↦ hyp t (ht.trans (Finset.subset_insert _ _)) hn
    refine hb'.sup R f hs ?_
    have hI : QuasiIsoOn R f (s.sup fun a ↦ A a ⊓ A b) (s.sup fun a ↦ B a ⊓ B b) := by
      refine ih (fun a ↦ A a ⊓ A b) (fun a ↦ B a ⊓ B b) fun t ht hn ↦ ?_
      refine (hyp (insert b t) (Finset.insert_subset_insert b ht)
        (Finset.insert_nonempty b t)).congr R f ?_ ?_
      · rw [Finset.inf_insert, show (fun a ↦ A a ⊓ A b) = A ⊓ fun _ ↦ A b from rfl,
          Finset.inf_inf, Finset.inf_const hn, inf_comm]
      · rw [Finset.inf_insert, show (fun a ↦ B a ⊓ B b) = B ⊓ fun _ ↦ B b from rfl,
          Finset.inf_inf, Finset.inf_const hn, inf_comm]
    refine hI.congr R f ?_ ?_
    · rw [← finset_sup_inf, inf_comm]
    · rw [← finset_sup_inf, inf_comm]

open StableAdams.GammaSpaceHomotopyTheory StableAdams.ConnectiveComplexKTheory.GammaSpaceRigidSections StableAdams.ArithmeticFractureSquare.RigidGLSphereBundle

variable {G G' : GradedGamma.{w}} {Xr : RigS G} {Yr : RigS G'}
  {m n : ℕ} (d : FinPt.of m ⟶ FinPt.of n) (I : Vec m) (U : RS m)

theorem quasiIsoOn_rUnion (φ : Xr.sec m I ⟶ Yr.sec m I)
    (hφ : ∀ V : RS m, V.carrier ⊆ U.carrier →
      QuasiIso (SSet.chainComplexMap (φ.app V) R)) :
    QuasiIsoOn R (φ.app U) (rUnion Xr d I U) (rUnion Yr d I U) := by
  refine (quasiIsoOn_finset_sup R (φ.app U) (collapseIdx d I U)
    (piece (Xr.sec m I) U) (piece (Yr.sec m I) U) ?_).congr R (φ.app U)
    (rUnion_eq_sup d I U Xr).symm (rUnion_eq_sup d I U Yr).symm
  intro t ht hn
  have hall : ∀ c ∈ t, (0 : Fin (m + 1)) ∈ c ∧ c ⊆ U.carrier :=
    fun c hc ↦ mem_collapseIdx d I U (ht hc)
  rw [inf_piece _ U hn hall, inf_piece _ U hn hall]
  have h0 := inf_mem_zero (t := t) fun c hc ↦ (hall c hc).1
  have hU := inf_sub U hn fun c hc ↦ (hall c hc).2
  rw [piece_of _ U _ h0 hU, piece_of _ U _ h0 hU]
  exact quasiIsoOn_range R (φ.app U) _ _ (φ.app ⟨t.inf id, h0⟩)
    (hφ _ hU) (φ.naturality (StableAdams.SectionedFibrationClassification.RigidSubset.incl hU))

end StableAdams.RigidQuotientQuasiIso
