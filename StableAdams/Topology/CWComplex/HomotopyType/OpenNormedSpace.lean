module

public import StableAdams.Topology.CWComplex.HomotopyType.WellPointed
import Mathlib.RingTheory.WittVector.IsPoly
import Mathlib.Tactic.ReduceModChar
import StableAdams.Topology.CWComplex.HomotopyType.Domination
import StableAdams.Topology.CWComplex.HomotopyType.PathSpace.NerveDomination
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

noncomputable section

open Set Topology Metric
open scoped unitInterval

universe u

namespace StableAdams.SequentialMappingCone.OpenNormedCW

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]

def Cover (U : Set E) := {B : Set E // IsOpen B ∧ Convex ℝ B ∧ B ⊆ U}

def coverSet {U : Set E} (b : Cover U) : Set U := Subtype.val ⁻¹' b.1

def diagonal (U : Set E) : Set (U × U) := ⋃ b : Cover U, coverSet b ×ˢ coverSet b

theorem isOpen_diagonal (U : Set E) : IsOpen (diagonal U) :=
  isOpen_iUnion fun b => (b.2.1.preimage continuous_subtype_val).prod
    (b.2.1.preimage continuous_subtype_val)

theorem segment_mem {U : Set E} (p : diagonal U) (t : I) :
    (1 - (t : ℝ)) • p.1.1.1 + (t : ℝ) • p.1.2.1 ∈ U := by
  obtain ⟨b, hb⟩ := mem_iUnion.1 p.2
  exact b.2.2.2 (b.2.2.1 hb.1 hb.2 (sub_nonneg.mpr t.2.2) t.2.1
    (sub_add_cancel 1 (t : ℝ)))

def interpolate (U : Set E) : C(diagonal U × I, U) where
  toFun p := ⟨(1 - (p.2 : ℝ)) • p.1.1.1.1 + (p.2 : ℝ) • p.1.1.2.1,
    segment_mem p.1 p.2⟩
  continuous_toFun := by
    apply Continuous.subtype_mk
    fun_prop

theorem interpolate_zero (U : Set E) (p : diagonal U) : interpolate U (p, 0) = p.1.1 := by
  apply Subtype.ext
  simp [interpolate]

theorem interpolate_one (U : Set E) (p : diagonal U) : interpolate U (p, 1) = p.1.2 := by
  apply Subtype.ext
  simp [interpolate]

theorem interpolate_diagonal (U : Set E) (p : diagonal U) (h : p.1.1 = p.1.2) (t : I) :
    interpolate U (p, t) = p.1.1 := by
  apply Subtype.ext
  change (1 - (t : ℝ)) • p.1.1.1 + (t : ℝ) • p.1.2.1 = p.1.1.1
  rw [← h, ← add_smul, sub_add_cancel, one_smul]

theorem cover_eq_univ {U : Set E} (hU : IsOpen U) : ⋃ b : Cover U, coverSet b = univ := by
  apply eq_univ_of_forall
  intro x
  obtain ⟨r, hr, hsub⟩ := Metric.isOpen_iff.1 hU x.1 x.2
  exact mem_iUnion.2 ⟨⟨ball x.1 r, isOpen_ball, convex_ball _ _, hsub⟩, mem_ball_self hr⟩

theorem cover_convex {U : Set E} (b : Cover U) :
    coverSet b ×ˢ coverSet b ⊆ diagonal U ∧
      ∀ p : diagonal U, p.1 ∈ coverSet b ×ˢ coverSet b →
        ∀ t, interpolate U (p, t) ∈ coverSet b := by
  constructor
  · intro p hp
    exact mem_iUnion.2 ⟨b, hp⟩
  · intro p hp t
    exact b.2.2.1 hp.1 hp.2 (sub_nonneg.mpr t.2.2) t.2.1 (sub_add_cancel 1 (t : ℝ))

theorem open_hasCWType {U : Set E} (hU : IsOpen U) :
    StableAdams.ArithmeticFractureSquare.CWHEP.HasCWType U := by
  obtain ⟨J, K, a, q, ⟨H⟩⟩ := StableAdams.ArithmeticFractureSquare.Realization.nerve_domination
    (diagonal U) (isOpen_diagonal U) (interpolate U) (interpolate_zero U)
    (interpolate_one U) (interpolate_diagonal U) coverSet
    (fun b => b.2.1.preimage continuous_subtype_val) (cover_eq_univ hU) cover_convex
  let a' : C(TopCat.of U, (univ : Set (StableAdams.ArithmeticFractureSquare.Realization.Pw K))) :=
    ⟨fun x => ⟨a x, mem_univ _⟩, a.continuous.subtype_mk _⟩
  let q' : C((univ : Set (StableAdams.ArithmeticFractureSquare.Realization.Pw K)), TopCat.of U) :=
    q.comp ⟨Subtype.val, continuous_subtype_val⟩
  exact (StableAdams.ArithmeticFractureSquare.CWDomination.cw_domination_actual_cw_type (TopCat.of U) a' q'
    (H.cast rfl rfl)).2

theorem retract_hasCWType {A B : Type u} [TopologicalSpace A] [TopologicalSpace B]
    (i : C(A, B)) (r : C(B, A)) (hri : ∀ a, r (i a) = a)
    (hB : StableAdams.ArithmeticFractureSquare.CWHEP.HasCWType B) : StableAdams.ArithmeticFractureSquare.CWHEP.HasCWType A := by
  obtain ⟨Z, hZ, hT2, C, hC, ⟨e⟩⟩ := hB
  let := hZ
  let := hT2
  let := hC
  obtain ⟨H⟩ := e.left_inv
  let a : C(TopCat.of A, C) := e.toFun.comp i
  let q : C(C, TopCat.of A) := r.comp e.invFun
  let H' : ContinuousMap.Homotopy (q.comp a) (ContinuousMap.id (TopCat.of A)) :=
    { toFun := fun p => r (H (p.1, i p.2))
      continuous_toFun := r.continuous.comp (H.continuous.comp
        (continuous_fst.prodMk (i.continuous.comp continuous_snd)))
      map_zero_left := fun x => congrArg r (H.map_zero_left (i x))
      map_one_left := fun x => (congrArg r (H.map_one_left (i x))).trans (hri x) }
  exact (StableAdams.ArithmeticFractureSquare.CWDomination.cw_domination_actual_cw_type (TopCat.of A) a q H').2

theorem retract_open_hasCWType {A : Type u} [TopologicalSpace A] {U : Set E}
    (hU : IsOpen U) (i : C(A, U)) (r : C(U, A)) (hri : ∀ a, r (i a) = a) :
    StableAdams.ArithmeticFractureSquare.CWHEP.HasCWType A :=
  retract_hasCWType i r hri (open_hasCWType hU)

end StableAdams.SequentialMappingCone.OpenNormedCW
