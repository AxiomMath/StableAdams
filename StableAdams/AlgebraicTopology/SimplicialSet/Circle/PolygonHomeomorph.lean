module

public import StableAdams.AlgebraicTopology.SimplicialSet.Circle.PolygonAngle
import Mathlib.Algebra.Order.Star.Real
import Mathlib.RingTheory.WittVector.IsPoly
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.ReduceModChar
import Mathlib.Topology.Algebra.ProperAction.Basic
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory Limits Simplicial Topology unitInterval
open StableAdams.SectionedFibrationClassification.SymSp StableAdams.SectionedFibrationClassification.SymStab StableAdams.GammaSpaceHomotopyTheory.Spectrum

namespace StableAdams.PolygonCircle

lemma polyAngle_surjective (s : ℕ) (hs : 0 < s) :
    Function.Surjective (polyAngle s hs) := by
  intro y
  obtain ⟨r,rfl⟩ := QuotientAddGroup.mk_surjective y
  let x : ℝ := s * Int.fract r
  have hp : (0 : ℝ) < s := by exact_mod_cast hs
  have hx : 0 ≤ x := mul_nonneg hp.le (Int.fract_nonneg r)
  have hxs : x < s := by
    dsimp [x]
    nlinarith [Int.fract_lt_one r]
  let i : Fin s := ⟨⌊x⌋₊,(Nat.floor_lt hx).2 hxs⟩
  let t : I := ⟨x - ⌊x⌋₊,by
    constructor
    · exact sub_nonneg.2 (Nat.floor_le hx)
    · have h := Nat.lt_floor_add_one x
      linarith⟩
  refine ⟨edgePath i t, ?_⟩
  rw [polyAngle_edge]
  have e : ((i.val : ℝ) + t) / s = Int.fract r := by
    change ((⌊x⌋₊ : ℝ) + (x - ⌊x⌋₊)) / s = Int.fract r
    rw [add_sub_cancel]
    exact mul_div_cancel_left₀ _ hp.ne'
  rw [e,Int.fract,AddCircle.coe_sub,circ_coe_int,sub_zero]

instance compactRealPolygon (s : ℕ) : CompactSpace |polySSet s| := by
  refine ⟨?_⟩
  have h : (Set.univ : Set |polySSet s|) = edgeCover s '' Set.univ := by
    ext y
    constructor
    · intro _
      obtain ⟨x,hx⟩ := edgeCover_surjective s y
      exact ⟨x,Set.mem_univ _,hx⟩
    · intro _; trivial
  rw [h]
  exact isCompact_univ.image (edgeCover s).continuous

noncomputable def polygonAngleHomeo (s : ℕ) (hs : 0 < s) : |polySSet s| ≃ₜ Circ :=
  (polyAngle s hs).continuous.homeoOfEquivCompactToT2
    (f := Equiv.ofBijective _ ⟨polyAngle_injective s hs,polyAngle_surjective s hs⟩)

lemma polygonAngleHomeo_edge (s : ℕ) (hs : 0 < s) (i : Fin s) (t : I) :
    polygonAngleHomeo s hs (edgePath i t) = ((((i.val : ℝ) + t) / s : ℝ) : Circ) :=
  polyAngle_edge s hs i t

lemma polygonAngleHomeo_basepoint (s : ℕ) (hs : 0 < s) :
    polygonAngleHomeo s hs (vert ⟨0,hs⟩) = 0 := by
  rw [← (edgePath (⟨0,hs⟩ : Fin s)).source]
  rw [polygonAngleHomeo_edge]
  simp

end StableAdams.PolygonCircle
