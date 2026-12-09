module

public import StableAdams.AlgebraicTopology.SimplicialSet.Circle.PolygonHomeomorph
import Mathlib.RingTheory.WittVector.IsPoly
import Mathlib.Tactic.Basify
import Mathlib.Tactic.ENatToNat
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.Polynomial.Basic
import Mathlib.Tactic.ReduceModChar
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory Limits Simplicial Topology unitInterval
open StableAdams.SectionedFibrationClassification.SymSp StableAdams.SectionedFibrationClassification.SymStab StableAdams.GammaSpaceHomotopyTheory.Spectrum

namespace StableAdams.PolygonCircle

lemma dPoly_realized (s : ℕ) (hs : 0 < s) (x : |polySSet s|) :
    angle (SSet.toTop.map (dPolyR s) x) = s • polygonAngleHomeo s hs x := by
  obtain ⟨i,t,rfl⟩ := edge_surjective s x
  change angMap (dPolyR s) (edgePath i t) = _
  rw [angMap_dPoly,polygonAngleHomeo_edge]
  simp only [Nat.cast_one,one_mul]
  rw [← AddCircle.coe_nsmul,nsmul_eq_mul]
  have e : (s : ℝ) * (((i.val : ℝ) + t) / s) = i.val + t := by
    field_simp [show (s : ℝ) ≠ 0 by exact_mod_cast (Nat.ne_of_gt hs)]
  rw [e,AddCircle.coe_add,circ_coe_nat,zero_add]

noncomputable def collapseInterval (s : ℕ) : C(I,Circ) :=
  ⟨fun t => ((min ((s : ℝ) * t) 1 : ℝ) : Circ),by fun_prop⟩

lemma collapseInterval_endpoints (s : ℕ) (hs : 0 < s) :
    collapseInterval s 0 = collapseInterval s 1 := by
  have h : (1 : ℝ) ≤ s := by exact_mod_cast hs
  change ((min ((s : ℝ) * 0) 1 : ℝ) : Circ) = ((min ((s : ℝ) * 1) 1 : ℝ) : Circ)
  simp [min_eq_right h,AddCircle.coe_period]

noncomputable def collapseQuot (s : ℕ) (hs : 0 < s) :
    StableAdams.GammaSpaceHomotopyTheory.IntervalModBoundary → Circ :=
  Quot.lift (collapseInterval s) (by
    rintro a b ⟨ha | ha,hb | hb⟩
    · rw [ha,hb]
    · rw [ha,hb];exact collapseInterval_endpoints s hs
    · rw [ha,hb];exact (collapseInterval_endpoints s hs).symm
    · rw [ha,hb])

lemma continuous_collapseQuot (s : ℕ) (hs : 0 < s) : Continuous (collapseQuot s hs) :=
  continuous_quot_lift _ (collapseInterval s).continuous

noncomputable def collapseCircle (s : ℕ) (hs : 0 < s) : C(Circ,Circ) :=
  ⟨fun x => collapseQuot s hs (quotHomeo.symm x),
    (continuous_collapseQuot s hs).comp quotHomeo.symm.continuous⟩

lemma collapseCircle_coord (s : ℕ) (hs : 0 < s) (i : Fin s) (t : I) :
    collapseCircle s hs (((coord s hs i t : ℝ) : Circ)) =
      if i.val = 0 then ((t : ℝ) : Circ) else 0 := by
  change collapseQuot s hs (quotHomeo.symm _) = _
  rw [← quotHomeo_mk (coord s hs i t),Homeomorph.symm_apply_apply]
  change ((min ((s : ℝ) * (((i.val : ℝ) + t) / s)) 1 : ℝ) : Circ) = _
  have e : (s : ℝ) * (((i.val : ℝ) + t) / s) = i.val + t := by field_simp [show (s : ℝ) ≠ 0 by exact_mod_cast (Nat.ne_of_gt hs)]
  rw [e]
  by_cases hi : i.val = 0
  · rw [ite_eq_left hi,hi,Nat.cast_zero,zero_add,min_eq_left t.2.2]
  · rw [ite_eq_right hi]
    have hn : (1 : ℝ) ≤ i.val := by exact_mod_cast (Nat.one_le_iff_ne_zero.2 hi)
    have he : (1 : ℝ) ≤ i.val + t := by linarith [t.2.1]
    rw [min_eq_right he]
    simp only [AddCircle.coe_period]

lemma aPoly_realized (s : ℕ) (hs : 0 < s) (x : |polySSet s|) :
    angle (SSet.toTop.map (aPolyR s) x) = collapseCircle s hs (polygonAngleHomeo s hs x) := by
  obtain ⟨i,t,rfl⟩ := edge_surjective s x
  change angMap (aPolyR s) (edgePath i t) = _
  rw [angMap_aPoly,polygonAngleHomeo_edge]
  change ((((if i.val = 0 then 1 else 0 : ℕ) : ℝ) * t : ℝ) : Circ) =
    collapseCircle s hs (((coord s hs i t : ℝ) : Circ))
  rw [collapseCircle_coord]
  split_ifs <;> simp

lemma dPoly_pointed_realized (s : ℕ) (hs : 0 < s) (x : |polySSet s|) :
    angle (SSet.toTop.map (dPoly s hs).right x) = s • polygonAngleHomeo s hs x :=
  dPoly_realized s hs x

lemma aPoly_pointed_realized (s : ℕ) (hs : 0 < s) (x : |polySSet s|) :
    angle (SSet.toTop.map (aPoly s hs).right x) = collapseCircle s hs (polygonAngleHomeo s hs x) :=
  aPoly_realized s hs x

end StableAdams.PolygonCircle
