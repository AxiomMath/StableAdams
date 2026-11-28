module

public import StableAdams.AlgebraicTopology.SimplicialSet.Circle.PolygonRealization
import Mathlib.RingTheory.WittVector.IsPoly
import Mathlib.Tactic.Basify
import Mathlib.Tactic.ENatToNat
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.ReduceModChar
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory Limits Simplicial Topology unitInterval
open StableAdams.SectionedFibrationClassification.SymSp StableAdams.SectionedFibrationClassification.SymStab StableAdams.GammaSpaceHomotopyTheory.Spectrum

namespace StableAdams.PolygonCircle

lemma rotate_val {s : ℕ} (i : Fin s) : (finRotate s i).val = (i.val + 1) % s := by
  rw [finRotate_apply]
  simp only [Fin.val_add, Fin.val_one']
  simpa only [Nat.mod_eq_of_lt i.isLt] using (Nat.add_mod i.val 1 s).symm

noncomputable def coord (s : ℕ) (hs : 0 < s) (i : Fin s) (t : I) : I :=
  ⟨((i.val : ℝ) + t) / s, by
    have hp : (0 : ℝ) < s := by exact_mod_cast hs
    constructor
    · exact div_nonneg (add_nonneg (Nat.cast_nonneg _) t.2.1) hp.le
    · apply (div_le_one hp).2
      have hi : (i.val : ℝ) + 1 ≤ s := by exact_mod_cast i.isLt
      linarith [t.2.2]⟩

noncomputable def segmentAngle (s : ℕ) (hs : 0 < s) (i : Fin s) : C(I,Circ) :=
  ⟨fun t => ((coord s hs i t : ℝ) : Circ), by
    change Continuous (fun t : I => (((i.val : ℝ) + t) / s : ℝ) : I → Circ)
    fun_prop⟩

lemma segmentAngle_glue (s : ℕ) (hs : 0 < s) (i : Fin s) :
    segmentAngle s hs i 1 = segmentAngle s hs (finRotate s i) 0 := by
  change ((((i.val : ℝ) + 1) / s : ℝ) : Circ) =
    ((((finRotate s i).val : ℝ) + 0) / s : ℝ)
  rw [rotate_val, add_zero]
  by_cases h : i.val + 1 = s
  · rw [h, Nat.mod_self, Nat.cast_zero, zero_div]
    have e : (i.val : ℝ) + 1 = s := by exact_mod_cast h
    rw [e, div_self (by exact_mod_cast (Nat.ne_of_gt hs))]
    simp only [AddCircle.coe_zero, AddCircle.coe_period]
  · have hi : i.val + 1 < s := by omega
    rw [Nat.mod_eq_of_lt hi, Nat.cast_add, Nat.cast_one]

noncomputable def polyAngle (s : ℕ) (hs : 0 < s) : C(|polySSet s|,Circ) :=
  (polyDesc (Y := TopCat.of Circ) (segmentAngle s hs) (segmentAngle_glue s hs)).hom

lemma polyAngle_edge (s : ℕ) (hs : 0 < s) (i : Fin s) (t : I) :
    polyAngle s hs (edgePath i t) = ((((i.val : ℝ) + t) / s : ℝ) : Circ) :=
  polyDesc_edge (Y := TopCat.of Circ) _ _ _ _

lemma endpoint_identification {s : ℕ} (i j : Fin s)
    (h : j.val = (i.val + 1) % s) :
    edgePath i 1 = edgePath j 0 := by
  have e : finRotate s i = j := Fin.ext ((rotate_val i).trans h.symm)
  rw [(edgePath i).target, (edgePath j).source, e]

lemma coordinate_equal {s : ℕ} {i j : Fin s} {t u : I}
    (h : (i.val : ℝ) + t = j.val + u) :
    edgePath i t = edgePath j u := by
  rcases lt_trichotomy i.val j.val with hij | hij | hij
  · have hle : j.val ≤ i.val + 1 := by
      have hle' : (j.val : ℝ) ≤ i.val + 1 := by linarith [t.2.2,u.2.1]
      exact_mod_cast hle'
    have hj : j.val = i.val + 1 := by omega
    have he : (j.val : ℝ) = i.val + 1 := by exact_mod_cast hj
    have ht : t = 1 := Subtype.ext (by change (t : ℝ) = 1; linarith [u.2.1,t.2.2])
    have hu : u = 0 := Subtype.ext (by change (u : ℝ) = 0; linarith [u.2.1,t.2.2])
    rw [ht,hu]
    exact endpoint_identification i j (by rw [← hj,Nat.mod_eq_of_lt j.isLt])
  · have he : i = j := Fin.ext hij
    subst j
    have ht : t = u := Subtype.ext (by linarith)
    rw [ht]
  · have hle : i.val ≤ j.val + 1 := by
      have hle' : (i.val : ℝ) ≤ j.val + 1 := by linarith [u.2.2,t.2.1]
      exact_mod_cast hle'
    have hi : i.val = j.val + 1 := by omega
    have he : (i.val : ℝ) = j.val + 1 := by exact_mod_cast hi
    have ht : t = 0 := Subtype.ext (by change (t : ℝ) = 0; linarith [t.2.1,u.2.2])
    have hu : u = 1 := Subtype.ext (by change (u : ℝ) = 1; linarith [t.2.1,u.2.2])
    rw [ht,hu]
    exact (endpoint_identification j i (by rw [← hi,Nat.mod_eq_of_lt i.isLt])).symm

lemma coord_eq_one {s : ℕ} (hs : 0 < s) {i : Fin s} {t : I}
    (h : coord s hs i t = 1) : i.val + 1 = s ∧ t = 1 := by
  have hp : (0 : ℝ) < s := by exact_mod_cast hs
  have e : (i.val : ℝ) + t = s := by
    have e := congrArg Subtype.val h
    change ((i.val : ℝ) + t) / s = 1 at e
    exact (div_eq_one_iff_eq hp.ne').1 e
  have hi : (i.val : ℝ) + 1 ≤ s := by exact_mod_cast i.isLt
  have hi' : (i.val : ℝ) + 1 = s := by linarith [t.2.2]
  constructor
  · exact_mod_cast hi'
  · exact Subtype.ext (by change (t : ℝ) = 1; linarith)

lemma coord_eq_zero {s : ℕ} (hs : 0 < s) {i : Fin s} {t : I}
    (h : coord s hs i t = 0) : i.val = 0 ∧ t = 0 := by
  have hp : (s : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hs)
  have e := congrArg Subtype.val h
  change ((i.val : ℝ) + t) / s = 0 at e
  have e' := (div_eq_zero_iff).1 e
  have es : (i.val : ℝ) + t = 0 := e'.resolve_right hp
  have hi : (i.val : ℝ) = 0 := by linarith [t.2.1, (Nat.cast_nonneg i.val : (0 : ℝ) ≤ i.val)]
  constructor
  · exact_mod_cast hi
  · exact Subtype.ext (by change (t : ℝ) = 0; linarith)

lemma coordinate_wrap {s : ℕ} (hs : 0 < s) {i j : Fin s} {t u : I}
    (ht : coord s hs i t = 1) (hu : coord s hs j u = 0) :
    edgePath i t = edgePath j u := by
  obtain ⟨hi, rfl⟩ := coord_eq_one hs ht
  obtain ⟨hj, rfl⟩ := coord_eq_zero hs hu
  apply endpoint_identification
  rw [hi,Nat.mod_self,hj]

lemma polyAngle_injective (s : ℕ) (hs : 0 < s) : Function.Injective (polyAngle s hs) := by
  intro x y h
  obtain ⟨i,t,rfl⟩ := edge_surjective s x
  obtain ⟨j,u,rfl⟩ := edge_surjective s y
  rw [polyAngle_edge,polyAngle_edge] at h
  change ((coord s hs i t : ℝ) : Circ) = ((coord s hs j u : ℝ) : Circ) at h
  let a := coord s hs i t
  let b := coord s hs j u
  have hab : ((a : ℝ) : Circ) = ((b : ℝ) : Circ) := h
  by_cases ha : a = 1
  · have hb : ((b : ℝ) : Circ) = 0 := by rw [← hab,ha]; simp only [AddCircle.coe_period]
    rcases coe_eq_zero_of_unit hb with hb | hb
    · exact coordinate_wrap hs ha hb
    · apply coordinate_equal
      have ea := congrArg Subtype.val ha
      have eb := congrArg Subtype.val hb
      change ((i.val : ℝ) + t) / s = 1 at ea
      change ((j.val : ℝ) + u) / s = 1 at eb
      exact (div_left_inj' (by exact_mod_cast (Nat.ne_of_gt hs))).1 (ea.trans eb.symm)
  by_cases hb : b = 1
  · have ha' : ((a : ℝ) : Circ) = 0 := by rw [hab,hb]; simp only [AddCircle.coe_period]
    rcases coe_eq_zero_of_unit ha' with ha' | ha'
    · exact (coordinate_wrap hs hb ha').symm
    · exact (ha ha').elim
  have ha' : (a : ℝ) < 1 := lt_of_le_of_ne a.2.2 (by intro h;exact ha (Subtype.ext h))
  have hb' : (b : ℝ) < 1 := lt_of_le_of_ne b.2.2 (by intro h;exact hb (Subtype.ext h))
  have e := (AddCircle.coe_eq_coe_iff_of_mem_Ico (p := (1 : ℝ)) (a := 0)
    ⟨a.2.1,by simpa using ha'⟩ ⟨b.2.1,by simpa using hb'⟩).1 hab
  apply coordinate_equal
  exact (div_left_inj' (by exact_mod_cast (Nat.ne_of_gt hs))).1 e

end StableAdams.PolygonCircle
