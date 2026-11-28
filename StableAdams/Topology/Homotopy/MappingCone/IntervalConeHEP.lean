module

public import StableAdams.Topology.Homotopy.MappingCone.IntervalCone
public import StableAdams.Topology.Homotopy.Cofibration.PointHEP
import Mathlib.RingTheory.WittVector.IsPoly
import Mathlib.Tactic.Basify
import Mathlib.Tactic.ENatToNat
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.Linter.Style
import Mathlib.Tactic.Polynomial.Basic
import Mathlib.Tactic.ReduceModChar
import Mathlib.Tactic.TypeStar
import Mathlib.Topology.Connected.Separation
import Mathlib.Topology.UniformSpace.Uniformizable
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Closed homotopy extension for the ends of the interval mapping cone

The cone is by construction the double mapping cylinder of `* ← U → A`, i.e. the homotopy pushout
of this span (the homotopy cofiber of `f` in this convention).
-/

open Topology Set unitInterval

namespace StableAdams.AlgebraicPermutativeCategories

universe u v w

namespace ConeTop

variable {U : Type u} {A : Type v} [TopologicalSpace U] [TopologicalSpace A] (f : C(U, A))

/-! ### The radial retraction of `I × I` -/

lemma projIcc_eq_zero {x : ℝ} (h : x = 0) : projIcc (0 : ℝ) 1 zero_le_one x = 0 := by
  subst h; exact projIcc_left _

lemma projIcc_eq_one {x : ℝ} (h : x = 1) : projIcc (0 : ℝ) 1 zero_le_one x = 1 := by
  subst h; exact projIcc_right _

lemma projIcc_eq_val (t : I) {x : ℝ} (h : x = t) : projIcc (0 : ℝ) 1 zero_le_one x = t := by
  subst h; exact Set.projIcc_val zero_le_one t

/-- The lower switching height `1/2 - (2 - t)/4`. -/
noncomputable def lo (t : I) : ℝ := 1 / 2 - (2 - (t : ℝ)) / 4

/-- The upper switching height `1/2 + (2 - t)/4`. -/
noncomputable def hi (t : I) : ℝ := 1 / 2 + (2 - (t : ℝ)) / 4

/-- The radial projection onto the bottom: `1/2 + (s - 1/2) · 2/(2 - t)`. -/
noncomputable def sBot (s t : I) : I := projIcc 0 1 zero_le_one (1 / 2 + ((s : ℝ) - 1 / 2) * 2 / (2 - (t : ℝ)))

/-- The radial projection onto the left side: `2 - (2 - t)/(1 - 2s)`. -/
noncomputable def tLeft (s t : I) : I := projIcc 0 1 zero_le_one (2 - (2 - (t : ℝ)) / max (1 - 2 * (s : ℝ)) (1 / 2))

/-- The radial projection onto the right side: `2 - (2 - t)/(2s - 1)`. -/
noncomputable def tRight (s t : I) : I := projIcc 0 1 zero_le_one (2 - (2 - (t : ℝ)) / max (2 * (s : ℝ) - 1) (1 / 2))

lemma cI1 : Continuous fun p : I × I => (p.1 : ℝ) := continuous_subtype_val.comp continuous_fst

lemma cI2 : Continuous fun p : I × I => (p.2 : ℝ) := continuous_subtype_val.comp continuous_snd

lemma continuous_sBot : Continuous fun p : I × I => sBot p.1 p.2 := by
  refine continuous_projIcc.comp ?_
  refine continuous_const.fun_add (Continuous.div₀ ((cI1.fun_sub continuous_const).fun_mul continuous_const)
    (continuous_const.fun_sub cI2) fun p => ?_)
  have := p.2.2.2; linarith

lemma continuous_tLeft : Continuous fun p : I × I => tLeft p.1 p.2 := by
  refine continuous_projIcc.comp (continuous_const.fun_sub (Continuous.div₀
    (continuous_const.fun_sub cI2)
    ((continuous_const.fun_sub (continuous_const.fun_mul cI1)).max continuous_const)
    fun p => ?_))
  exact (lt_of_lt_of_le (by norm_num) (le_max_right _ _)).ne'

lemma continuous_tRight : Continuous fun p : I × I => tRight p.1 p.2 := by
  refine continuous_projIcc.comp (continuous_const.fun_sub (Continuous.div₀
    (continuous_const.fun_sub cI2)
    (((continuous_const.fun_mul cI1).fun_sub continuous_const).max continuous_const)
    fun p => ?_))
  exact (lt_of_lt_of_le (by norm_num) (le_max_right _ _)).ne'

lemma two_sub_pos (t : I) : 0 < 2 - (t : ℝ) := by have := t.2.2; linarith

lemma sBot_of_eq_lo {s t : I} (h : (s : ℝ) = lo t) : sBot s t = 0 := by
  refine projIcc_eq_zero ?_
  rw [h, lo]; have := two_sub_pos t; field_simp; ring

lemma sBot_of_eq_hi {s t : I} (h : (s : ℝ) = hi t) : sBot s t = 1 := by
  refine projIcc_eq_one ?_
  rw [h, hi]; have := two_sub_pos t; field_simp; ring

lemma tLeft_of_eq_lo {s t : I} (h : (s : ℝ) = lo t) : tLeft s t = 0 := by
  refine projIcc_eq_zero ?_
  have ht := two_sub_pos t
  have e : 1 - 2 * (s : ℝ) = (2 - t) / 2 := by rw [h, lo]; ring
  have hm : max (1 - 2 * (s : ℝ)) (1 / 2) = (2 - t) / 2 := by
    rw [e]; exact max_eq_left (by have := t.2.2; linarith)
  rw [hm]; field_simp; ring

lemma tRight_of_eq_hi {s t : I} (h : (s : ℝ) = hi t) : tRight s t = 0 := by
  refine projIcc_eq_zero ?_
  have ht := two_sub_pos t
  have e : 2 * (s : ℝ) - 1 = (2 - t) / 2 := by rw [h, hi]; ring
  have hm : max (2 * (s : ℝ) - 1) (1 / 2) = (2 - t) / 2 := by
    rw [e]; exact max_eq_left (by have := t.2.2; linarith)
  rw [hm]; field_simp; ring

lemma lo_lt_hi (t : I) : lo t < hi t := by
  rw [lo, hi]; have := two_sub_pos t; linarith

/-! ### The extension -/

section ext

variable {Y : Type*} [TopologicalSpace Y] (F : C(Cone f, Y)) (H : C((Unit ⊕ A) × I, Y))

/-- The extension on the cylinder. -/
noncomputable def gCyl (u : U) (s t : I) : Y :=
  if (s : ℝ) ≤ lo t then H (Sum.inl (), tLeft s t)
  else if hi t ≤ s then H (Sum.inr (f u), tRight s t) else F (cyl f u (sBot s t))

variable (h0 : ∀ e, H (e, 0) = F (coneEnd f e))
include h0

lemma continuous_gCyl : Continuous fun p : (U × I) × I => gCyl f F H p.1.1 p.1.2 p.2 := by
  have cs : Continuous fun p : (U × I) × I => (p.1.2 : ℝ) := continuous_subtype_val.comp (continuous_snd.comp continuous_fst)
  have clo : Continuous fun p : (U × I) × I => lo p.2 := by unfold lo; fun_prop
  have chi : Continuous fun p : (U × I) × I => hi p.2 := by unfold hi; fun_prop
  have cst : Continuous fun p : (U × I) × I => (p.1.2, p.2) := (continuous_snd.comp continuous_fst).prodMk continuous_snd
  refine Continuous.if_le ?_ (Continuous.if_le ?_ ?_ chi cs ?_) cs clo ?_
  · exact H.continuous.comp (continuous_const.prodMk (continuous_tLeft.comp cst :))
  · exact H.continuous.comp ((continuous_inr.comp (f.continuous.comp (continuous_fst.comp continuous_fst))).prodMk
      (continuous_tRight.comp cst :))
  · exact F.continuous.comp ((continuous_mk f).comp (continuous_inr.comp (continuous_inr.comp
      ((continuous_fst.comp continuous_fst).prodMk (continuous_sBot.comp cst :)))))
  · intro p hp
    show H (Sum.inr (f p.1.1), tRight p.1.2 p.2) = F (cyl f p.1.1 (sBot p.1.2 p.2))
    rw [tRight_of_eq_hi hp.symm, sBot_of_eq_hi hp.symm, h0, cyl_one]
  · intro p hp
    show H (Sum.inl (), tLeft p.1.2 p.2) = if hi p.2 ≤ (p.1.2 : ℝ) then _ else _
    rw [ite_eq_right (by rw [hp]; exact not_le.2 (lo_lt_hi p.2)), tLeft_of_eq_lo hp, sBot_of_eq_lo hp, h0, cyl_zero]
    rfl

omit h0 in
/-- The extension on the presentation `(* ⊔ A ⊔ U × I) × I`. -/
noncomputable def gPre : ConePre U A × I → Y :=
  Sum.elim (fun p : Unit × I => H (Sum.inl (), p.2))
    (Sum.elim (fun p : A × I => H (Sum.inr p.1, p.2)) (fun p : (U × I) × I => gCyl f F H p.1.1 p.1.2 p.2) ∘
      Homeomorph.sumProdDistrib) ∘ Homeomorph.sumProdDistrib

lemma continuous_gPre : Continuous (gPre f F H) := by
  refine Continuous.comp ?_ Homeomorph.sumProdDistrib.continuous
  refine (H.continuous.comp (continuous_const.prodMk continuous_snd)).sumElim ?_
  refine Continuous.comp ?_ Homeomorph.sumProdDistrib.continuous
  exact (H.continuous.comp ((continuous_inr.comp continuous_fst).prodMk continuous_snd)).sumElim
    (continuous_gCyl f F H h0)

omit h0 in
lemma gPre_cyl (u : U) (s t : I) : gPre f F H (Sum.inr (Sum.inr (u, s)), t) = gCyl f F H u s t := rfl

omit h0 in
lemma gPre_tip (t : I) : gPre f F H (Sum.inl (), t) = H (Sum.inl (), t) := rfl

omit h0 in
lemma gPre_end (a : A) (t : I) : gPre f F H (Sum.inr (Sum.inl a), t) = H (Sum.inr a, t) := rfl

omit h0 in
lemma gCyl_zero (u : U) (t : I) : gCyl f F H u 0 t = H (Sum.inl (), t) := by
  have hlo : ((0 : I) : ℝ) ≤ lo t := by rw [lo]; have := t.2.1; simp; linarith
  rw [gCyl, ite_eq_left hlo]
  congr 2
  refine projIcc_eq_val t ?_
  have : max (1 - 2 * ((0 : I) : ℝ)) (1 / 2) = 1 := by norm_num
  rw [this]; ring

omit h0 in
lemma gCyl_one (u : U) (t : I) : gCyl f F H u 1 t = H (Sum.inr (f u), t) := by
  have hlo : ¬ ((1 : I) : ℝ) ≤ lo t := by rw [lo]; have := t.2.2; simp; linarith
  have hhi : hi t ≤ ((1 : I) : ℝ) := by rw [hi]; have := t.2.1; simp; linarith
  rw [gCyl, ite_eq_right hlo, ite_eq_left hhi]
  congr 2
  refine projIcc_eq_val t ?_
  have : max (2 * ((1 : I) : ℝ) - 1) (1 / 2) = 1 := by norm_num
  rw [this]; ring

omit h0 in
/-- The extension on `M(f) × I`. -/
noncomputable def gCone : Cone f × I → Y := fun p =>
  lift f (fun x t => gPre f F H (x, t)) (fun u => funext fun t => gCyl_zero f F H u t)
    (fun u => funext fun t => gCyl_one f F H u t) p.1 p.2

/-- The inclusion of the ends `* ⊔ A ↪ M(f)` has
the homotopy extension property. -/
theorem cone_end_hep : ∃ G : C(Cone f × I, Y), (∀ x, G (x, 0) = F x) ∧ ∀ e t, G (coneEnd f e, t) = H (e, t) := by
  have hc : Continuous (gCone f F H) :=
    (isQuotientMap_mk f).continuous_lift_prod_left (g := gCone f F H) (continuous_gPre f F H h0)
  refine ⟨⟨gCone f F H, hc⟩, fun x => ?_, fun e t => ?_⟩
  · obtain ⟨p, rfl⟩ := Quot.exists_rep x
    show gPre f F H (p, 0) = F (mk f p)
    rcases p with ⟨⟩ | a | ⟨u, s⟩
    · exact h0 (Sum.inl ())
    · exact h0 (Sum.inr a)
    · rw [gPre_cyl, gCyl]
      have hlo : lo 0 = 0 := by rw [lo]; norm_num
      have hhi : hi 0 = 1 := by rw [hi]; norm_num
      split_ifs with h1 h2
      · have hs : s = 0 := Subtype.ext (le_antisymm (by rw [hlo] at h1; exact h1) s.2.1)
        subst hs
        rw [show tLeft 0 0 = 0 from projIcc_eq_zero (by norm_num), h0]
        exact (congrArg F (cyl_zero f u)).symm
      · have hs : s = 1 := Subtype.ext (le_antisymm s.2.2 (by rw [hhi] at h2; exact h2))
        subst hs
        rw [show tRight 1 0 = 0 from projIcc_eq_zero (by norm_num), h0]
        exact (congrArg F (cyl_one f u)).symm
      · congr 2
        refine projIcc_eq_val s ?_
        simp
  · rcases e with ⟨⟩ | a <;> rfl

end ext

/-- The cone tip is a closed cofibration. -/
theorem tip_pointHEP [T2Space U] [T2Space A] : PointHEP.{w} (Cone f) (Cone.tip f) := by
  refine ⟨?_, fun Y _ F Htip h0 => ?_⟩
  · have : ({Cone.tip f} : Set (Cone f)) = coneEnd f '' {Sum.inl ()} := by
      rw [image_singleton]; rfl
    rw [this]
    exact (isClosedEmbedding_coneEnd f).isClosedMap _ isClosed_singleton
  let H : C((Unit ⊕ A) × I, Y) :=
    ⟨Sum.elim (fun p : Unit × I => Htip p.2) (fun p : A × I => F (coneEnd f (Sum.inr p.1))) ∘
      Homeomorph.sumProdDistrib, ((Htip.continuous.comp continuous_snd).sumElim
        (F.continuous.comp ((continuous_coneEnd f).comp (continuous_inr.comp continuous_fst)))).comp
          Homeomorph.sumProdDistrib.continuous⟩
  have hH : ∀ e, H (e, 0) = F (coneEnd f e) := by
    rintro (⟨⟩ | a)
    · exact h0
    · rfl
  obtain ⟨G, hG0, hGe⟩ := cone_end_hep f F H hH
  exact ⟨G, hG0, fun t => hGe (Sum.inl ()) t⟩

end ConeTop

end StableAdams.AlgebraicPermutativeCategories
