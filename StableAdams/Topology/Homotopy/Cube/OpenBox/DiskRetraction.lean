module

public import StableAdams.Topology.Homotopy.Cofibration.LiftCoverClosed
public import StableAdams.Topology.Homotopy.Cube.Disk
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar

@[expose] public section

/-
Copyright (c) 2026 Jiazhen Xia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jiazhen Xia

Adapted from https://github.com/jzxia/WhiteheadTheorem (Apache 2.0), by way of https://github.com/Vilin97/lean-pool.
-/

namespace StableAdams.GammaSpaceHomotopyTheory.Whitehead

/-!
# Homotopy extension for the boundary inclusion of the disk

On the jar `Jar n = 𝔻 n × I`, a map `f` on the bottom `𝔻 n × {0}` and a homotopy `H` on the wall
`∂𝔻 n × I` that agree on `∂𝔻 n × {0}` extend to a map `homotopyExtension n f H hf` on the whole
jar, glued from projections of the closed pieces `mid` and `rim` onto the bottom and the wall.
-/

universe u

open TopCat _root_.TopCat
open scoped Topology _root_.Topology unitInterval _root_.unitInterval

namespace HEP

/-- `Jar` -/
abbrev Jar (n : ℕ) := disk.{u} n × I

namespace Jar

/-- `mid` -/
def mid (n : ℕ) : Set (Jar.{u} n) := {⟨ ⟨⟨x, _⟩⟩, ⟨y, _⟩ ⟩ | ‖x‖ ≤ 1 - y / 2}
/-- `rim` -/
def rim (n : ℕ) : Set (Jar.{u} n) := {⟨ ⟨⟨x, _⟩⟩, ⟨y, _⟩ ⟩ | ‖x‖ ≥ 1 - y / 2}

/-- `closedCover` -/
def closedCover (n : ℕ) : Fin 2 → Set (Jar.{u} n) := ![mid n, rim n]

lemma continuous_sub_div_two : Continuous fun (y : ℝ) ↦ 1 - y / 2 :=
  (continuous_sub_left _).comp <| continuous_mul_const _

lemma isClosed_mid (n : ℕ) : IsClosed (mid n) :=
  continuous_iff_isClosed.mp (continuous_uliftDown.subtype_val.norm.prodMap continuous_id)
    {⟨x, y, _⟩ : ℝ × I | x ≤ 1 - y / 2} <| isClosed_le continuous_fst <|
    continuous_sub_div_two.comp <| continuous_subtype_val.comp continuous_snd

lemma isClosed_rim (n : ℕ) : IsClosed (rim n) :=
  continuous_iff_isClosed.mp (continuous_uliftDown.subtype_val.norm.prodMap continuous_id)
    {⟨x, y, _⟩ : ℝ × I | x ≥ 1 - y / 2} <| isClosed_le
    (continuous_sub_div_two.comp <| continuous_subtype_val.comp continuous_snd) continuous_fst

/-- `midProjToFun` -/
noncomputable def midProjToFun (n : ℕ) : mid.{u} n → disk.{u} n := fun p ↦ ⟨{
  -- Note: pattern matching is done inside `toFun` to make `Continuous.subtype_mk` work
  val := (2 / (2 - ((p.1.2 : I) : ℝ))) • p.1.1.down.val,
  property := by
    obtain ⟨⟨ ⟨⟨x, _⟩⟩, ⟨y, _, _⟩ ⟩, hxy⟩ := p
    dsimp only [Int.ofNat_eq_natCast, Set.coe_ofPred, Set.mem_ofPred_eq]
    rw [Metric.mem_closedBall]
    rw [dist_zero_right, norm_smul, norm_div, RCLike.norm_ofNat, Real.norm_eq_abs]
    have : 0 < |2 - y| := lt_of_le_of_ne (abs_nonneg _) (abs_ne_zero.mpr (by linarith)).symm
    rw [← le_div_iff₀' (div_pos (by norm_num) this), one_div, inv_div]
    have : |(2 : ℝ)| = 2  := by apply abs_eq_self.mpr; norm_num
    nth_rw 2 [← this]
    rw [← abs_div, sub_div, div_self (by norm_num), le_abs]
    exact Or.inl hxy }⟩

lemma continuous_midProjToFun (n : ℕ) : Continuous (midProjToFun.{u} n) := by
  refine continuous_uliftUp.comp ?_
  refine Continuous.subtype_mk ?_ _
  have hy : Continuous (fun p : mid.{u} n => ((p.1.2 : I) : ℝ)) :=
    continuous_subtype_val.comp (continuous_snd.comp continuous_subtype_val)
  have hden : Continuous (fun p : mid.{u} n => (2 : ℝ) - ((p.1.2 : I) : ℝ)) :=
    continuous_const.sub hy
  have hden_ne (p : mid.{u} n) : (2 : ℝ) - ((p.1.2 : I) : ℝ) ≠ 0 := by
    have hy_le : ((p.1.2 : I) : ℝ) ≤ 1 := (p.1.2 : I).property.2
    linarith
  have hcoeff : Continuous (fun p : mid.{u} n =>
      (2 : ℝ) / ((2 : ℝ) - ((p.1.2 : I) : ℝ))) :=
    continuous_const.div hden hden_ne
  have hx : Continuous (fun p : mid.{u} n => p.1.1.down.val) :=
    continuous_subtype_val.comp
      (continuous_uliftDown.comp (continuous_fst.comp continuous_subtype_val))
  exact hcoeff.smul hx

/-- `midProj` -/
noncomputable def midProj (n : ℕ) : C(mid n, 𝔻 n) :=
  ⟨midProjToFun n, continuous_midProjToFun n⟩

lemma rim_fst_ne_zero (n : ℕ) : ∀ p : rim n, ‖p.val.fst.down.val‖ ≠ 0 :=
  fun ⟨⟨ ⟨⟨x, _⟩⟩, ⟨y, _, _⟩ ⟩, hxy⟩ ↦ by
    conv => lhs; arg 1; dsimp
    change ‖x‖ ≥ 1 - y / 2 at hxy
    linarith

/-- `rimProjFstToFun` -/
noncomputable def rimProjFstToFun (n : ℕ) : rim.{u} n → diskBoundary.{u} n := fun p ↦ ⟨{
  val := (1 / ‖p.1.1.down.val‖) • p.1.1.down.val
  property := by
    obtain ⟨⟨ ⟨⟨x, _⟩⟩, ⟨y, yl, yr⟩ ⟩, hxy⟩ := p
    simp only [one_div, mem_sphere_iff_norm, sub_zero, norm_smul, norm_inv, norm_norm]
    change ‖x‖ ≥ 1 - y / 2 at hxy
    exact inv_mul_cancel₀ (by linarith) }⟩

lemma continuous_rimProjFstToFun (n : ℕ) : Continuous (rimProjFstToFun.{u} n) := by
  refine continuous_uliftUp.comp ?_
  refine Continuous.subtype_mk ?_ _
  have hx : Continuous (fun p : rim.{u} n => p.1.1.down.val) :=
    continuous_subtype_val.comp
      (continuous_uliftDown.comp (continuous_fst.comp continuous_subtype_val))
  have hnorm : Continuous (fun p : rim.{u} n => ‖p.1.1.down.val‖) :=
    continuous_norm.comp hx
  have hcoeff : Continuous (fun p : rim.{u} n =>
      (1 : ℝ) / ‖p.1.1.down.val‖) :=
    continuous_const.div hnorm (rim_fst_ne_zero n)
  exact (continuous_smul (M := ℝ) (X := EuclideanSpace ℝ (Fin n))).comp
    (hcoeff.prodMk hx)

/-- `rimProjFst` -/
noncomputable def rimProjFst (n : ℕ) : C(rim n, ∂𝔻 n) :=
  ⟨rimProjFstToFun n, continuous_rimProjFstToFun n⟩

/-- `rimProjSndToFun` -/
noncomputable def rimProjSndToFun (n : ℕ) : rim n → I := fun p ↦ {
  val := (((p.1.2 : I) : ℝ) - 2) / ‖p.1.1.down.val‖ + 2
  property := by
    obtain ⟨⟨ ⟨⟨x, hx⟩⟩, ⟨y, _, _⟩ ⟩, hxy⟩ := p
    simp only [Set.mem_Icc]
    rw [Metric.mem_closedBall, dist_zero_right] at hx
    change ‖x‖ ≥ 1 - y / 2 at hxy
    have : ‖x‖ > 0 := by linarith
    constructor
    all_goals rw [← add_le_add_iff_right (-2)]
    · rw [← neg_le_neg_iff, add_neg_cancel_right, zero_add, neg_neg]
      rw [← neg_div, neg_sub, div_le_iff₀ (by assumption)]; linarith
    · rw [add_assoc, add_neg_cancel, add_zero, div_le_iff₀ (by assumption)]; linarith}

lemma continuous_rimProjSndToFun (n : ℕ) : Continuous (rimProjSndToFun n) := by
  refine Continuous.subtype_mk ?_ _
  exact (continuous_add_const _).comp <| Continuous.div₀
    ((continuous_sub_right _).comp <| continuous_subtype_val.comp <|
      continuous_snd.comp <| continuous_subtype_val)
    (continuous_norm.comp <| continuous_subtype_val.comp <| continuous_uliftDown.comp <|
      continuous_fst.comp <| continuous_subtype_val) <| rim_fst_ne_zero n

/-- `rimProjSnd` -/
noncomputable def rimProjSnd (n : ℕ) : C(rim n, I) :=
  ⟨rimProjSndToFun n, continuous_rimProjSndToFun n⟩

/-- `rimProj` -/
noncomputable def rimProj (n : ℕ) : C(rim n, ∂𝔻 n × I) :=
  ContinuousMap.prodMk (rimProjFst n) (rimProjSnd n)

/-- `proj` -/
noncomputable def proj (n : ℕ) {Y : Type*} [TopologicalSpace Y]
    (f : C(𝔻 n, Y)) (H : C(∂𝔻 n × I, Y)) : ∀ i, C(closedCover n i, Y) :=
  Fin.cons (f.comp (midProj n)) <| Fin.cons (H.comp (rimProj n)) finZeroElim

lemma proj_compatible (n : ℕ) {Y : Type*} [TopologicalSpace Y]
    (f : C(𝔻 n, Y)) (H : C(∂𝔻 n × I, Y)) (hf : f ∘ diskBoundaryIncl n = H ∘ (·, 0)) :
    ∀ (p : Jar n) (hp0 : p ∈ closedCover n 0) (hp1 : p ∈ closedCover n 1),
    proj n f H 0 ⟨p, hp0⟩ = proj n f H 1 ⟨p, hp1⟩ :=
  fun ⟨⟨⟨x, hx⟩⟩, ⟨y, hy0, hy1⟩⟩ hp0 hp1 ↦ by
    change f (midProj n _) = H (rimProj n _)
    change ‖x‖ ≤ 1 - y / 2 at hp0
    change ‖x‖ ≥ 1 - y / 2 at hp1
    have : ‖x‖ = 1 - y / 2 := by linarith only [hp0, hp1]
    let q : ∂𝔻 n := ⟨ (2 / (2 - y)) • x, by
      simp only [mem_sphere_iff_norm, sub_zero, norm_smul, norm_div, RCLike.norm_ofNat,
        Real.norm_eq_abs]
      rw [this, abs_of_pos (by linarith), div_mul_eq_mul_div, div_eq_iff (by linarith)]
      rw [mul_sub, mul_one, ← mul_comm_div, div_self (by norm_num), one_mul, one_mul] ⟩
    let p : Jar n := (⟨⟨x, hx⟩⟩, ⟨y, hy0, hy1⟩)
    change f (midProj n ⟨p, hp0⟩) = H (rimProj n ⟨p, hp1⟩)
    have hmid : midProj n ⟨p, hp0⟩ = diskBoundaryIncl n q := by
      rfl
    have hfst : rimProjFst n ⟨p, hp1⟩ = q := by
      have hscalar : (1 / ‖x‖ : ℝ) = 2 / (2 - y) := by
        rw [this]
        rw [div_eq_div_iff (by linarith) (by linarith)]
        ring
      have hvec : (1 / ‖x‖) • x = (2 / (2 - y)) • x := congrArg (· • x) hscalar
      exact ULift.ext (Subtype.ext hvec)
    have hsnd : rimProjSnd n ⟨p, hp1⟩ = (0 : I) := by
      apply Subtype.ext
      change (y - 2) / ‖x‖ + 2 = 0
      rw [this]
      have hdiv : (y - 2) / (1 - y / 2) = -2 := by
        apply (div_eq_iff (by linarith)).2
        ring
      rw [hdiv]
      ring
    have hrim : rimProj n ⟨p, hp1⟩ = (q, 0) := by
      change (rimProjFst n ⟨p, hp1⟩, rimProjSnd n ⟨p, hp1⟩) = (q, 0)
      rw [hfst, hsnd]
    rw [hmid, hrim]
    change (f ∘ diskBoundaryIncl n) q = (H ∘ (·, 0)) q
    rw [hf]

lemma proj_compatible' (n : ℕ) {Y : Type*} [TopologicalSpace Y]
    (f : C(𝔻 n, Y)) (H : C(∂𝔻 n × I, Y)) (hf : f ∘ diskBoundaryIncl n = H ∘ (·, 0)) :
    ∀ (i j) (p : Jar n) (hpi : p ∈ closedCover n i) (hpj : p ∈ closedCover n j),
    proj n f H i ⟨p, hpi⟩ = proj n f H j ⟨p, hpj⟩ := by
  intro ⟨i, hi⟩ ⟨j, hj⟩ p hpi hpj
  interval_cases i <;> (interval_cases j <;> (try simp only [Fin.zero_eta, Fin.mk_one]))
  · exact proj_compatible n f H hf p hpi hpj
  · exact Eq.symm <| proj_compatible n f H hf p hpj hpi

lemma closedCover_isCover (n : ℕ) : ∀ (p : Jar n), ∃ i, p ∈ closedCover n i :=
  fun ⟨⟨x, _⟩, ⟨y, _⟩⟩ ↦ by
    by_cases h : ‖x‖ ≤ 1 - y / 2
    · use 0; exact h
    · use 1; change ‖x‖ ≥ 1 - y / 2; linarith

lemma closedCover_isClosed (n : ℕ) : ∀ i, IsClosed (closedCover n i) := fun ⟨i, hi⟩ ↦ by
  interval_cases i
  exacts [isClosed_mid n, isClosed_rim n]

/-- `homotopyExtension` -/
noncomputable def homotopyExtension (n : ℕ) {Y : Type*} [TopologicalSpace Y]
    (f : C(𝔻 n, Y)) (H : C(∂𝔻 n × I, Y))
    (hf : f ∘ diskBoundaryIncl n = H ∘ (·, 0)) : C(Jar n, Y) :=
  ContinuousMap.liftCoverClosed (closedCover n) (proj n f H) (proj_compatible' n f H hf)
    (closedCover_isCover n) (closedCover_isClosed n)

-- The triangle involving the bottom (i.e., `𝔻 (n + 1)`) of the jar commutes.
lemma homotopyExtension_bottom_commutes (n : ℕ) {Y : Type*} [TopologicalSpace Y]
    (f : C(𝔻 n, Y)) (H : C(∂𝔻 n × I, Y)) (hf : f ∘ diskBoundaryIncl n = H ∘ (·, 0)) :
    ⇑f = homotopyExtension n f H hf ∘ (·, 0) := by
  ext p
  change _ = homotopyExtension n f H hf (p, 0)
  have hp : (p, 0) ∈ closedCover n 0 := by
    obtain ⟨x, hx⟩ := p
    change ‖x‖ ≤ 1 - 0 / 2
    simp_all
  conv_rhs => equals (proj n f H 0) ⟨(p, 0), hp⟩ => apply ContinuousMap.liftCoverClosed_coe'
  change f p = f (midProj n ⟨(p, 0), hp⟩)
  have hmid : midProj n ⟨(p, 0), hp⟩ = p := by
    apply ULift.ext
    apply Subtype.ext
    change (2 / (2 - (0 : ℝ))) • p.down.val = p.down.val
    norm_num
  rw [hmid]

-- The triangle involving the wall (i.e., `𝕊 n × I`) of the jar commutes.
lemma homotopyExtension_wall_commutes (n : ℕ) {Y : Type*} [TopologicalSpace Y]
    (f : C(𝔻 n, Y)) (H : C(∂𝔻 n × I, Y)) (hf : f ∘ diskBoundaryIncl n = H ∘ (·, 0)) :
    ⇑H = homotopyExtension n f H hf ∘ Prod.map (diskBoundaryIncl n) id := by
  ext ⟨⟨x, hx⟩, ⟨y, hy⟩⟩
  let q := diskBoundaryIncl n ⟨x, hx⟩
  change _ = homotopyExtension n f H hf ⟨q, ⟨y, hy⟩⟩
  have hq : ⟨q, ⟨y, hy⟩⟩ ∈ closedCover n 1 := by
    change ‖x‖ ≥ 1 - y / 2
    rw [mem_sphere_zero_iff_norm.mp hx]
    obtain ⟨_, _⟩ := hy
    linarith
  conv_rhs => equals (proj n f H 1) ⟨⟨q, ⟨y, hy⟩⟩, hq⟩ => apply ContinuousMap.liftCoverClosed_coe'
  change H _ = (H.comp (rimProj n)) ⟨(q, ⟨y, hy⟩), hq⟩
  rw [ContinuousMap.comp_apply]
  have hrim : rimProj n ⟨(q, ⟨y, hy⟩), hq⟩ = (⟨x, hx⟩, ⟨y, hy⟩) := by
    apply Prod.ext
    · have hnorm : ‖x‖ = (1 : ℝ) := mem_sphere_zero_iff_norm.mp hx
      have hsmul : (1 / ‖x‖) • x = x := by
        rw [hnorm, div_one, one_smul]
      exact ULift.ext (Subtype.ext hsmul)
    · change rimProjSnd n _ = (⟨y, hy⟩ : I)
      apply Subtype.ext
      change (y - 2) / ‖x‖ + 2 = y
      rw [mem_sphere_zero_iff_norm.mp hx, div_one, sub_add_cancel]
  rw [hrim]

end Jar

end HEP

end StableAdams.GammaSpaceHomotopyTheory.Whitehead
