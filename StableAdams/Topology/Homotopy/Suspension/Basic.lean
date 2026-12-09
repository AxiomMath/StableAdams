module

public import StableAdams.AlgebraicTopology.AdamsConjecture.SphereScheme.ComplexPoints.EuclideanCoordinates
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.LocallyConvex.AbsConvexOpen
import Mathlib.RingTheory.SimpleRing.Principal
import Mathlib.RingTheory.WittVector.IsPoly
import Mathlib.Tactic.Basify
import Mathlib.Tactic.ENatToNat
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.Polynomial.Basic
import Mathlib.Tactic.ReduceModChar
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Cones, unreduced suspensions and the Euclidean suspension homeomorphism
-/

open Topology Metric

namespace StableAdams.AlgebraicPermutativeCategories

universe u v

/-- The disjoint union `* ⊔ A ⊔ U × I` presenting the based cone. -/
abbrev ConePre (U : Type u) (A : Type v) := Unit ⊕ A ⊕ (U × unitInterval)

/-- The relations `(u,0) ∼ *` and `(u,1) ∼ f(u)`. -/
inductive ConeRel {U : Type u} {A : Type v} (f : U → A) : ConePre U A → ConePre U A → Prop
  | tip (u : U) : ConeRel f (.inr (.inr (u, 0))) (.inl ())
  | base (u : U) : ConeRel f (.inr (.inr (u, 1))) (.inr (.inl (f u)))

/-- The based mapping cone
`M(f) = (* ⊔ A ⊔ U × I)/((u,0) ∼ *, (u,1) ∼ f(u))`, pointed at the cone tip. -/
def Cone {U : Type u} {A : Type v} (f : U → A) : Type (max u v) := Quot (ConeRel f)

instance {U : Type u} {A : Type v} [TopologicalSpace U] [TopologicalSpace A] (f : U → A) :
    TopologicalSpace (Cone f) :=
  inferInstanceAs (TopologicalSpace (Quot (ConeRel f)))

/-- The cone tip, the basepoint of `M(f)`. -/
def Cone.tip {U : Type u} {A : Type v} (f : U → A) : Cone f := Quot.mk _ (.inl ())

/-- The unreduced suspension `Σ^u U = M(U → *)`, with vertices `v₋` (basepoint) and `v₊`. -/
abbrev Susp (U : Type u) : Type u := Cone (fun _ : U => ())

/-- The vertex `v₋` (the basepoint). -/
def Susp.vminus (U : Type u) : Susp U := Cone.tip _

/-- The vertex `v₊`. -/
def Susp.vplus (U : Type u) : Susp U := Quot.mk _ (.inr (.inl ()))

/-- The class of `(u, t)`. -/
def Susp.mk {U : Type u} (u : U) (t : unitInterval) : Susp U := Quot.mk _ (.inr (.inr (u, t)))

/-- The Euclidean sphere `S^d ⊆ E_{d+1}`. -/
noncomputable abbrev Sph (d : ℕ) := sphere (0 : E (d + 1)) 1

/-- Appending a last coordinate: `E_m × ℝ = E_{m+1}`. -/
noncomputable def appendCoord {m : ℕ} (v : E m) (h : ℝ) : E (m + 1) :=
  (EuclideanSpace.equiv (Fin (m + 1)) ℝ).symm (Fin.snoc (α := fun _ => ℝ) (v ·) h)

@[simp] lemma appendCoord_last {m : ℕ} (v : E m) (h : ℝ) : appendCoord v h (Fin.last m) = h := by
  simp [appendCoord]

@[simp] lemma appendCoord_castSucc {m : ℕ} (v : E m) (h : ℝ) (j : Fin m) :
    appendCoord v h j.castSucc = v j := by
  simp [appendCoord]

lemma norm_appendCoord_sq {m : ℕ} (v : E m) (h : ℝ) :
    ‖appendCoord v h‖ ^ 2 = ‖v‖ ^ 2 + h ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_castSucc]
  simp

lemma appendCoord_injective {m : ℕ} {v w : E m} {h k : ℝ} (e : appendCoord v h = appendCoord w k) :
    v = w ∧ h = k := by
  refine ⟨?_, by simpa using congrArg (fun z : E (m + 1) => z (Fin.last m)) e⟩
  ext j
  simpa using congrArg (fun z : E (m + 1) => z j.castSucc) e

/-- The north pole `N_m`, the last standard unit vector. -/
noncomputable def northPole (m : ℕ) : E (m + 1) := appendCoord 0 1

lemma norm_northPole (m : ℕ) : ‖northPole m‖ = 1 := by
  have := norm_appendCoord_sq (0 : E m) 1
  simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, one_pow,
    zero_add] at this
  rw [northPole]
  nlinarith [norm_nonneg (appendCoord (0 : E m) 1), sq_nonneg (‖appendCoord (0 : E m) 1‖ - 1)]

section suspension

variable {m : ℕ}

/-- The height `h = 1 - 2t` and radius `ρ = √(1 - h²)`. -/
noncomputable def suspHeight (t : unitInterval) : ℝ := 1 - 2 * (t : ℝ)

lemma suspHeight_sq_le (t : unitInterval) : suspHeight t ^ 2 ≤ 1 := by
  have := t.2.1; have := t.2.2
  unfold suspHeight; nlinarith

/-- The suspension coordinate formula on representatives. -/
noncomputable def suspPre : ConePre (sphere (0 : E m) 1) Unit → E (m + 1)
  | .inl () => appendCoord 0 1
  | .inr (.inl ()) => appendCoord 0 (-1)
  | .inr (.inr (u, t)) => appendCoord (Real.sqrt (1 - suspHeight t ^ 2) • (u : E m)) (suspHeight t)

lemma suspPre_respects : ∀ a b, ConeRel (fun _ : sphere (0 : E m) 1 => ()) a b →
    suspPre a = suspPre b := by
  rintro _ _ (⟨u⟩ | ⟨u⟩)
  · simp [suspPre, suspHeight]
  · simp [suspPre, suspHeight]; norm_num

lemma continuous_suspPre : Continuous (suspPre (m := m)) := by
  refine continuous_sum_dom.mpr ⟨continuous_const, continuous_sum_dom.mpr ⟨continuous_const, ?_⟩⟩
  have hh : Continuous fun p : sphere (0 : E m) 1 × unitInterval => suspHeight p.2 :=
    continuous_const.sub (continuous_const.mul (continuous_subtype_val.comp continuous_snd))
  have hv : Continuous fun p : sphere (0 : E m) 1 × unitInterval =>
      Real.sqrt (1 - suspHeight p.2 ^ 2) • (p.1 : E m) :=
    (Real.continuous_sqrt.comp (continuous_const.sub (hh.pow 2))).smul
      (continuous_subtype_val.comp continuous_fst)
  have : Continuous fun p : sphere (0 : E m) 1 × unitInterval =>
      appendCoord (Real.sqrt (1 - suspHeight p.2 ^ 2) • (p.1 : E m)) (suspHeight p.2) := by
    unfold appendCoord
    refine (EuclideanSpace.equiv (Fin (m + 1)) ℝ).symm.continuous.comp (continuous_pi fun j => ?_)
    refine Fin.lastCases ?_ (fun i => ?_) j
    · simpa using hh
    · have := (EuclideanSpace.proj i).continuous.comp hv
      simpa [Function.comp_def] using this
  exact this

lemma norm_suspPre (a : ConePre (sphere (0 : E m) 1) Unit) : ‖suspPre a‖ = 1 := by
  have key : ‖suspPre a‖ ^ 2 = 1 := by
    rcases a with ⟨⟩ | ⟨⟩ | ⟨u, t⟩
    · simp [suspPre, norm_appendCoord_sq]
    · simp [suspPre, norm_appendCoord_sq]
    · simp only [suspPre, norm_appendCoord_sq, norm_smul, Real.norm_eq_abs, mul_pow,
        sq_abs, Real.sq_sqrt (sub_nonneg.mpr (suspHeight_sq_le t))]
      rw [show ‖(u : E m)‖ = 1 from by simpa using u.2]
      ring
  nlinarith [norm_nonneg (suspPre a), sq_nonneg (‖suspPre a‖ - 1)]

/-- The suspension map `Σ^u S^{m-1} ⟶ S^m`. -/
noncomputable def suspToSphere : Susp (sphere (0 : E m) 1) → sphere (0 : E (m + 1)) 1 :=
  Quot.lift (fun a => ⟨suspPre a, by simpa using norm_suspPre a⟩)
    (fun a b h => Subtype.ext (suspPre_respects a b h))

lemma continuous_suspToSphere : Continuous (suspToSphere (m := m)) :=
  continuous_quot_lift _ (continuous_suspPre.subtype_mk _)

lemma Susp.mk_zero (u : sphere (0 : E m) 1) : Susp.mk u 0 = Susp.vminus _ :=
  Quot.sound (ConeRel.tip u)

lemma Susp.mk_one (u : sphere (0 : E m) 1) : Susp.mk u 1 = Susp.vplus _ :=
  Quot.sound (ConeRel.base u)

lemma suspHeight_inj {t t' : unitInterval} (h : suspHeight t = suspHeight t') : t = t' := by
  apply Subtype.ext; unfold suspHeight at h; linarith

lemma suspToSphere_injective : Function.Injective (suspToSphere (m := m)) := by
  intro x y hxy
  induction x using Quot.ind with | mk a => ?_
  induction y using Quot.ind with | mk b => ?_
  have h : suspPre a = suspPre b := congrArg Subtype.val hxy
  have tip_eq : ∀ (u : sphere (0 : E m) 1) (t : unitInterval), suspHeight t = 1 →
      (Quot.mk _ (.inr (.inr (u, t))) : Susp (sphere (0 : E m) 1)) = Quot.mk _ (.inl ()) := by
    intro u t ht
    have : t = 0 := suspHeight_inj (by rw [ht]; simp [suspHeight])
    subst this; exact Susp.mk_zero u
  have top_eq : ∀ (u : sphere (0 : E m) 1) (t : unitInterval), suspHeight t = -1 →
      (Quot.mk _ (.inr (.inr (u, t))) : Susp (sphere (0 : E m) 1)) = Quot.mk _ (.inr (.inl ())) := by
    intro u t ht
    have : t = 1 := suspHeight_inj (by rw [ht]; simp [suspHeight]; norm_num)
    subst this; exact Susp.mk_one u
  rcases a with ⟨⟩ | ⟨⟩ | ⟨u, t⟩ <;> rcases b with ⟨⟩ | ⟨⟩ | ⟨u', t'⟩
  · rfl
  · have := (appendCoord_injective h).2; norm_num at this
  · exact (tip_eq u' t' (appendCoord_injective h).2.symm).symm
  · have := (appendCoord_injective h).2; norm_num at this
  · rfl
  · exact (top_eq u' t' (appendCoord_injective h).2.symm).symm
  · exact tip_eq u t (appendCoord_injective h).2
  · exact top_eq u t (appendCoord_injective h).2
  · obtain ⟨hv, hh⟩ := appendCoord_injective h
    have htt := suspHeight_inj hh
    subst htt
    by_cases h0 : suspHeight t = 1
    · rw [tip_eq u t h0, tip_eq u' t h0]
    by_cases h1 : suspHeight t = -1
    · rw [top_eq u t h1, top_eq u' t h1]
    have hlt : suspHeight t ^ 2 < 1 := by
      rcases lt_or_eq_of_le (suspHeight_sq_le t) with hl | hl
      · exact hl
      · exfalso
        rcases mul_self_eq_one_iff.mp (by nlinarith : suspHeight t * suspHeight t = 1) with e | e
        · exact h0 e
        · exact h1 e
    have hρ : 0 < Real.sqrt (1 - suspHeight t ^ 2) := Real.sqrt_pos.mpr (by linarith)
    have : (u : E m) = u' := smul_right_injective _ hρ.ne' hv
    rw [Subtype.ext this]

lemma eq_appendCoord (w : E (m + 1)) :
    w = appendCoord ((EuclideanSpace.equiv (Fin m) ℝ).symm fun j => w j.castSucc) (w (Fin.last m)) := by
  ext j
  refine Fin.lastCases ?_ (fun i => ?_) j
  · simp
  · simp

lemma suspToSphere_surjective : Function.Surjective (suspToSphere (m := m)) := by
  rintro ⟨w, hw⟩
  set v : E m := (EuclideanSpace.equiv (Fin m) ℝ).symm fun j => w j.castSucc
  set h := w (Fin.last m)
  have hwv : w = appendCoord v h := eq_appendCoord w
  have hn : ‖v‖ ^ 2 + h ^ 2 = 1 := by
    rw [← norm_appendCoord_sq, ← hwv, show ‖w‖ = 1 by simpa using hw]; norm_num
  by_cases h0 : h = 1
  · refine ⟨Susp.vminus _, Subtype.ext ?_⟩
    have : ‖v‖ = 0 := by nlinarith [norm_nonneg v]
    change appendCoord 0 1 = w
    rw [hwv, norm_eq_zero.mp this, h0]
  by_cases h1 : h = -1
  · refine ⟨Susp.vplus _, Subtype.ext ?_⟩
    have : ‖v‖ = 0 := by nlinarith [norm_nonneg v]
    change appendCoord 0 (-1) = w
    rw [hwv, norm_eq_zero.mp this, h1]
  have hlt : h ^ 2 < 1 := by
    rcases lt_or_eq_of_le (show h ^ 2 ≤ 1 by nlinarith [sq_nonneg ‖v‖]) with hl | hl
    · exact hl
    · exfalso
      rcases mul_self_eq_one_iff.mp (by nlinarith : h * h = 1) with e | e
      · exact h0 e
      · exact h1 e
  have hρ : 0 < Real.sqrt (1 - h ^ 2) := Real.sqrt_pos.mpr (by linarith)
  have hρ2 : Real.sqrt (1 - h ^ 2) ^ 2 = ‖v‖ ^ 2 := by
    rw [Real.sq_sqrt (by linarith)]; linarith
  have hρv : Real.sqrt (1 - h ^ 2) = ‖v‖ := by
    have := hρ.le
    nlinarith [norm_nonneg v, sq_nonneg (Real.sqrt (1 - h ^ 2) - ‖v‖),
      sq_nonneg (Real.sqrt (1 - h ^ 2) + ‖v‖)]
  let u : sphere (0 : E m) 1 := ⟨(Real.sqrt (1 - h ^ 2))⁻¹ • v, by
    simp [norm_smul, hρv.symm, abs_of_pos hρ, hρ.ne']⟩
  have hh1 : -1 ≤ h := by nlinarith
  have hh2 : h ≤ 1 := by nlinarith
  let t : unitInterval := ⟨(1 - h) / 2, by constructor <;> linarith⟩
  have ht : suspHeight t = h := by simp [suspHeight, t]; ring
  refine ⟨Susp.mk u t, Subtype.ext ?_⟩
  change appendCoord (Real.sqrt (1 - suspHeight t ^ 2) • ((Real.sqrt (1 - h ^ 2))⁻¹ • v))
    (suspHeight t) = w
  rw [ht, smul_smul, mul_inv_cancel₀ hρ.ne', one_smul, ← hwv]

/-- The pointed
homeomorphism `Σ^u S^{m-1} ≃ S^m`, `[u,t] ↦ (√(1-(1-2t)²) u, 1-2t)`, sending `v₋` to the last
pole `N_m` and `v₊` to `-N_m`. -/
noncomputable def suspSphereHomeomorph :
    Susp (sphere (0 : E m) 1) ≃ₜ sphere (0 : E (m + 1)) 1 :=
  have : CompactSpace (sphere (0 : E m) 1) := isCompact_iff_compactSpace.mp (isCompact_sphere 0 1)
  have : CompactSpace (Susp (sphere (0 : E m) 1)) :=
    inferInstanceAs (CompactSpace (Quot (ConeRel (fun _ : sphere (0 : E m) 1 => ()))))
  Continuous.homeoOfEquivCompactToT2
    (f := Equiv.ofBijective _ ⟨suspToSphere_injective, suspToSphere_surjective⟩)
    continuous_suspToSphere

theorem unreduced_euclidean_suspension_homeomorphism :
    (∀ x, (suspSphereHomeomorph (m := m) x : E (m + 1)) = (suspToSphere x : E (m + 1))) ∧
    (∀ (u : sphere (0 : E m) 1) (t : unitInterval),
      (suspSphereHomeomorph (Susp.mk u t) : E (m + 1)) =
        appendCoord (Real.sqrt (1 - (1 - 2 * (t : ℝ)) ^ 2) • (u : E m)) (1 - 2 * (t : ℝ))) ∧
    ((suspSphereHomeomorph (Susp.vminus _) : sphere (0 : E (m + 1)) 1) : E (m + 1)) = northPole m ∧
    ((suspSphereHomeomorph (Susp.vplus _) : sphere (0 : E (m + 1)) 1) : E (m + 1)) =
      -northPole m := by
  refine ⟨fun x => rfl, fun u t => rfl, rfl, ?_⟩
  change appendCoord 0 (-1) = -appendCoord 0 1
  ext j
  refine Fin.lastCases ?_ (fun i => ?_) j
  · simp
  · simp

end suspension

end StableAdams.AlgebraicPermutativeCategories
