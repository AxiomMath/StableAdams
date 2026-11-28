module

public import StableAdams.Topology.Homotopy.MappingCone.Height

import all TauCeti.Topology.Homotopy.Extension.Basic

import all TauCeti.AlgebraicTopology.Singular.Excision
public import TauCeti.Topology.Homotopy.Extension.Basic

@[expose] public section

set_option backward.privateInPublic true

/-!
# The mapping-cone base is a closed cofibration

A direct retraction of the cylinder onto its initial face together with
all lines over the base avoids any division by the cone height.  The
resulting homotopy extension property is useful good-pair geometry; it
still needs a separate singular-cohomology comparison theorem to identify
cohomology of the pair with cohomology of the base-collapsed quotient.
-/

noncomputable section

namespace StableAdams.SphereKTheory.TopologicalMappingCone

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

/-- Move a cylinder point toward its base, by time `s`. The apex stays
fixed, so this descends through the mapping-cone quotient. -/
def extensionSlideHeight (t s : unitInterval) : unitInterval :=
  ⟨max 0 ((t : ℝ) - (s : ℝ) * (1 - (t : ℝ))), by
    constructor
    · exact le_max_left _ _
    · apply max_le
      · exact zero_le_one
      · have hp : 0 ≤ (s : ℝ) * (1 - (t : ℝ)) :=
          mul_nonneg s.2.1 (sub_nonneg.mpr t.2.2)
        linarith [t.2.2]⟩

@[simp] theorem extensionSlideHeight_zero_height (s : unitInterval) :
    extensionSlideHeight 0 s = 0 := by
  ext
  change max (0 : ℝ) ((0 : ℝ) - (s : ℝ) * (1 - 0)) = 0
  simp [max_eq_left (neg_nonpos.mpr s.2.1)]

@[simp] theorem extensionSlideHeight_one_height (s : unitInterval) :
    extensionSlideHeight 1 s = 1 := by
  ext
  norm_num [extensionSlideHeight]

@[simp] theorem extensionSlideHeight_zero_time (t : unitInterval) :
    extensionSlideHeight t 0 = t := by
  ext
  change max 0 ((t : ℝ) - 0 * (1 - (t : ℝ))) = (t : ℝ)
  simpa using max_eq_right t.2.1

/-- Time at least twice the original height moves a cylinder point all
the way to the base. -/
theorem extensionSlideHeight_eq_zero_of_twice_le (t s : unitInterval)
    (h : 2 * (t : ℝ) ≤ (s : ℝ)) : extensionSlideHeight t s = 0 := by
  have ht : (t : ℝ) ≤ 1 / 2 := by linarith [s.2.2]
  have hbase : (t : ℝ) ≤ 2 * (t : ℝ) * (1 - (t : ℝ)) := by
    nlinarith [mul_nonneg t.2.1 (by linarith : 0 ≤ 1 - 2 * (t : ℝ))]
  have hmul : 2 * (t : ℝ) * (1 - (t : ℝ)) ≤
      (s : ℝ) * (1 - (t : ℝ)) :=
    mul_le_mul_of_nonneg_right h (sub_nonneg.mpr t.2.2)
  apply Subtype.ext
  change max 0 ((t : ℝ) - (s : ℝ) * (1 - (t : ℝ))) = 0
  exact max_eq_left (by linarith)

theorem continuous_extensionSlideHeight :
    Continuous fun p : unitInterval × unitInterval =>
      extensionSlideHeight p.1 p.2 := by
  unfold extensionSlideHeight
  fun_prop

/-- The raw cylinder retraction before descending the endpoint quotient. -/
private def extensionSlideRaw (f : C(X, Y))
    (p : Carrier X Y × unitInterval) : Space f :=
  match p.1 with
  | Sum.inl y => base f y
  | Sum.inr (Sum.inl (x, t)) => cylinder f (x, extensionSlideHeight t p.2)
  | Sum.inr (Sum.inr _) => apex f

private theorem continuous_extensionSlideRaw (f : C(X, Y)) :
    Continuous (extensionSlideRaw f) := by
  have hb : Continuous (fun p : Y × unitInterval => base f p.1) :=
    (base f).continuous.comp continuous_fst
  have hc : Continuous (fun p : (X × unitInterval) × unitInterval =>
      cylinder f (p.1.1, extensionSlideHeight p.1.2 p.2)) := by
    apply (cylinder f).continuous.comp
    apply Continuous.prodMk continuous_fst.fst
    exact continuous_extensionSlideHeight.comp
      (continuous_fst.snd.prodMk continuous_snd)
  have ha : Continuous (fun _ : PUnit.{1} × unitInterval => apex f) := continuous_const
  have hi : Continuous (fun p : ((X × unitInterval) ⊕ PUnit.{1}) × unitInterval =>
      match p.1 with
      | Sum.inl (x, t) => cylinder f (x, extensionSlideHeight t p.2)
      | Sum.inr _ => apex f) := by
    have hh := (hc.sumElim ha).comp
      (Homeomorph.sumProdDistrib (X := X × unitInterval) (Y := PUnit.{1})
        (Z := unitInterval)).continuous
    convert hh using 1
    funext p
    rcases p with ⟨a, s⟩
    rcases a with q | u <;> rfl
  have hh := (hb.sumElim hi).comp
    (Homeomorph.sumProdDistrib (X := Y) (Y := (X × unitInterval) ⊕ PUnit.{1})
      (Z := unitInterval)).continuous
  have heq : extensionSlideRaw f =
      (Sum.elim (fun p : Y × unitInterval => base f p.1)
        (fun p : ((X × unitInterval) ⊕ PUnit.{1}) × unitInterval =>
          match p.1 with
          | Sum.inl (x, t) => cylinder f (x, extensionSlideHeight t p.2)
          | Sum.inr _ => apex f)) ∘
      (Homeomorph.sumProdDistrib :
        (Carrier X Y) × unitInterval ≃ₜ
          (Y × unitInterval) ⊕
            (((X × unitInterval) ⊕ PUnit.{1}) × unitInterval)) := by
    funext p
    rcases p with ⟨a, s⟩
    rcases a with y | q
    · rfl
    · rcases q with p | u <;> rfl
  rw [heq]
  exact hh

private theorem extensionSlideRaw_respects (f : C(X, Y)) (s : unitInterval)
    (a b : Carrier X Y) (hab : Rel f a b) :
    extensionSlideRaw f (a, s) = extensionSlideRaw f (b, s) := by
  rcases hab with ⟨x, ha, hb⟩ | ⟨x, ha, hb⟩
  · rw [ha, hb]
    change base f (f x) = cylinder f (x, extensionSlideHeight 0 s)
    simp
  · rw [ha, hb]
    change cylinder f (x, extensionSlideHeight 1 s) = apex f
    simp

/-- A continuous height slide on the mapping cone. -/
def extensionSlide (f : C(X, Y)) : C(Space f × unitInterval, Space f) := by
  let q : Space f × unitInterval → Space f := fun p =>
    Quot.lift (fun a => extensionSlideRaw f (a, p.2))
      (extensionSlideRaw_respects f p.2) p.1
  have hq : Continuous q :=
    isQuotientMap_quot_mk.continuous_lift_prod_left (continuous_extensionSlideRaw f)
  exact ⟨q, hq⟩

@[simp] theorem extensionSlide_base (f : C(X, Y)) (y : Y) (s : unitInterval) :
    extensionSlide f (base f y, s) = base f y := rfl

@[simp] theorem extensionSlide_cylinder (f : C(X, Y))
    (x : X) (t s : unitInterval) :
    extensionSlide f (cylinder f (x, t), s) =
      cylinder f (x, extensionSlideHeight t s) := rfl

@[simp] theorem extensionSlide_apex (f : C(X, Y)) (s : unitInterval) :
    extensionSlide f (apex f, s) = apex f := rfl

/-- At time zero the slide is the identity. -/
theorem extensionSlide_zero_time (f : C(X, Y)) (z : Space f) :
    extensionSlide f (z, 0) = z := by
  induction z using Quot.inductionOn with
  | _ a =>
    rcases a with y | a
    · exact extensionSlide_base f y 0
    · rcases a with p | u
      · rcases p with ⟨x, t⟩
        change extensionSlide f (cylinder f (x, t), 0) = cylinder f (x, t)
        rw [extensionSlide_cylinder, extensionSlideHeight_zero_time]
      · cases u
        exact extensionSlide_apex f 0

/-- The slide changes only the height coordinate. -/
theorem height_extensionSlide (f : C(X, Y)) (z : Space f) (s : unitInterval) :
    height f (extensionSlide f (z, s)) = extensionSlideHeight (height f z) s := by
  induction z using Quot.inductionOn with
  | _ a =>
    rcases a with y | a
    · change height f (extensionSlide f (base f y, s)) =
        extensionSlideHeight (height f (base f y)) s
      rw [extensionSlide_base, height_base, extensionSlideHeight_zero_height]
    · rcases a with p | u
      · rcases p with ⟨x, t⟩
        change height f (extensionSlide f (cylinder f (x, t), s)) =
          extensionSlideHeight (height f (cylinder f (x, t))) s
        rw [extensionSlide_cylinder, height_cylinder, height_cylinder]
      · cases u
        change height f (extensionSlide f (apex f, s)) =
          extensionSlideHeight (height f (apex f)) s
        rw [extensionSlide_apex, height_apex, extensionSlideHeight_one_height]

/-- Retraction time: the excess of homotopy time over twice the cone height. -/
def extensionRetractionTime (s t : unitInterval) : unitInterval :=
  ⟨max 0 ((s : ℝ) - 2 * (t : ℝ)), by
    constructor
    · exact le_max_left _ _
    · apply max_le
      · exact zero_le_one
      · linarith [s.2.2, t.2.1]⟩

theorem continuous_extensionRetractionTime :
    Continuous fun p : unitInterval × unitInterval =>
      extensionRetractionTime p.1 p.2 := by
  unfold extensionRetractionTime
  fun_prop

@[simp] theorem extensionRetractionTime_zero_time (t : unitInterval) :
    extensionRetractionTime 0 t = 0 := by
  apply Subtype.ext
  change max (0 : ℝ) ((0 : ℝ) - 2 * (t : ℝ)) = 0
  exact max_eq_left (by linarith [t.2.1])

@[simp] theorem extensionRetractionTime_zero_height (s : unitInterval) :
    extensionRetractionTime s 0 = s := by
  apply Subtype.ext
  change max (0 : ℝ) ((s : ℝ) - 2 * (0 : ℝ)) = (s : ℝ)
  simpa using max_eq_right s.2.1

theorem extensionRetractionTime_eq_zero_of_le_twice
    (s t : unitInterval) (h : (s : ℝ) ≤ 2 * (t : ℝ)) :
    extensionRetractionTime s t = 0 := by
  apply Subtype.ext
  change max (0 : ℝ) ((s : ℝ) - 2 * (t : ℝ)) = 0
  exact max_eq_left (by linarith)

/-- The cylinder retracts onto its initial face and the lines over the
mapping-cone base. -/
def baseCylinderRetraction (f : C(X, Y)) :
    C(unitInterval × Space f, unitInterval × Space f) :=
  ⟨fun p =>
      (extensionRetractionTime p.1 (height f p.2),
        extensionSlide f (p.2, p.1)), by
    apply Continuous.prodMk
    · exact continuous_extensionRetractionTime.comp
        (continuous_fst.prodMk ((height f).continuous.comp continuous_snd))
    · exact (extensionSlide f).continuous.comp
        (continuous_snd.prodMk continuous_fst)⟩

/-- The retraction lands in the domain of the homotopy extension problem. -/
theorem baseCylinderRetraction_mem (f : C(X, Y))
    (p : unitInterval × Space f) :
    baseCylinderRetraction f p ∈
      TauCeti.cylinderExtensionDomain (Set.range (base f)) := by
  rcases p with ⟨s, z⟩
  by_cases hs : (s : ℝ) ≤ 2 * (height f z : ℝ)
  · left
    exact extensionRetractionTime_eq_zero_of_le_twice s (height f z) hs
  · right
    rw [range_base_eq_height_zero]
    change height f (extensionSlide f (z, s)) = 0
    rw [height_extensionSlide]
    exact extensionSlideHeight_eq_zero_of_twice_le (height f z) s
      (le_of_lt (lt_of_not_ge hs))

/-- The retraction fixes the cylinder-extension domain pointwise. -/
theorem baseCylinderRetraction_fixed (f : C(X, Y))
    (p : unitInterval × Space f)
    (hp : p ∈ TauCeti.cylinderExtensionDomain (Set.range (base f))) :
    baseCylinderRetraction f p = p := by
  rcases p with ⟨s, z⟩
  rcases hp with hs | hz
  · change s = 0 at hs
    subst s
    apply Prod.ext
    · exact extensionRetractionTime_zero_time (height f z)
    · exact extensionSlide_zero_time f z
  · obtain ⟨y, rfl⟩ := hz
    apply Prod.ext
    · simp [baseCylinderRetraction]
    · exact extensionSlide_base f y s

/-- The base image of a mapping cone has the homotopy extension property;
together with its proved closedness this makes the base inclusion a closed
cofibration. -/
theorem base_hasHomotopyExtensionProperty (f : C(X, Y)) :
    TauCeti.HasHomotopyExtensionProperty (Set.range (base f)) := by
  exact TauCeti.hasHomotopyExtensionProperty_of_retraction
    (isClosed_range_base f) (r := baseCylinderRetraction f)
    (baseCylinderRetraction_mem f) (baseCylinderRetraction_fixed f)

end StableAdams.SphereKTheory.TopologicalMappingCone
