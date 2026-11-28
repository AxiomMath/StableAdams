module

public import StableAdams.Topology.Homotopy.Join.Suspension
public import StableAdams.Topology.Sphere.Join
import Mathlib.Tactic.TypeStar

@[expose] public section

/-!
# The suspension of a unit sphere

The suspension is mapped to the unit sphere of `E ×₂ ℝ` by height
`2t - 1` and radius `√(1 - (2t - 1)²)`.  The interval endpoints have
zero radius, so the map descends to the suspension quotient.
-/

noncomputable section

namespace Suspension

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The height of a suspension point represented by `t`. -/
def sphereHeight (t : unitInterval) : ℝ := 2 * (t : ℝ) - 1

/-- The radius of a suspension point represented by `t`. -/
def sphereRadius (t : unitInterval) : ℝ := Real.sqrt (1 - sphereHeight t ^ 2)

/-- The radicand in the suspension-sphere coordinates is nonnegative. -/
theorem sphereRadius_sq_nonneg (t : unitInterval) :
    0 ≤ 1 - sphereHeight t ^ 2 := by
  have hp : 0 ≤ (t : ℝ) * (1 - (t : ℝ)) :=
    mul_nonneg t.property.1 (sub_nonneg.mpr t.property.2)
  unfold sphereHeight
  nlinarith

/-- The radius squared is the complementary height square. -/
theorem sphereRadius_sq (t : unitInterval) :
    sphereRadius t ^ 2 = 1 - sphereHeight t ^ 2 := by
  exact Real.sq_sqrt (sphereRadius_sq_nonneg t)

/-- Representative-level coordinates for the suspension of a unit sphere. -/
def sphereVector (a : unitInterval × Metric.sphere (0 : E) 1) :
    WithLp 2 (E × ℝ) :=
  WithLp.toLp 2 (sphereRadius a.1 • (a.2 : E), sphereHeight a.1)

/-- The suspension coordinates have norm one. -/
theorem sphereVector_norm_sq (a : unitInterval × Metric.sphere (0 : E) 1) :
    ‖sphereVector a‖ ^ 2 = 1 := by
  have hx : ‖(a.2 : E)‖ = 1 := mem_sphere_zero_iff_norm.mp a.2.property
  unfold sphereVector
  rw [WithLp.prod_norm_sq_eq_of_L2]
  simp only [WithLp.toLp_fst, WithLp.toLp_snd, norm_smul, hx, mul_one,
    Real.norm_eq_abs, sq_abs]
  rw [sphereRadius_sq]
  ring

/-- The representative-level map into the `L²` product unit sphere. -/
def sphereRepresentative (a : unitInterval × Metric.sphere (0 : E) 1) :
    Metric.sphere (0 : WithLp 2 (E × ℝ)) 1 := by
  refine ⟨sphereVector a, mem_sphere_zero_iff_norm.mpr ?_⟩
  have h := sphereVector_norm_sq a
  nlinarith [norm_nonneg (sphereVector a)]

/-- The representative-level map is continuous. -/
theorem continuous_sphereRepresentative :
    Continuous (sphereRepresentative (E := E)) := by
  apply Continuous.subtype_mk
  change Continuous (sphereVector (E := E))
  unfold sphereVector sphereRadius sphereHeight
  change Continuous ((WithLp.toLp 2 : E × ℝ → WithLp 2 (E × ℝ)) ∘
    (fun a : unitInterval × Metric.sphere (0 : E) 1 =>
      (Real.sqrt (1 - (2 * (a.1 : ℝ) - 1) ^ 2) • (a.2 : E),
        2 * (a.1 : ℝ) - 1)))
  exact (WithLp.prod_continuous_toLp 2 E ℝ).comp (by fun_prop)

/-- The coordinate map is constant on each endpoint slice. -/
theorem sphereRepresentative_respects
    (a b : unitInterval × Metric.sphere (0 : E) 1)
    (h : Rel _ a b) : sphereRepresentative a = sphereRepresentative b := by
  apply Subtype.ext
  change sphereVector a = sphereVector b
  rcases a with ⟨t, x⟩
  rcases b with ⟨t', y⟩
  obtain ⟨ht, hc⟩ := h
  change t = t' at ht
  change t = 0 ∨ t = 1 ∨ x = y at hc
  subst t'
  rcases hc with h0 | h1 | hxy
  · subst t
    norm_num [sphereVector, sphereRadius, sphereHeight]
  · subst t
    norm_num [sphereVector, sphereRadius, sphereHeight]
  · subst y
    rfl

/-- The continuous map from the suspension of a unit sphere to the unit
sphere of `E ×₂ ℝ`. -/
def sphereMap :
    ContinuousMap (Suspension (Metric.sphere (0 : E) 1))
      (Metric.sphere (0 : WithLp 2 (E × ℝ)) 1) :=
  ⟨lift sphereRepresentative sphereRepresentative_respects,
    continuous_lift sphereRepresentative sphereRepresentative_respects
      continuous_sphereRepresentative⟩

@[simp] theorem sphereMap_mk (t : unitInterval) (x : Metric.sphere (0 : E) 1) :
    sphereMap (mk t x) = sphereRepresentative (t, x) := rfl


/-- Equality of representative sphere coordinates gives precisely the
suspension endpoint identification. -/
theorem sphereRepresentative_eq_imp_rel
    (a b : unitInterval × Metric.sphere (0 : E) 1)
    (h : sphereRepresentative a = sphereRepresentative b) : Rel _ a b := by
  rcases a with ⟨t, x⟩
  rcases b with ⟨t', y⟩
  have hv : sphereVector (t, x) = sphereVector (t', y) :=
    congrArg Subtype.val h
  have hh : sphereHeight t = sphereHeight t' := by
    simpa only [sphereVector, WithLp.toLp_snd] using
      congrArg (fun z : WithLp 2 (E × ℝ) => z.snd) hv
  have htreal : (t : ℝ) = (t' : ℝ) := by
    unfold sphereHeight at hh
    linarith
  have ht : t = t' := Subtype.ext htreal
  subst t'
  refine ⟨rfl, ?_⟩
  by_cases h0 : t = 0
  · exact Or.inl h0
  by_cases h1 : t = 1
  · exact Or.inr (Or.inl h1)
  right
  right
  have hp : 0 < (t : ℝ) := (unitInterval.pos_iff_ne_zero).2 h0
  have hl : (t : ℝ) < 1 := (unitInterval.lt_one_iff_ne_one).2 h1
  have hrad : 0 < 1 - sphereHeight t ^ 2 := by
    have hmul : 0 < (t : ℝ) * (1 - (t : ℝ)) := mul_pos hp (sub_pos.mpr hl)
    unfold sphereHeight
    nlinarith
  have hs : sphereRadius t ≠ 0 := ne_of_gt (Real.sqrt_pos.2 hrad)
  have hfst : sphereRadius t • (x : E) = sphereRadius t • (y : E) := by
    simpa only [sphereVector, WithLp.toLp_fst] using
      congrArg (fun z : WithLp 2 (E × ℝ) => z.fst) hv
  exact Subtype.ext ((smul_right_inj hs).mp hfst)

/-- The suspension sphere map is injective. -/
theorem sphereMap_injective : Function.Injective (sphereMap (E := E)) := by
  intro q r h
  induction q using Quot.inductionOn with
  | _ a =>
    induction r using Quot.inductionOn with
    | _ b =>
      apply Quot.sound
      apply sphereRepresentative_eq_imp_rel
      exact h


/-- The suspension sphere map is surjective when the unit sphere of `E` is
inhabited. -/
theorem sphereMap_surjective [Nonempty (Metric.sphere (0 : E) 1)] :
    Function.Surjective (sphereMap (E := E)) := by
  intro z
  let v : WithLp 2 (E × ℝ) := z.1
  have hv : ‖v‖ = 1 := mem_sphere_zero_iff_norm.mp z.property
  have hsum : ‖v.fst‖ ^ 2 + v.snd ^ 2 = 1 := by
    calc
      ‖v.fst‖ ^ 2 + v.snd ^ 2 = ‖v.fst‖ ^ 2 + ‖v.snd‖ ^ 2 := by
        rw [Real.norm_eq_abs, sq_abs]
      _ = ‖v‖ ^ 2 := (WithLp.prod_norm_sq_eq_of_L2 v).symm
      _ = 1 := by rw [hv]; norm_num
  have hslo : -1 ≤ v.snd := by nlinarith [sq_nonneg ‖v.fst‖]
  have hshi : v.snd ≤ 1 := by nlinarith [sq_nonneg ‖v.fst‖]
  let t : unitInterval :=
    ⟨(v.snd + 1) / 2, ⟨by linarith, by linarith⟩⟩
  have hheight : sphereHeight t = v.snd := by
    unfold sphereHeight
    change 2 * ((v.snd + 1) / 2) - 1 = v.snd
    ring
  have hrad_sq : 1 - sphereHeight t ^ 2 = ‖v.fst‖ ^ 2 := by
    rw [hheight]
    linarith
  have hrad : sphereRadius t = ‖v.fst‖ := by
    unfold sphereRadius
    rw [hrad_sq, Real.sqrt_sq (norm_nonneg _)]
  refine ⟨mk t (TopologicalJoin.sphereDirection E v.fst), ?_⟩
  apply Subtype.ext
  change sphereVector (t, TopologicalJoin.sphereDirection E v.fst) = v
  apply (WithLp.equiv 2 (E × ℝ)).injective
  apply Prod.ext
  · change sphereRadius t • (TopologicalJoin.sphereDirection E v.fst : E) = v.fst
    rw [hrad]
    exact TopologicalJoin.norm_smul_sphereDirection E v.fst
  · change sphereHeight t = v.snd
    exact hheight

end Suspension

namespace Suspension

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The suspension of a compact, inhabited unit sphere is the unit sphere in
its `L²` product with one real coordinate. -/
def sphereHomeomorph
    [Nonempty (Metric.sphere (0 : E) 1)]
    [CompactSpace (Metric.sphere (0 : E) 1)] :
    Suspension (Metric.sphere (0 : E) 1) ≃ₜ
      Metric.sphere (0 : WithLp 2 (E × ℝ)) 1 := by
  letI : CompactSpace (Suspension (Metric.sphere (0 : E) 1)) :=
    Suspension.compactSpace
  let e : Suspension (Metric.sphere (0 : E) 1) ≃
      Metric.sphere (0 : WithLp 2 (E × ℝ)) 1 :=
    Equiv.ofBijective sphereMap ⟨sphereMap_injective, sphereMap_surjective⟩
  exact Continuous.homeoOfEquivCompactToT2 (f := e) sphereMap.continuous

/-- The unique Euclidean coordinate in `Fin 1` is the real line. -/
def finOneToReal : EuclideanSpace ℝ (Fin 1) ≃ₗᵢ[ℝ] ℝ :=
  (OrthonormalBasis.singleton (Fin 1) ℝ).repr.symm

/-- Split `Fin (d + 1)` into a `d`-block and one real coordinate. -/
def euclideanFinSuccL2 (d : ℕ) :
    EuclideanSpace ℝ (Fin (d + 1)) ≃ₗᵢ[ℝ]
      WithLp 2 (EuclideanSpace ℝ (Fin d) × ℝ) :=
  (TopologicalJoin.euclideanFinAddL2 d 1).trans
    (LinearIsometryEquiv.withLpProdCongr 2
      (LinearIsometryEquiv.refl ℝ (EuclideanSpace ℝ (Fin d))) finOneToReal)

/-- The suspension of the Euclidean sphere on `Fin d` is the unit sphere on
`Fin (d + 1)` for positive `d`. -/
def euclideanSphereHomeomorph (d : ℕ) (hd : 0 < d) :
    Suspension (Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) ≃ₜ
      Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 := by
  letI : Nonempty (Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) :=
    TopologicalJoin.euclidean_unitSphere_nonempty d hd
  exact (sphereHomeomorph (E := EuclideanSpace ℝ (Fin d))).trans
    (euclideanFinSuccL2 d).unitSphereHomeomorph.symm

end Suspension
