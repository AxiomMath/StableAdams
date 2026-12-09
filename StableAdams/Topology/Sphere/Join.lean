module

public import StableAdams.Topology.Homotopy.Join.Basic
public import StableAdams.Topology.Sphere.LinearIsometryEquiv
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Module.Normalize
public import Mathlib.Tactic.Linter.HaveILetI
import Mathlib.Tactic.TypeStar

@[expose] public section

/-!
# The join of unit spheres

The join of two unit spheres maps to the unit sphere of their `L²` product
by the standard square-root coordinates.  The quotient topology makes this
map continuous.  Bijectivity and exact Euclidean coordinate transport are
proved separately below.
-/

noncomputable section

namespace TopologicalJoin

variable {E F : Type*}
variable [NormedAddCommGroup E] [NormedSpace ℝ E]
variable [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Choose a unit direction for every vector, including the zero vector. -/
def sphereDirection (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Nonempty (Metric.sphere (0 : E) 1)] (v : E) : Metric.sphere (0 : E) 1 := by
  classical
  exact if h : v = 0 then Classical.choice ‹Nonempty (Metric.sphere (0 : E) 1)›
    else ⟨NormedSpace.normalize v,
      mem_sphere_zero_iff_norm.mpr (NormedSpace.norm_normalize h)⟩

/-- Recover a vector from its length and chosen unit direction. -/
theorem norm_smul_sphereDirection (E : Type*) [NormedAddCommGroup E]
    [NormedSpace ℝ E] [Nonempty (Metric.sphere (0 : E) 1)] (v : E) :
    ‖v‖ • (sphereDirection E v : E) = v := by
  by_cases h : v = 0
  · simp [sphereDirection, h]
  · simp [sphereDirection, h]

/-- A continuous representative-level coordinate map for the join of spheres. -/
def sphereVector (a :
    (Metric.sphere (0 : E) 1 × unitInterval) × Metric.sphere (0 : F) 1) :
    WithLp 2 (E × F) :=
  WithLp.toLp 2
    (Real.sqrt (1 - (a.1.2 : ℝ)) • (a.1.1 : E),
      Real.sqrt (a.1.2 : ℝ) • (a.2 : F))

/-- The representative-level map has Euclidean norm one. -/
theorem sphereVector_norm_sq (a :
    (Metric.sphere (0 : E) 1 × unitInterval) × Metric.sphere (0 : F) 1) :
    ‖sphereVector a‖ ^ 2 = 1 := by
  have hx : ‖(a.1.1 : E)‖ = 1 := mem_sphere_zero_iff_norm.mp a.1.1.property
  have hy : ‖(a.2 : F)‖ = 1 := mem_sphere_zero_iff_norm.mp a.2.property
  have ht0 : 0 ≤ (a.1.2 : ℝ) := a.1.2.property.1
  have ht1 : 0 ≤ 1 - (a.1.2 : ℝ) := sub_nonneg.mpr a.1.2.property.2
  unfold sphereVector
  rw [WithLp.prod_norm_sq_eq_of_L2]
  simp only [WithLp.toLp_fst, WithLp.toLp_snd, norm_smul, hx, hy, mul_one]
  rw [Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _),
    Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _),
    Real.sq_sqrt ht1, Real.sq_sqrt ht0]
  ring

/-- The squared length of the second coordinate is the time. -/
theorem sphereVector_snd_norm_sq (a :
    (Metric.sphere (0 : E) 1 × unitInterval) × Metric.sphere (0 : F) 1) :
    ‖(sphereVector a).snd‖ ^ 2 = (a.1.2 : ℝ) := by
  have hy : ‖(a.2 : F)‖ = 1 := mem_sphere_zero_iff_norm.mp a.2.property
  have ht : 0 ≤ (a.1.2 : ℝ) := a.1.2.property.1
  simp only [sphereVector, WithLp.toLp_snd, norm_smul, hy, mul_one,
    Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt ht]

/-- The representative-level map, valued in the unit sphere. -/
def sphereRepresentative (a :
    (Metric.sphere (0 : E) 1 × unitInterval) × Metric.sphere (0 : F) 1) :
    Metric.sphere (0 : WithLp 2 (E × F)) 1 := by
  refine ⟨sphereVector a, mem_sphere_zero_iff_norm.mpr ?_⟩
  have h := sphereVector_norm_sq a
  nlinarith [norm_nonneg (sphereVector a)]

/-- The representative-level map is continuous. -/
theorem continuous_sphereRepresentative :
    Continuous (sphereRepresentative (E := E) (F := F)) := by
  apply Continuous.subtype_mk
  change Continuous (sphereVector (E := E) (F := F))
  unfold sphereVector
  change Continuous ((WithLp.toLp 2 : E × F → WithLp 2 (E × F)) ∘
    (fun a : (Metric.sphere (0 : E) 1 × unitInterval) × Metric.sphere (0 : F) 1 =>
      (Real.sqrt (1 - (a.1.2 : ℝ)) • (a.1.1 : E),
        Real.sqrt (a.1.2 : ℝ) • (a.2 : F))))
  exact (WithLp.prod_continuous_toLp 2 E F).comp (by fun_prop)

/-- The sphere map respects the join's endpoint identifications. -/
theorem sphereRepresentative_respects (a b :
    (Metric.sphere (0 : E) 1 × unitInterval) × Metric.sphere (0 : F) 1)
    (h : Rel _ _ a b) : sphereRepresentative a = sphereRepresentative b := by
  apply Subtype.ext
  change sphereVector a = sphereVector b
  rcases a with ⟨⟨x, t⟩, y⟩
  rcases b with ⟨⟨x', t'⟩, y'⟩
  obtain ⟨ht, hx, hy⟩ := h
  change t = t' at ht
  change t = 1 ∨ x = x' at hx
  change t = 0 ∨ y = y' at hy
  subst t'
  unfold sphereVector
  refine congrArg (WithLp.toLp 2) (Prod.ext ?_ ?_)
  · rcases hx with h1 | heq
    · simp [h1]
    · simp [heq]
  · rcases hy with h0 | heq
    · simp [h0]
    · simp [heq]

/-- The continuous coordinate map from a join of unit spheres to the unit
sphere in an `L²` product. -/
def sphereMap :
    ContinuousMap
      (TopologicalJoin (Metric.sphere (0 : E) 1) (Metric.sphere (0 : F) 1))
      (Metric.sphere (0 : WithLp 2 (E × F)) 1) :=
  ⟨lift sphereRepresentative sphereRepresentative_respects,
    continuous_lift sphereRepresentative sphereRepresentative_respects
      continuous_sphereRepresentative⟩

@[simp] theorem sphereMap_mk (x : Metric.sphere (0 : E) 1) (t : unitInterval)
    (y : Metric.sphere (0 : F) 1) :
    sphereMap (mk x t y) = sphereRepresentative ((x, t), y) := rfl


/-- Equality of representative sphere coordinates gives precisely the join
endpoint identification. -/
theorem sphereRepresentative_eq_imp_rel (a b :
    (Metric.sphere (0 : E) 1 × unitInterval) × Metric.sphere (0 : F) 1)
    (h : sphereRepresentative a = sphereRepresentative b) :
    Rel _ _ a b := by
  rcases a with ⟨⟨x, t⟩, y⟩
  rcases b with ⟨⟨x', t'⟩, y'⟩
  have hv : sphereVector ((x, t), y) = sphereVector ((x', t'), y') :=
    congrArg Subtype.val h
  have htreal : (t : ℝ) = (t' : ℝ) := by
    rw [← sphereVector_snd_norm_sq ((x, t), y), hv,
      sphereVector_snd_norm_sq ((x', t'), y')]
  have ht : t = t' := Subtype.ext htreal
  subst t'
  refine ⟨rfl, ?_, ?_⟩
  · by_cases ht1 : t = 1
    · exact Or.inl ht1
    right
    have hlt : (t : ℝ) < 1 := (unitInterval.lt_one_iff_ne_one).2 ht1
    have hs : Real.sqrt (1 - (t : ℝ)) ≠ 0 :=
      ne_of_gt (Real.sqrt_pos.2 (sub_pos.mpr hlt))
    have hfst : Real.sqrt (1 - (t : ℝ)) • (x : E) =
        Real.sqrt (1 - (t : ℝ)) • (x' : E) := by
      simpa only [sphereVector, WithLp.toLp_fst] using
        congrArg (fun z : WithLp 2 (E × F) => z.fst) hv
    exact Subtype.ext ((smul_right_inj hs).mp hfst)
  · by_cases ht0 : t = 0
    · exact Or.inl ht0
    right
    have hpos : 0 < (t : ℝ) := (unitInterval.pos_iff_ne_zero).2 ht0
    have hs : Real.sqrt (t : ℝ) ≠ 0 := ne_of_gt (Real.sqrt_pos.2 hpos)
    have hsnd : Real.sqrt (t : ℝ) • (y : F) =
        Real.sqrt (t : ℝ) • (y' : F) := by
      simpa only [sphereVector, WithLp.toLp_snd] using
        congrArg (fun z : WithLp 2 (E × F) => z.snd) hv
    exact Subtype.ext ((smul_right_inj hs).mp hsnd)

/-- The continuous map from the join of unit spheres is injective. -/
theorem sphereMap_injective : Function.Injective (sphereMap (E := E) (F := F)) := by
  intro q r h
  induction q using Quot.inductionOn with
  | _ a =>
    induction r using Quot.inductionOn with
    | _ b =>
      apply Quot.sound
      apply sphereRepresentative_eq_imp_rel
      exact h


/-- The coordinate map is surjective when both unit spheres are inhabited. -/
theorem sphereMap_surjective
    [Nonempty (Metric.sphere (0 : E) 1)]
    [Nonempty (Metric.sphere (0 : F) 1)] :
    Function.Surjective (sphereMap (E := E) (F := F)) := by
  intro z
  let v : WithLp 2 (E × F) := z.1
  have hv : ‖v‖ = 1 := mem_sphere_zero_iff_norm.mp z.property
  have hsum : ‖v.fst‖ ^ 2 + ‖v.snd‖ ^ 2 = 1 := by
    rw [← WithLp.prod_norm_sq_eq_of_L2, hv]
    norm_num
  have ht1 : ‖v.snd‖ ^ 2 ≤ 1 := by nlinarith [sq_nonneg ‖v.fst‖]
  let t : unitInterval := ⟨‖v.snd‖ ^ 2, ⟨sq_nonneg _, ht1⟩⟩
  have hfirst : 1 - (t : ℝ) = ‖v.fst‖ ^ 2 := by
    change 1 - ‖v.snd‖ ^ 2 = ‖v.fst‖ ^ 2
    linarith
  have hsqrt1 : Real.sqrt (1 - (t : ℝ)) = ‖v.fst‖ := by
    rw [hfirst, Real.sqrt_sq (norm_nonneg _)]
  have hsqrt2 : Real.sqrt (t : ℝ) = ‖v.snd‖ := by
    change Real.sqrt (‖v.snd‖ ^ 2) = ‖v.snd‖
    exact Real.sqrt_sq (norm_nonneg _)
  refine ⟨mk (sphereDirection E v.fst) t (sphereDirection F v.snd), ?_⟩
  apply Subtype.ext
  change sphereVector ((sphereDirection E v.fst, t), sphereDirection F v.snd) = v
  apply (WithLp.equiv 2 (E × F)).injective
  apply Prod.ext
  · change Real.sqrt (1 - (t : ℝ)) • (sphereDirection E v.fst : E) = v.fst
    rw [hsqrt1]
    exact norm_smul_sphereDirection E v.fst
  · change Real.sqrt (t : ℝ) • (sphereDirection F v.snd : F) = v.snd
    rw [hsqrt2]
    exact norm_smul_sphereDirection F v.snd


/-- The join of two compact, inhabited unit spheres is homeomorphic to the
unit sphere in their `L²` product. -/
def sphereHomeomorph
    [Nonempty (Metric.sphere (0 : E) 1)]
    [Nonempty (Metric.sphere (0 : F) 1)]
    [CompactSpace (Metric.sphere (0 : E) 1)]
    [CompactSpace (Metric.sphere (0 : F) 1)] :
    TopologicalJoin (Metric.sphere (0 : E) 1) (Metric.sphere (0 : F) 1) ≃ₜ
      Metric.sphere (0 : WithLp 2 (E × F)) 1 := by
  letI : CompactSpace
      (TopologicalJoin (Metric.sphere (0 : E) 1) (Metric.sphere (0 : F) 1)) :=
    TopologicalJoin.compactSpace
  let e : TopologicalJoin (Metric.sphere (0 : E) 1)
      (Metric.sphere (0 : F) 1) ≃ Metric.sphere (0 : WithLp 2 (E × F)) 1 :=
    Equiv.ofBijective sphereMap ⟨sphereMap_injective, sphereMap_surjective⟩
  exact Continuous.homeoOfEquivCompactToT2 (f := e) sphereMap.continuous

end TopologicalJoin

namespace TopologicalJoin

/-- Split Euclidean coordinates into two blocks, preserving the `L²` norm. -/
def euclideanFinAddL2 (m n : ℕ) :
    EuclideanSpace ℝ (Fin (m + n)) ≃ₗᵢ[ℝ]
      WithLp 2 (EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n)) :=
  (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ
    (finSumFinEquiv (m := m) (n := n)).symm).trans
      (PiLp.sumPiLpEquivProdLpPiLp 2 (fun _ : Fin m ⊕ Fin n => ℝ))

/-- A positive-dimensional Euclidean coordinate block has a unit vector. -/
theorem euclidean_unitSphere_nonempty (d : ℕ) (hd : 0 < d) :
    Nonempty (Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) := by
  let i : Fin d := ⟨0, hd⟩
  refine ⟨⟨EuclideanSpace.single i (1 : ℝ), mem_sphere_zero_iff_norm.mpr ?_⟩⟩
  simp [PiLp.norm_single]

/-- The join of two copies of the Euclidean sphere on `Fin d` is the unit
sphere on `Fin (2 * d)` for positive `d`. -/
def euclideanSphereHomeomorph (d : ℕ) (hd : 0 < d) :
    TopologicalJoin
        (Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1)
        (Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) ≃ₜ
      Metric.sphere (0 : EuclideanSpace ℝ (Fin (2 * d))) 1 := by
  letI : Nonempty (Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) :=
    euclidean_unitSphere_nonempty d hd
  let e : EuclideanSpace ℝ (Fin (d + d)) ≃ₗᵢ[ℝ]
      EuclideanSpace ℝ (Fin (2 * d)) :=
    LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (finCongr (two_mul d).symm)
  exact (sphereHomeomorph
    (E := EuclideanSpace ℝ (Fin d)) (F := EuclideanSpace ℝ (Fin d))).trans
      ((euclideanFinAddL2 d d).unitSphereHomeomorph.symm.trans
        e.unitSphereHomeomorph)

end TopologicalJoin
