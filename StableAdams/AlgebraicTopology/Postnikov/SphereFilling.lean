module

public import TauCeti.AlgebraicTopology.Sphere.CubeQuotient
import Mathlib.Tactic.Lemma
import TauCeti.Topology.Homotopy.HomotopyGroup.Basic

@[expose] public section

/-!
# Spheres, vanishing homotopy groups and fillings of cylinders

* `SphereFill Y n`: every map from the unit sphere of `Fin (n + 1) → ℝ` (sup norm, the boundary
  sphere `Sⁿ` of the characteristic `(n + 1)`-balls of Mathlib's classical CW complexes) to `Y`
  is null-homotopic.
* `sphereFill_of_subsingleton`: the sphere/cube comparison:
  if `πₙ(Y, y) = 0` at every `y` then `SphereFill Y n` (for `n = 0` this is path-connectedness).
* `exists_cylinder_fill`: a map on the boundary `({0,1} × Dⁿ) ∪ (I × Sⁿ⁻¹)` of the cylinder
  `I × Dⁿ` extends over the cylinder when `SphereFill Y n`; the boundary is identified with the
  sphere `Sⁿ` of `Fin (n + 1) → ℝ` by `(t, y) ↦ (2t - 1, y)` (sup norm, so the cylinder *is*
  the closed unit ball).

Uses the Tau Ceti declarations `GenLoop.sphereEquiv`,
`HomotopyGroup.mk_eq_one_iff_nullhomotopic_toSphere`,
`ContinuousMap.nullhomotopic_iff_exists_extension_closedBall`,
`ContinuousLinearEquiv.unitBallHomeomorph`.
-/

open Metric Set Topology unitInterval
open scoped Topology Topology.Homotopy

noncomputable section

universe u v w

namespace StableAdams.ArithmeticFractureSquare.PostnikovSkeleton

/-! ### Sup-norm spheres versus Euclidean spheres -/

/-- The radial homeomorphism between the Euclidean and the sup-norm unit spheres. -/
def supSphereHomeomorph (n : ℕ) :
    sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ≃ₜ sphere (0 : Fin n → ℝ) 1 :=
  ((EuclideanSpace.equiv (Fin n) ℝ).unitBallHomeomorph.image (sphere 0 1)).trans
    (Homeomorph.setCongr (EuclideanSpace.equiv (Fin n) ℝ).image_unitBallHomeomorph_sphere)

/-- Every map from the unit sphere of `Fin (n + 1) → ℝ` to `Y` is null-homotopic. -/
def SphereFill (Y : Type v) [TopologicalSpace Y] (n : ℕ) : Prop :=
  ∀ g : C(sphere (0 : Fin (n + 1) → ℝ) 1, Y), g.Nullhomotopic

/-- Euclidean sphere/cube comparison: a based class which vanishes gives a free nullhomotopy. -/
theorem nullhomotopic_euclid_of_subsingleton {Y : Type v} [TopologicalSpace Y] {k : ℕ}
    [NeZero k] (g : C(sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1, Y))
    (h : Subsingleton (π_ k Y (g (TauCeti.sphereNorthPole k)))) : g.Nullhomotopic := by
  let p := (GenLoop.sphereEquiv k Y _).symm ⟨g, rfl⟩
  have hp : GenLoop.toSphere p = g := by
    have := congrArg Subtype.val ((GenLoop.sphereEquiv k Y _).apply_symm_apply ⟨g, rfl⟩)
    simpa only [GenLoop.coe_sphereEquiv_apply] using this
  rw [← hp]
  exact (HomotopyGroup.mk_eq_one_iff_nullhomotopic_toSphere p).1 (h.elim _ _)

private lemma eq_neg_one_or_one_of_mem_sphere_fin_one {z : Fin 1 → ℝ}
    (hz : z ∈ sphere (0 : Fin 1 → ℝ) 1) : z = (fun _ ↦ -1) ∨ z = (fun _ ↦ 1) := by
  have h1 : ‖z‖ = |z 0| := by
    rw [← Real.norm_eq_abs]
    refine le_antisymm ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun i ↦ ?_)
      (norm_le_pi_norm z 0)
    rw [Subsingleton.elim i 0]
  rw [mem_sphere_zero_iff_norm, h1] at hz
  rcases abs_eq (zero_le_one' ℝ) |>.1 hz with h | h
  · right; funext i; rw [Subsingleton.elim i 0, h]
  · left; funext i; rw [Subsingleton.elim i 0, h]

/-- The sphere/cube comparison in the form used for cell attachment: vanishing of `πₙ` at every
base point (for `n = 0`: at most one path component) makes every map `Sⁿ → Y` null-homotopic. -/
theorem sphereFill_of_subsingleton {Y : Type v} [TopologicalSpace Y] (n : ℕ)
    (h : ∀ y : Y, Subsingleton (π_ n Y y)) : SphereFill Y n := by
  intro g
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · -- `S⁰ = {±1}`; a path between the two values gives an extension over `[-1, 1]`.
    have hm : (fun _ ↦ (-1 : ℝ) : Fin 1 → ℝ) ∈ sphere (0 : Fin 1 → ℝ) 1 := by
      rw [mem_sphere_zero_iff_norm]
      refine le_antisymm ((pi_norm_le_iff_of_nonneg zero_le_one).2 fun _ ↦ by simp) ?_
      simpa using norm_le_pi_norm (fun _ ↦ (-1 : ℝ) : Fin 1 → ℝ) 0
    have hp : (fun _ ↦ (1 : ℝ) : Fin 1 → ℝ) ∈ sphere (0 : Fin 1 → ℝ) 1 := by
      rw [mem_sphere_zero_iff_norm]
      refine le_antisymm ((pi_norm_le_iff_of_nonneg zero_le_one).2 fun _ ↦ by simp) ?_
      simpa using norm_le_pi_norm (fun _ ↦ (1 : ℝ) : Fin 1 → ℝ) 0
    have hY : PathConnectedSpace Y :=
      (TauCeti.pathConnectedSpace_iff_subsingleton_homotopyGroup_zero (g ⟨_, hm⟩)).2 (h _)
    let γ : Path (g ⟨_, hm⟩) (g ⟨_, hp⟩) := (PathConnectedSpace.joined _ _).somePath
    refine (g.nullhomotopic_iff_exists_extension_closedBall).2
      ⟨⟨fun z ↦ γ (projIcc 0 1 zero_le_one (((z : Fin 1 → ℝ) 0 + 1) / 2)),
        γ.continuous.comp (continuous_projIcc.comp
          ((((continuous_apply 0).comp continuous_subtype_val).add continuous_const).div_const 2))⟩,
        fun z ↦ ?_⟩
    rcases eq_neg_one_or_one_of_mem_sphere_fin_one z.2 with hz | hz
    · have : z = ⟨_, hm⟩ := Subtype.ext hz
      subst this
      simp only [ContinuousMap.coe_mk]
      norm_num
    · have : z = ⟨_, hp⟩ := Subtype.ext hz
      subst this
      simp only [ContinuousMap.coe_mk]
      norm_num
  · have : NeZero n := ⟨hn.ne'⟩
    let e := supSphereHomeomorph (n + 1)
    have h' := nullhomotopic_euclid_of_subsingleton (g.comp ⟨e, e.continuous⟩) (h _)
    have hg : g = (g.comp ⟨e, e.continuous⟩).comp ⟨e.symm, e.symm.continuous⟩ := by
      ext z
      simp
    rw [hg]
    exact h'.comp_left _

/-! ### Filling a cylinder -/

section Cylinder

variable {n : ℕ}

/-- The coordinatewise clamp `ℝⁿ → Dⁿ` (sup norm), the identity on the closed ball. -/
def clampBall (y : Fin n → ℝ) : closedBall (0 : Fin n → ℝ) 1 :=
  ⟨fun k => max (-1) (min 1 (y k)), by
    rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg zero_le_one]
    intro k
    rw [Real.norm_eq_abs, abs_le]
    exact ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩⟩

theorem continuous_clampBall : Continuous (clampBall (n := n)) :=
  Continuous.subtype_mk (continuous_pi fun k =>
    continuous_const.max (continuous_const.min (continuous_apply k))) _

theorem clampBall_of_mem {y : Fin n → ℝ} (hy : y ∈ closedBall (0 : Fin n → ℝ) 1) :
    clampBall y = ⟨y, hy⟩ := by
  apply Subtype.ext
  funext k
  have h : |y k| ≤ 1 := by
    have := (norm_le_pi_norm y k).trans (mem_closedBall_zero_iff.1 hy)
    rwa [Real.norm_eq_abs] at this
  rw [abs_le] at h
  change max (-1) (min 1 (y k)) = y k
  rw [min_eq_right h.2, max_eq_right h.1]

/-- The sup norm of `Fin.cons a y` is `max |a| ‖y‖`. -/
theorem norm_finCons (a : ℝ) (y : Fin n → ℝ) :
    ‖(Fin.cons a y : Fin (n + 1) → ℝ)‖ = max |a| ‖y‖ := by
  apply le_antisymm
  · refine (pi_norm_le_iff_of_nonneg ((abs_nonneg a).trans (le_max_left _ _))).2 fun i ↦ ?_
    refine Fin.cases ?_ (fun i ↦ ?_) i
    · simp [Real.norm_eq_abs]
    · simpa using (norm_le_pi_norm y i).trans (le_max_right _ _)
  · refine max_le ?_ ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun i ↦ ?_)
    · simpa [Real.norm_eq_abs] using norm_le_pi_norm (Fin.cons a y : Fin (n + 1) → ℝ) 0
    · simpa using norm_le_pi_norm (Fin.cons a y : Fin (n + 1) → ℝ) i.succ

/-- The cylinder coordinates `(t, y) ↦ (2t - 1, y)`. -/
def cyl (p : I × (Fin n → ℝ)) : Fin (n + 1) → ℝ := Fin.cons (2 * (p.1 : ℝ) - 1) p.2

theorem continuous_cyl : Continuous (cyl (n := n)) := by
  refine continuous_pi fun i ↦ ?_
  refine Fin.cases ?_ (fun i ↦ ?_) i
  · simp only [cyl, Fin.cons_zero]
    fun_prop
  · simp only [cyl, Fin.cons_succ]
    fun_prop

/-- The inverse cylinder coordinates. -/
def uncyl (z : Fin (n + 1) → ℝ) : I × (Fin n → ℝ) :=
  (projIcc 0 1 zero_le_one ((z 0 + 1) / 2), Fin.tail z)

theorem continuous_uncyl : Continuous (uncyl (n := n)) := by
  refine (continuous_projIcc.comp (by fun_prop)).prodMk ?_
  exact continuous_pi fun i ↦ continuous_apply _

theorem uncyl_cyl (p : I × (Fin n → ℝ)) : uncyl (cyl p) = p := by
  obtain ⟨t, y⟩ := p
  simp only [uncyl, cyl, Fin.cons_zero, Fin.tail_cons, Prod.mk.injEq, and_true]
  have : (2 * (t : ℝ) - 1 + 1) / 2 = t := by ring
  rw [this]
  exact projIcc_val zero_le_one t

theorem norm_cyl (p : I × (Fin n → ℝ)) : ‖cyl p‖ = max |2 * (p.1 : ℝ) - 1| ‖p.2‖ :=
  norm_finCons _ _

theorem abs_two_mul_sub_one_le (t : I) : |2 * (t : ℝ) - 1| ≤ 1 := by
  rw [abs_le]
  constructor <;> nlinarith [t.2.1, t.2.2]

variable {Y : Type v} [TopologicalSpace Y]

/-- **Filling a cylinder.** If every map `Sⁿ → Y` is null-homotopic, a map given on the
boundary `({0} × Dⁿ) ∪ ({1} × Dⁿ) ∪ (I × Sⁿ⁻¹)` of the cylinder `I × Dⁿ`, by its bottom `a`, its
top `b` and its side `H`, extends over `I × Dⁿ`. -/
theorem exists_cylinder_fill (hY : SphereFill Y n)
    (a b : C(closedBall (0 : Fin n → ℝ) 1, Y)) (H : C(I × sphere (0 : Fin n → ℝ) 1, Y))
    (h0 : ∀ s, H (0, s) = a ⟨s, sphere_subset_closedBall s.2⟩)
    (h1 : ∀ s, H (1, s) = b ⟨s, sphere_subset_closedBall s.2⟩) :
    ∃ K : C(I × closedBall (0 : Fin n → ℝ) 1, Y), (∀ y, K (0, y) = a y) ∧
      (∀ y, K (1, y) = b y) ∧
      ∀ (t : I) (s : sphere (0 : Fin n → ℝ) 1),
        K (t, ⟨s, sphere_subset_closedBall s.2⟩) = H (t, s) := by
  classical
  -- The boundary function, defined everywhere.
  let φ : I × (Fin n → ℝ) → Y := fun p ↦
    if hy : p.2 ∈ sphere (0 : Fin n → ℝ) 1 then H (p.1, ⟨p.2, hy⟩)
    else if (p.1 : ℝ) ≤ 1 / 2 then a (clampBall p.2) else b (clampBall p.2)
  have hφ0 : ∀ y (hy : y ∈ closedBall (0 : Fin n → ℝ) 1), φ (0, y) = a ⟨y, hy⟩ := by
    intro y hy
    by_cases hs : y ∈ sphere (0 : Fin n → ℝ) 1
    · simp only [φ, dite_eq_left hs, h0]
    · simp only [φ, dite_eq_right hs, Icc.coe_zero, clampBall_of_mem hy]
      norm_num
  have hφ1 : ∀ y (hy : y ∈ closedBall (0 : Fin n → ℝ) 1), φ (1, y) = b ⟨y, hy⟩ := by
    intro y hy
    by_cases hs : y ∈ sphere (0 : Fin n → ℝ) 1
    · simp only [φ, dite_eq_left hs, h1]
    · simp only [φ, dite_eq_right hs, Icc.coe_one, clampBall_of_mem hy]
      norm_num
  have hφS : ∀ t y (hy : y ∈ sphere (0 : Fin n → ℝ) 1), φ (t, y) = H (t, ⟨y, hy⟩) := by
    intro t y hy
    simp only [φ, dite_eq_left hy]
  let B0 : Set (I × (Fin n → ℝ)) := {p | p.1 = 0} ∩ {p | p.2 ∈ closedBall 0 1}
  let B1 : Set (I × (Fin n → ℝ)) := {p | p.1 = 1} ∩ {p | p.2 ∈ closedBall 0 1}
  let BS : Set (I × (Fin n → ℝ)) := {p | p.2 ∈ sphere 0 1}
  have hB0 : IsClosed B0 :=
    (isClosed_eq continuous_fst continuous_const).inter
      (isClosed_closedBall.preimage continuous_snd)
  have hB1 : IsClosed B1 :=
    (isClosed_eq continuous_fst continuous_const).inter
      (isClosed_closedBall.preimage continuous_snd)
  have hBS : IsClosed BS := isClosed_sphere.preimage continuous_snd
  have hc0 : ContinuousOn φ B0 := by
    refine (a.continuous.comp (continuous_clampBall.comp continuous_snd)).continuousOn.congr ?_
    rintro ⟨t, y⟩ ⟨ht, hy⟩
    simp only [mem_ofPred_eq] at ht hy
    subst ht
    rw [hφ0 y hy]
    simp only [Function.comp_apply]
    rw [clampBall_of_mem hy]
  have hc1 : ContinuousOn φ B1 := by
    refine (b.continuous.comp (continuous_clampBall.comp continuous_snd)).continuousOn.congr ?_
    rintro ⟨t, y⟩ ⟨ht, hy⟩
    simp only [mem_ofPred_eq] at ht hy
    subst ht
    rw [hφ1 y hy]
    simp only [Function.comp_apply]
    rw [clampBall_of_mem hy]
  have hcS : ContinuousOn φ BS := by
    refine continuousOn_iff_continuous_domRestrict.2 (Continuous.congr
      (f := fun q : BS ↦ H (q.1.1, ⟨q.1.2, q.2⟩)) ?_ fun q ↦ (hφS q.1.1 q.1.2 q.2).symm)
    exact H.continuous.comp ((continuous_fst.comp continuous_subtype_val).prodMk
      ((continuous_snd.comp continuous_subtype_val).subtype_mk _))
  have hc : ContinuousOn φ ((B0 ∪ B1) ∪ BS) :=
    (hc0.union_of_isClosed hc1 hB0 hB1).union_of_isClosed hcS (hB0.union hB1) hBS
  -- The boundary map on the sphere `Sⁿ`.
  have hmaps : MapsTo (fun z : sphere (0 : Fin (n + 1) → ℝ) 1 ↦ uncyl (z : Fin (n + 1) → ℝ))
      univ ((B0 ∪ B1) ∪ BS) := by
    intro z _
    have hz : ‖(z : Fin (n + 1) → ℝ)‖ = 1 := mem_sphere_zero_iff_norm.1 z.2
    have hz' : max |(z : Fin (n + 1) → ℝ) 0| ‖Fin.tail (z : Fin (n + 1) → ℝ)‖ = 1 := by
      rw [← norm_finCons, Fin.cons_self_tail]
      exact hz
    have htail : ‖Fin.tail (z : Fin (n + 1) → ℝ)‖ ≤ 1 := le_of_le_of_eq (le_max_right _ _) hz'
    by_cases hs : ‖Fin.tail (z : Fin (n + 1) → ℝ)‖ = 1
    · exact Or.inr (mem_sphere_zero_iff_norm.2 hs)
    · have h0 : |(z : Fin (n + 1) → ℝ) 0| = 1 := by
        rcases max_choice |(z : Fin (n + 1) → ℝ) 0| ‖Fin.tail (z : Fin (n + 1) → ℝ)‖ with h | h
        · rw [h] at hz'; exact hz'
        · rw [h] at hz'; exact absurd hz' hs
      refine Or.inl ?_
      rcases abs_eq (zero_le_one' ℝ) |>.1 h0 with h | h
      · right
        refine ⟨?_, mem_closedBall_zero_iff.2 htail⟩
        simp only [mem_ofPred_eq, uncyl, h]
        norm_num
      · left
        refine ⟨?_, mem_closedBall_zero_iff.2 htail⟩
        simp only [mem_ofPred_eq, uncyl, h]
        norm_num
  let β : C(sphere (0 : Fin (n + 1) → ℝ) 1, Y) :=
    ⟨fun z ↦ φ (uncyl (z : Fin (n + 1) → ℝ)), by
      rw [← continuousOn_univ]
      exact hc.comp (continuous_uncyl.comp continuous_subtype_val).continuousOn hmaps⟩
  obtain ⟨E, hE⟩ := (β.nullhomotopic_iff_exists_extension_closedBall).1 (hY β)
  have hcylmem (p : I × closedBall (0 : Fin n → ℝ) 1) :
      cyl ((p.1, (p.2 : Fin n → ℝ)) : I × (Fin n → ℝ)) ∈ closedBall (0 : Fin (n + 1) → ℝ) 1 := by
    rw [mem_closedBall_zero_iff, norm_cyl]
    exact max_le (abs_two_mul_sub_one_le _) (mem_closedBall_zero_iff.1 p.2.2)
  -- Points of the cylinder boundary go to the sphere, where `E` is `β`.
  have hEb (p : I × (Fin n → ℝ)) (hp : cyl p ∈ sphere (0 : Fin (n + 1) → ℝ) 1) :
      E ⟨cyl p, sphere_subset_closedBall hp⟩ = φ p := by
    have := hE ⟨cyl p, hp⟩
    rw [this]
    change φ (uncyl (cyl p)) = φ p
    rw [uncyl_cyl]
  refine ⟨⟨fun p ↦ E ⟨cyl (p.1, (p.2 : Fin n → ℝ)), hcylmem p⟩, by
    refine E.continuous.comp (Continuous.subtype_mk ?_ _)
    exact continuous_cyl.comp (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))⟩,
    fun y ↦ ?_, fun y ↦ ?_, fun t s ↦ ?_⟩
  · have hp : cyl ((0 : I), (y : Fin n → ℝ)) ∈ sphere (0 : Fin (n + 1) → ℝ) 1 := by
      rw [mem_sphere_zero_iff_norm, norm_cyl]
      simp only [Icc.coe_zero, mul_zero, zero_sub, abs_neg, abs_one]
      exact max_eq_left (mem_closedBall_zero_iff.1 y.2)
    exact (hEb _ hp).trans (hφ0 y y.2)
  · have hp : cyl ((1 : I), (y : Fin n → ℝ)) ∈ sphere (0 : Fin (n + 1) → ℝ) 1 := by
      rw [mem_sphere_zero_iff_norm, norm_cyl]
      norm_num
      exact mem_closedBall_zero_iff.1 y.2
    exact (hEb _ hp).trans (hφ1 y y.2)
  · have hp : cyl (t, (s : Fin n → ℝ)) ∈ sphere (0 : Fin (n + 1) → ℝ) 1 := by
      rw [mem_sphere_zero_iff_norm, norm_cyl, mem_sphere_zero_iff_norm.1 s.2]
      exact max_eq_right (abs_two_mul_sub_one_le t)
    exact (hEb _ hp).trans (hφS t s s.2)

end Cylinder

end StableAdams.ArithmeticFractureSquare.PostnikovSkeleton
