module

public import StableAdams.Topology.Homotopy.Cofibration.NDRPair
import Mathlib.Tactic.TypeStar

@[expose] public section

/-!
# The mapping-path space and its fiber are well-pointed

For a based map `f : (X, x₀) → (Y, y₀)` between well-pointed spaces, the ordinary mapping-path
space `M_f = {(x, γ) : γ 0 = f x} ⊆ X × C(I, Y)` and its fiber `F_f` over `y₀` are well-pointed at
`(x₀, const y₀)`, and so are their `k`-ifications.
-/

open unitInterval Topology Set Filter StableAdams.ArithmeticFractureSquare.NDR StableAdams.ArithmeticFractureSquare.CompactTest

noncomputable section

universe u v w x

namespace StableAdams.ArithmeticFractureSquare.PathModels

open StableAdams.ArithmeticFractureSquare.Telescope (projI_of_one_le projI_of_nonpos)

variable {X : Type*} {Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- The ordinary mapping-path space `M_f = {(x, γ) : γ 0 = f x}`. -/
def mappingPath (f : C(X, Y)) : Set (X × C(I, Y)) := {p | p.2 0 = f p.1}

/-- The chosen point `(x₀, const_{y₀})` of `M_f` when `f x₀ = y₀`. -/
def mappingPathBase (f : C(X, Y)) {x₀ : X} {y₀ : Y} (h : f x₀ = y₀) : mappingPath f :=
  ⟨(x₀, ContinuousMap.const I y₀), h.symm⟩

theorem pathFiber_subset_mappingPath (f : C(X, Y)) (y₀ : Y) : pathFiber f y₀ ⊆ mappingPath f :=
  fun _ hp => hp.1

/-! ### Interval helpers -/

theorem projI_eq_zero_iff {z : ℝ} : projI z = 0 ↔ z ≤ 0 := by
  refine ⟨fun h => ?_, projI_of_nonpos⟩
  by_contra hz
  push Not at hz
  rcases le_total z 1 with h1 | h1
  · have := congrArg Subtype.val h
    rw [coe_projI hz.le h1] at this
    simp at this; linarith
  · rw [projI_of_one_le h1] at h; exact one_ne_zero h

theorem lt_one_of_projI_lt_one {z : ℝ} (h : projI z < 1) : z < 1 := by
  by_contra hz
  push Not at hz
  rw [projI_of_one_le hz] at h; exact lt_irrefl _ h

/-- The maximum over the interval of a continuous family. -/
def supI {P : Type*} [TopologicalSpace P] (g : C(P × I, I)) (p : P) : ℝ :=
  sSup ((fun s : I => (g (p, s) : ℝ)) '' univ)

theorem continuous_supI {P : Type*} [TopologicalSpace P] (g : C(P × I, I)) :
    Continuous (supI g) :=
  isCompact_univ.continuous_sSup (f := fun p (s : I) => (g (p, s) : ℝ))
    (by have := g.continuous; fun_prop)

theorem le_supI {P : Type*} [TopologicalSpace P] (g : C(P × I, I)) (p : P) (s : I) :
    (g (p, s) : ℝ) ≤ supI g p := by
  have hc : Continuous fun s : I => (g (p, s) : ℝ) := by have := g.continuous; fun_prop
  exact le_csSup (isCompact_univ.bddAbove_image hc.continuousOn) (mem_image_of_mem _ trivial)

theorem supI_le {P : Type*} [TopologicalSpace P] {g : C(P × I, I)} {p : P} {c : ℝ}
    (h : ∀ s : I, (g (p, s) : ℝ) ≤ c) : supI g p ≤ c :=
  csSup_le (image_nonempty.2 univ_nonempty) (by rintro _ ⟨s, -, rfl⟩; exact h s)

/-- NDR data from a deformation that lands in `A` at time one where `u < 1`, by the rescaling
`h (z, t) = H (z, min 1 (t / u z))`. -/
def NDRPairOfTimeOne {Z : Type*} [TopologicalSpace Z] {A : Set Z} (u : C(Z, I))
    (H : C(Z × I, Z)) (hpre : u ⁻¹' {0} = A) (h0 : ∀ z, H (z, 0) = z)
    (hfix : ∀ a ∈ A, ∀ t, H (a, t) = a) (h1 : ∀ z, u z < 1 → H (z, 1) ∈ A) : NDRPair A where
  u := u
  h := ⟨fun p => H (p.1, projI (p.2 / u p.1)),
    continuous_rescale H u (fun p hp s => by
      have hp' : p ∈ A := hpre ▸ hp
      rw [hfix p hp' s, hfix p hp' 0]) (g := Prod.fst) (n := fun p : Z × I => (p.2 : ℝ))
      continuous_fst (by fun_prop)⟩
  preimage_zero := hpre
  h_zero z := by simp only [ContinuousMap.coe_mk, Icc.coe_zero, zero_div, projI_zero, h0]
  h_fix a ha t := hfix a ha _
  h_mem z t hu1 hut := by
    simp only [ContinuousMap.coe_mk]
    by_cases hz : u z = 0
    · have hz' : z ∈ A := hpre ▸ hz
      rw [hfix z hz']; exact hz'
    · have hpos : (0 : ℝ) < u z := lt_of_le_of_ne (u z).2.1 fun h => hz (Subtype.ext h.symm)
      rw [projI_of_one_le ((one_le_div hpos).2 hut)]
      exact h1 z hu1

/-! ### The deformation formulas -/

section Construction

variable (f : C(X, Y)) {x₀ : X} {y₀ : Y} (DX : NDRPair ({x₀} : Set X))
  (DY : NDRPair ({y₀} : Set Y))

/-- `x ↦ max_s u_Y (f (h_X (x, s)))`. -/
def imageSup (x : X) : ℝ :=
  supI (DY.u.comp (f.comp DX.h)) x

/-- `(x, γ) ↦ max_s u_Y (γ s)`. -/
def pathSup (p : X × C(I, Y)) : ℝ :=
  supI (DY.u.comp ⟨fun q : (X × C(I, Y)) × I => q.1.2 q.2, by fun_prop⟩) p

/-- `u_F (x, γ) = min (1, 2 max (u_X x, max_s u_Y (f h_X (x, s)), max_s u_Y (γ s)))`. -/
def mpU : C(X × C(I, Y), I) :=
  ⟨fun p => projI (2 * max (DX.u p.1 : ℝ) (max (imageSup f DX DY p.1) (pathSup DY p))), by
    have h1 := continuous_supI (DY.u.comp (f.comp DX.h))
    have h2 := continuous_supI
      (DY.u.comp ⟨fun q : (X × C(I, Y)) × I => q.1.2 q.2, by fun_prop⟩)
    refine continuous_projI.comp (continuous_const.mul ?_)
    exact (by fun_prop : Continuous fun p : X × C(I, Y) => (DX.u p.1 : ℝ)).max
      ((h1.comp continuous_fst).max h2)⟩

/-- The reversed image path followed by `γ`, on the parameter line: `r ≤ 0 ↦ f h_X (x, -r)`,
`r ≥ 0 ↦ γ r`. -/
def mpG (p : X × C(I, Y)) (r : ℝ) : Y :=
  if r ≤ 0 then f (DX.h (p.1, projI (-r))) else p.2 (projI r)

/-- The time of the second-stage deformation, positive only for `t > 3/4 > u_X x`. -/
def mpMu (x : X) (t : I) : I := projI (min (4 * (t : ℝ) - 3) (3 - 4 * (DX.u x : ℝ)))

/-- The path at time `t`: `s ↦ h_Y (G ((1 + t) s - t), μ)`. -/
def mpPath (p : X × C(I, Y)) (t s : I) : Y :=
  DY.h (mpG f DX p ((1 + (t : ℝ)) * s - t), mpMu DX p.1 t)

theorem mpMu_pos {x : X} {t : I} (h : mpMu DX x t ≠ 0) : (DX.u x : ℝ) < t := by
  have h' : ¬ min (4 * (t : ℝ) - 3) (3 - 4 * (DX.u x : ℝ)) ≤ 0 := fun h'' =>
    h (projI_of_nonpos h'')
  push Not at h'
  have := lt_min_iff.1 h'
  linarith

theorem mpMu_zero (x : X) : mpMu DX x 0 = 0 :=
  projI_of_nonpos (by norm_num)

theorem continuous_mpPath (S : Set (X × C(I, Y))) (hS : S ⊆ mappingPath f) :
    Continuous fun q : (S × I) × I => mpPath f DX DY q.1.1.1 q.1.2 q.2 := by
  unfold mpPath mpMu
  refine DY.h.continuous.comp (Continuous.prodMk ?_ (by fun_prop))
  unfold mpG
  refine Continuous.if_le ?_ ?_ (by fun_prop) continuous_const fun q hq => ?_
  · exact f.continuous.comp (DX.h.continuous.comp (by fun_prop))
  · exact Continuous.eval (by fun_prop) (continuous_projI.comp (by fun_prop))
  · rw [hq, neg_zero, projI_zero, DX.h_zero]
    exact (hS q.1.1.2).symm

/-- The evaluation of the deformation, for a subspace of `M_f`. -/
def mpEv (S : Set (X × C(I, Y))) (hS : S ⊆ mappingPath f) : C((S × I) × I, Y) :=
  ⟨fun q => mpPath f DX DY q.1.1.1 q.1.2 q.2, continuous_mpPath f DX DY S hS⟩

/-! ### Pointwise properties -/

variable {f DX DY}

theorem mpPath_zero {p : X × C(I, Y)} (hp : p ∈ mappingPath f) (s : I) :
    mpPath f DX DY p 0 s = p.2 s := by
  simp only [mpPath, mpMu_zero, DY.h_zero, Icc.coe_zero, add_zero, one_mul, sub_zero, mpG]
  split_ifs with hs
  · have : s = 0 := Subtype.ext (le_antisymm hs s.2.1)
    subst this
    rw [Icc.coe_zero, neg_zero, projI_zero, DX.h_zero]; exact hp.symm
  · rw [projI_coe]

theorem mpPath_base (hf : f x₀ = y₀) (t s : I) :
    mpPath f DX DY (x₀, ContinuousMap.const I y₀) t s = y₀ := by
  have hy : DY.h (y₀, mpMu DX x₀ t) = y₀ := DY.h_fix y₀ rfl _
  simp only [mpPath, mpG]
  split_ifs
  · rw [DX.h_fix x₀ rfl, hf, hy]
  · exact hy

theorem mpPath_start (hf : f x₀ = y₀) (p : X × C(I, Y)) (t : I) :
    mpPath f DX DY p t 0 = f (DX.h (p.1, t)) := by
  have hG : mpG f DX p ((1 + (t : ℝ)) * ((0 : I) : ℝ) - t) = f (DX.h (p.1, t)) := by
    simp only [mpG, Icc.coe_zero, mul_zero, zero_sub, neg_nonpos, neg_neg, projI_coe]
    rw [ite_eq_left_iff.2 (fun h => absurd t.2.1 h)]
  rw [mpPath, hG]
  by_cases hμ : mpMu DX p.1 t = 0
  · rw [hμ, DY.h_zero]
  · have hx : DX.h (p.1, t) = x₀ :=
      DX.h_mem _ _ (by have := mpMu_pos DX hμ; exact lt_of_lt_of_le this t.2.2)
        (le_of_lt (mpMu_pos DX hμ))
    rw [hx, hf]; exact DY.h_fix y₀ rfl _

theorem mpPath_end (p : X × C(I, Y)) (t : I) (hp : p.2 1 = y₀) :
    mpPath f DX DY p t 1 = y₀ := by
  have hG : mpG f DX p ((1 + (t : ℝ)) * ((1 : I) : ℝ) - t) = p.2 1 := by
    simp only [mpG, Icc.coe_one, mul_one, add_sub_cancel_right]
    rw [ite_eq_right_iff.2 (fun h => absurd h (by norm_num)), projI_eq (t := 1) (by simp)]
  rw [mpPath, hG, hp]; exact DY.h_fix y₀ rfl _

theorem mpU_lt_one {p : X × C(I, Y)} (h : mpU f DX DY p < 1) :
    (DX.u p.1 : ℝ) < 1 / 2 ∧ imageSup f DX DY p.1 < 1 / 2 ∧ pathSup DY p < 1 / 2 := by
  have h' := lt_one_of_projI_lt_one h
  refine ⟨?_, ?_, ?_⟩ <;> linarith [le_max_left (DX.u p.1 : ℝ) (max (imageSup f DX DY p.1)
    (pathSup DY p)), le_max_left (imageSup f DX DY p.1) (pathSup DY p),
    le_max_right (imageSup f DX DY p.1) (pathSup DY p),
    le_max_right (DX.u p.1 : ℝ) (max (imageSup f DX DY p.1) (pathSup DY p))]

theorem mpPath_one {p : X × C(I, Y)} (h : mpU f DX DY p < 1) (s : I) :
    mpPath f DX DY p 1 s = y₀ := by
  obtain ⟨hx, hi, hp⟩ := mpU_lt_one h
  have hμ : mpMu DX p.1 1 = 1 := projI_of_one_le (by
    simp only [Icc.coe_one]; exact le_min (by norm_num) (by linarith))
  rw [mpPath, hμ]
  refine DY.h_mem _ _ ?_ (unitInterval.le_one _)
  rw [← Subtype.coe_lt_coe, Icc.coe_one]
  simp only [mpG]
  split_ifs
  · exact lt_of_le_of_lt (le_supI (DY.u.comp (f.comp DX.h)) p.1 (projI (-((1 + 1) * s - 1))))
      (by unfold imageSup at hi; linarith)
  · exact lt_of_le_of_lt (le_supI (DY.u.comp ⟨fun q : (X × C(I, Y)) × I => q.1.2 q.2,
      by fun_prop⟩) p (projI ((1 + 1) * s - 1))) (by unfold pathSup at hp; linarith)

theorem mpU_eq_zero_iff (hf : f x₀ = y₀) (p : X × C(I, Y)) :
    mpU f DX DY p = 0 ↔ p = (x₀, ContinuousMap.const I y₀) := by
  change projI _ = 0 ↔ _
  rw [projI_eq_zero_iff]
  constructor
  · intro h
    have hm : max (DX.u p.1 : ℝ) (max (imageSup f DX DY p.1) (pathSup DY p)) ≤ 0 := by linarith
    have hx : (DX.u p.1 : ℝ) ≤ 0 := (le_max_left _ _).trans hm
    have hp : pathSup DY p ≤ 0 := ((le_max_right _ _).trans (le_max_right _ _)).trans hm
    have hx' : p.1 = x₀ := (DX.u_eq_zero_iff p.1).1 (Subtype.ext (le_antisymm hx (DX.u p.1).2.1))
    have hγ : ∀ s, p.2 s = y₀ := fun s => by
      have := (le_supI (DY.u.comp ⟨fun q : (X × C(I, Y)) × I => q.1.2 q.2, by fun_prop⟩)
        p s).trans hp
      exact (DY.u_eq_zero_iff _).1 (Subtype.ext (le_antisymm this (DY.u _).2.1))
    exact Prod.ext hx' (ContinuousMap.ext hγ)
  · rintro rfl
    have hux : (DX.u x₀ : ℝ) = 0 := by rw [(DX.u_eq_zero_iff x₀).2 rfl]; rfl
    have huy : (DY.u y₀ : ℝ) = 0 := by rw [(DY.u_eq_zero_iff y₀).2 rfl]; rfl
    have h1 : imageSup f DX DY x₀ ≤ 0 := supI_le fun s => by
      simp [DX.h_fix x₀ rfl, hf, huy]
    have h2 : pathSup DY (x₀, ContinuousMap.const I y₀) ≤ 0 := supI_le fun s => by
      simp [huy]
    have : max (DX.u x₀ : ℝ) (max (imageSup f DX DY x₀)
        (pathSup DY (x₀, ContinuousMap.const I y₀))) ≤ 0 :=
      max_le hux.le (max_le h1 h2)
    linarith

/-! ### NDR data on subspaces of `M_f` -/

variable (f DX DY)

/-- The deformation on a subspace `S ⊆ M_f` stable under the formulas. -/
def mpDeform (S : Set (X × C(I, Y))) (hS : S ⊆ mappingPath f)
    (hpres : ∀ p ∈ S, ∀ t (γ : C(I, Y)), (∀ s, γ s = mpPath f DX DY p t s) →
      (DX.h (p.1, t), γ) ∈ S) : C(S × I, S) :=
  ⟨fun q => ⟨(DX.h (q.1.1.1, q.2), (mpEv f DX DY S hS).curry q),
      hpres _ q.1.2 _ _ fun _ => rfl⟩,
    ((DX.h.continuous.comp (by fun_prop)).prodMk
      (mpEv f DX DY S hS).curry.continuous).subtype_mk _⟩

/-- NDR data for the chosen point of a subspace `S ⊆ M_f` stable under the formulas. -/
def mpNDR (hf : f x₀ = y₀) (S : Set (X × C(I, Y))) (hS : S ⊆ mappingPath f)
    (hpres : ∀ p ∈ S, ∀ t (γ : C(I, Y)), (∀ s, γ s = mpPath f DX DY p t s) →
      (DX.h (p.1, t), γ) ∈ S) (b : S) (hb : b.1 = (x₀, ContinuousMap.const I y₀)) :
    NDRPair ({b} : Set S) :=
  NDRPairOfTimeOne ((mpU f DX DY).comp ⟨Subtype.val, continuous_subtype_val⟩)
    (mpDeform f DX DY S hS hpres)
    (by
      ext p
      simp only [mem_preimage, ContinuousMap.comp_apply, ContinuousMap.coe_mk, mem_singleton_iff]
      rw [mpU_eq_zero_iff hf, ← hb, Subtype.ext_iff])
    (fun p => by
      apply Subtype.ext
      refine Prod.ext (DX.h_zero _) (ContinuousMap.ext fun s => ?_)
      exact mpPath_zero (hS p.2) s)
    (fun a ha t => by
      rw [mem_singleton_iff] at ha
      subst ha
      apply Subtype.ext
      change (DX.h (a.1.1, t), (mpEv f DX DY S hS).curry (a, t)) = a.1
      rw [hb]
      refine Prod.ext (DX.h_fix x₀ rfl t) (ContinuousMap.ext fun s => ?_)
      change mpPath f DX DY a.1 t s = y₀
      rw [hb]; exact mpPath_base hf t s)
    (fun p hp => by
      rw [mem_singleton_iff]
      apply Subtype.ext
      change (DX.h (p.1.1, 1), (mpEv f DX DY S hS).curry (p, 1)) = b.1
      rw [hb]
      have hp' : mpU f DX DY p.1 < 1 := hp
      have hx : (DX.u p.1.1 : ℝ) < 1 := by linarith [(mpU_lt_one hp').1]
      exact Prod.ext (DX.h_mem _ _ hx (unitInterval.le_one _))
        (ContinuousMap.ext fun s => mpPath_one hp' s))

end Construction

/-! ### Exports -/

section Exports

variable {f : C(X, Y)} {x₀ : X} {y₀ : Y}

theorem mappingPath_pres (hf : f x₀ = y₀) (DX : NDRPair ({x₀} : Set X))
    (DY : NDRPair ({y₀} : Set Y)) :
    ∀ p ∈ mappingPath f, ∀ t (γ : C(I, Y)), (∀ s, γ s = mpPath f DX DY p t s) →
      (DX.h (p.1, t), γ) ∈ mappingPath f := fun p _ t γ hγ => by
  change γ 0 = f (DX.h (p.1, t))
  rw [hγ, mpPath_start hf]

theorem pathFiber_pres (hf : f x₀ = y₀) (DX : NDRPair ({x₀} : Set X))
    (DY : NDRPair ({y₀} : Set Y)) :
    ∀ p ∈ pathFiber f y₀, ∀ t (γ : C(I, Y)), (∀ s, γ s = mpPath f DX DY p t s) →
      (DX.h (p.1, t), γ) ∈ pathFiber f y₀ := fun p hp t γ hγ => by
  refine ⟨?_, ?_⟩
  · change γ 0 = f (DX.h (p.1, t))
    rw [hγ, mpPath_start hf]
  · change γ 1 = y₀
    rw [hγ]; exact mpPath_end p t hp.2

/-- `M_f` is well-pointed at `(x₀, const_{y₀})`. -/
theorem isClosedHEP_mappingPath_base {X : Type u} {Y : Type v} [TopologicalSpace X]
    [TopologicalSpace Y] {f : C(X, Y)} {x₀ : X} {y₀ : Y} (hf : f x₀ = y₀)
    (hX : IsClosedHEP.{u} ({x₀} : Set X)) (hY : IsClosedHEP.{v} ({y₀} : Set Y)) :
    IsClosedHEP.{w} ({mappingPathBase f hf} : Set (mappingPath f)) :=
  closed_hep_of_ndr (mpNDR f (ndr_of_closed_hep hX).some (ndr_of_closed_hep hY).some hf
    (mappingPath f) subset_rfl (mappingPath_pres hf _ _) _ rfl)

/-- The fiber `F_f` over `y₀` is well-pointed at `(x₀, const_{y₀})`. -/
theorem isClosedHEP_pathFiber_base {X : Type u} {Y : Type v} [TopologicalSpace X]
    [TopologicalSpace Y] {f : C(X, Y)} {x₀ : X} {y₀ : Y} (hf : f x₀ = y₀)
    (hX : IsClosedHEP.{u} ({x₀} : Set X)) (hY : IsClosedHEP.{v} ({y₀} : Set Y)) :
    IsClosedHEP.{w} ({pathFiberBase f hf} : Set (pathFiber f y₀)) :=
  closed_hep_of_ndr (mpNDR f (ndr_of_closed_hep hX).some (ndr_of_closed_hep hY).some hf
    (pathFiber f y₀) (pathFiber_subset_mappingPath f y₀) (pathFiber_pres hf _ _) _ rfl)

end Exports

end StableAdams.ArithmeticFractureSquare.PathModels
