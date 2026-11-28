module

public import StableAdams.AlgebraicTopology.SimplicialObject.GeometricRealization.ConeSmash.IntervalCone
public import Mathlib.Topology.Homotopy.Equiv
public import Mathlib.Analysis.InnerProductSpace.Defs
public import Mathlib.Analysis.Normed.Lp.ProdLp
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Tactic.Linter.Style

@[expose] public section

/-!
# The mapping cone `M(E ∖ 0 ↪ E)` and the sphere `S(E ⊕ ℝ)`

For a real inner product space `E`, the based mapping cone `MC E = M(E ∖ 0 ↪ E)` (the realized
coordinate space of the `(𝒟, GL)` models, `StableAdams.SimplicialSpaceRealization.MCone` of `punctIncl`) is compared with the
unit sphere `SphE E = {(x, y) | ‖x‖² + y² = 1}` of `E × ℝ`:

* `phiMC`: the inverse stereographic projection of `(u, t) ↦ u / t` (tip ↦ north pole, `a ↦ σ⁻¹ a`);
* `gFun` (`continuous_gFun`, finite-dimensional nontrivial `E`): lower hemisphere ↦ `σ(x, y)` in `E`,
  upper hemisphere ↦ the cone point `(x / ‖x‖, ‖x‖ / (1 + y))`; continuity at the north pole uses that
  small cone parameters on unit vectors approach the tip (`exists_delta_mcU`, tube lemma);
* `phiMC_gFun`: `φ ∘ g = id`.
-/

open Topology unitInterval StableAdams.SimplicialSpaceRealization Filter Set

noncomputable section

namespace StableAdams.ConnectiveComplexKTheory.SphereZigzagCoordinates

variable (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- `E ∖ 0`. -/
abbrev PU : Type := ({0}ᶜ : Set E)

/-- The inclusion `E ∖ 0 ↪ E`. -/
def pIncl : C(PU E, E) := ⟨Subtype.val, continuous_subtype_val⟩

/-- The mapping cone `M(E ∖ 0 ↪ E)`. -/
abbrev MC : Type := MCone (pIncl E)

/-- The unit sphere of `E × ℝ` (Euclidean norm), as an explicit subtype. -/
abbrev SphE : Type := {p : E × ℝ // ‖p.1‖ ^ 2 + p.2 ^ 2 = 1}

variable {E}

theorem den_pos (u : PU E) (t : ℝ) : 0 < ‖(u : E)‖ ^ 2 + t ^ 2 := by
  have : (u : E) ≠ 0 := u.2
  have := norm_pos_iff.2 this
  positivity

/-- Inverse stereographic coordinates of `u / t`. -/
def stU (u : PU E) (t : ℝ) : E × ℝ :=
  ((2 * t / (‖(u : E)‖ ^ 2 + t ^ 2)) • (u : E), (‖(u : E)‖ ^ 2 - t ^ 2) / (‖(u : E)‖ ^ 2 + t ^ 2))

theorem stU_mem (u : PU E) (t : ℝ) : ‖(stU u t).1‖ ^ 2 + (stU u t).2 ^ 2 = 1 := by
  have hD := den_pos u t
  simp only [stU, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  field_simp
  ring

/-- Inverse stereographic coordinates of `a`. -/
def stA (a : E) : E × ℝ := ((2 / (‖a‖ ^ 2 + 1)) • a, (‖a‖ ^ 2 - 1) / (‖a‖ ^ 2 + 1))

theorem stA_mem (a : E) : ‖(stA a).1‖ ^ 2 + (stA a).2 ^ 2 = 1 := by
  have hD : 0 < ‖a‖ ^ 2 + 1 := by positivity
  simp only [stA, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  field_simp
  ring

theorem stU_zero (u : PU E) : stU u 0 = ((0 : E), 1) := by
  have hD := den_pos u 0
  simp only [stU]
  refine Prod.ext (by simp) ?_
  field_simp
  simp

theorem stU_one (u : PU E) : stU u 1 = stA (u : E) := by
  simp [stU, stA]

theorem continuous_stU : Continuous fun p : PU E × ℝ => stU p.1 p.2 := by
  have hD : ∀ p : PU E × ℝ, ‖(p.1 : E)‖ ^ 2 + p.2 ^ 2 ≠ 0 := fun p => (den_pos p.1 p.2).ne'
  refine Continuous.prodMk ?_ ?_
  · exact ((continuous_const.mul continuous_snd).div (by fun_prop) hD).smul
      (continuous_subtype_val.comp continuous_fst)
  · exact (by fun_prop : Continuous fun p : PU E × ℝ => ‖(p.1 : E)‖ ^ 2 - p.2 ^ 2).div (by fun_prop) hD

/-- The representative map of `φ`. -/
def phiRep : Unit ⊕ E ⊕ (PU E × I) → SphE E
  | .inl _ => ⟨((0 : E), 1), by simp⟩
  | .inr (.inl a) => ⟨stA a, stA_mem a⟩
  | .inr (.inr (u, t)) => ⟨stU u t, stU_mem u t⟩

theorem continuous_phiRep : Continuous (phiRep (E := E)) := by
  refine continuous_sum_dom.2 ⟨continuous_const, continuous_sum_dom.2 ⟨?_, ?_⟩⟩
  · refine Continuous.subtype_mk ?_ _
    refine Continuous.prodMk ?_ ?_
    · exact ((continuous_const.div (by fun_prop) fun a => (by positivity : ‖a‖ ^ 2 + 1 ≠ 0)).smul
        continuous_id)
    · exact (by fun_prop : Continuous fun a : E => ‖a‖ ^ 2 - 1).div (by fun_prop)
        fun a => (by positivity : ‖a‖ ^ 2 + 1 ≠ 0)
  · exact Continuous.subtype_mk (continuous_stU.comp (continuous_fst.prodMk
      (continuous_subtype_val.comp continuous_snd))) _

/-- **`φ : M(E ∖ 0 ↪ E) → S(E ⊕ ℝ)`**, the inverse stereographic projection of `(u, t) ↦ u / t`. -/
def phiMC : C(MC E, SphE E) where
  toFun := Quot.lift phiRep fun a b h => by
    cases h with
    | zero x => exact Subtype.ext (stU_zero x)
    | one x => exact Subtype.ext (stU_one x)
  continuous_toFun := continuous_quot_lift _ continuous_phiRep



/-- **Small cone parameters on unit vectors approach the tip.** -/
theorem exists_delta_mcU [FiniteDimensional ℝ E] {W : Set (MC E)} (hW : W ∈ 𝓝 (mcBase : MC E)) :
    ∃ δ > (0 : ℝ), ∀ (u : PU E), ‖(u : E)‖ = 1 → ∀ t : I, (t : ℝ) < δ → (mcU u t : MC E) ∈ W := by
  obtain ⟨O, hOW, hO, hbO⟩ := mem_nhds_iff.1 hW
  let j : PU E × I → MC E := fun p => mcU p.1 p.2
  have hj : Continuous j := (mcMk (f := pIncl E)).continuous.comp
    (continuous_inr.comp (continuous_inr.comp continuous_id))
  let K : Set (PU E) := {u | ‖(u : E)‖ = 1}
  have hK : IsCompact K := by
    have hS : IsCompact (Metric.sphere (0 : E) 1) := isCompact_sphere 0 1
    rw [Topology.IsInducing.subtypeVal.isCompact_iff]
    convert hS using 1
    ext x
    simp only [mem_image, mem_ofPred_eq, mem_sphere_iff_norm, sub_zero, K]
    constructor
    · rintro ⟨u, hu, rfl⟩; exact hu
    · intro hx
      exact ⟨⟨x, fun h => by simp [show x = 0 from h] at hx⟩, hx, rfl⟩
  have hsub : K ×ˢ ({0} : Set I) ⊆ j ⁻¹' O := by
    rintro ⟨u, t⟩ ⟨_, ht⟩
    simp only [mem_singleton_iff] at ht
    subst ht
    change (mcU u 0 : MC E) ∈ O
    rw [mcU_zero]; exact hbO
  obtain ⟨a, b, ha, hb, hKa, h0b, hab⟩ :=
    generalized_tube_lemma hK isCompact_singleton (hO.preimage hj) hsub
  obtain ⟨ε, hε, hεb⟩ := Metric.isOpen_iff.1 hb 0 (h0b rfl)
  refine ⟨ε, hε, fun u hu t ht => hOW (hab (show (u, t) ∈ a ×ˢ b from ⟨hKa hu, hεb ?_⟩))⟩
  rw [Metric.mem_ball, Subtype.dist_eq]
  simpa [abs_of_nonneg t.2.1] using ht


variable [Nontrivial E]

/-- A fixed unit vector. -/
def e0 : E := ‖(exists_ne (0 : E)).choose‖⁻¹ • (exists_ne (0 : E)).choose

theorem norm_e0 : ‖(e0 : E)‖ = 1 := by
  have h := (exists_ne (0 : E)).choose_spec
  rw [e0, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 h)]

theorem e0_ne : (e0 : E) ≠ 0 := fun h => by simpa [h] using (norm_e0 (E := E))

open Classical in
/-- `x / ‖x‖`, and `e0` at `0`. -/
def unitize (x : E) : PU E :=
  if h : x = 0 then ⟨e0, e0_ne⟩
  else ⟨‖x‖⁻¹ • x, fun h0 => by
    simp only [mem_singleton_iff] at h0
    exact h ((smul_eq_zero.1 h0).resolve_left (inv_ne_zero (norm_ne_zero_iff.2 h)))⟩

theorem norm_unitize (x : E) : ‖(unitize x : E)‖ = 1 := by
  by_cases h : x = 0
  · simp only [unitize, h, dite_true]; exact norm_e0
  · simp only [unitize, h, dite_false, norm_smul, norm_inv, norm_norm]
    exact inv_mul_cancel₀ (norm_ne_zero_iff.2 h)

theorem unitize_of_ne {x : E} (h : x ≠ 0) : (unitize x : E) = ‖x‖⁻¹ • x := by
  simp only [unitize, h, dite_false]

theorem continuousAt_unitize {x : E} (h : x ≠ 0) : ContinuousAt (unitize (E := E)) x := by
  have hev : (fun y => (unitize y : E)) =ᶠ[𝓝 x] fun y => ‖y‖⁻¹ • y :=
    Filter.mem_of_superset (isOpen_ne.mem_nhds h) fun y hy => unitize_of_ne hy
  have : ContinuousAt (fun y : E => (unitize y : E)) x :=
    ((continuous_norm.continuousAt.inv₀ (norm_ne_zero_iff.2 h)).smul continuousAt_id).congr hev.symm
  exact (Topology.IsInducing.subtypeVal.continuousAt_iff).2 this

theorem continuous_mcU : Continuous fun p : PU E × I => (mcU p.1 p.2 : MC E) :=
  (mcMk (f := pIncl E)).continuous.comp (continuous_inr.comp (continuous_inr.comp continuous_id))

theorem continuous_mcA : Continuous fun a : E => (mcA a : MC E) :=
  (mcMk (f := pIncl E)).continuous.comp (continuous_inr.comp continuous_inl)

/-- The cone parameter `‖x‖ / (1 + y)` of a point of the upper hemisphere. -/
def tPar (p : SphE E) : I := Set.projIcc 0 1 zero_le_one (‖p.1.1‖ / (1 + p.1.2))

/-- The upper-hemisphere branch of `g`. -/
def gUp (p : SphE E) : MC E := mcU (unitize p.1.1) (tPar p)

/-- The lower-hemisphere branch of `g`. -/
def gLo (p : SphE E) : MC E := mcA ((1 - p.1.2)⁻¹ • p.1.1)

open Classical in
/-- **`g : S(E ⊕ ℝ) → M(E ∖ 0 ↪ E)`**, a section of `φ`. -/
def gFun (p : SphE E) : MC E := if p.1.2 ≤ 0 then gLo p else gUp p

theorem continuousOn_gLo : ContinuousOn (gLo (E := E)) {p | p.1.2 ≤ 0} := by
  refine continuous_mcA.comp_continuousOn ?_
  refine ContinuousOn.smul ?_ (continuous_fst.comp continuous_subtype_val).continuousOn
  refine ContinuousOn.fun_inv₀ (by fun_prop) fun p hp => ?_
  have : p.1.2 ≤ 0 := hp
  linarith

theorem continuousAt_tPar {p : SphE E} (hp : 0 ≤ p.1.2) : ContinuousAt (tPar (E := E)) p := by
  refine (continuous_projIcc (h := zero_le_one (α := ℝ))).continuousAt.comp ?_
  exact ((continuous_norm.comp (continuous_fst.comp continuous_subtype_val)).continuousAt).div
    ((continuous_const.add (continuous_snd.comp continuous_subtype_val)).continuousAt) (by linarith)

theorem continuousOn_gUp [FiniteDimensional ℝ E] : ContinuousOn (gUp (E := E)) {p | 0 ≤ p.1.2} := by
  intro p hp
  have hp' : 0 ≤ p.1.2 := hp
  by_cases hx : p.1.1 = 0
  · -- the north pole: approach the tip
    have hval : ‖p.1.1‖ / (1 + p.1.2) = 0 := by rw [hx, norm_zero, zero_div]
    have htp : tPar p = 0 := by
      rw [tPar, hval]; exact Set.projIcc_left _
    have hgp : gUp p = (mcBase : MC E) := by rw [gUp, htp, mcU_zero]
    refine (ContinuousAt.continuousWithinAt ?_)
    rw [ContinuousAt, hgp]
    intro W hW
    obtain ⟨δ, hδ, hδW⟩ := exists_delta_mcU hW
    have hc : ContinuousAt (fun q : SphE E => ‖q.1.1‖ / (1 + q.1.2)) p :=
      ((continuous_norm.comp (continuous_fst.comp continuous_subtype_val)).continuousAt).div
        ((continuous_const.add (continuous_snd.comp continuous_subtype_val)).continuousAt) (by linarith)
    have hev : ∀ᶠ q in 𝓝 p, ‖q.1.1‖ / (1 + q.1.2) < δ :=
      hc.eventually (Iio_mem_nhds (show ‖p.1.1‖ / (1 + p.1.2) < δ by rw [hval]; exact hδ))
    rw [Filter.mem_map]
    filter_upwards [hev] with q hq
    refine hδW (unitize q.1.1) (norm_unitize _) (tPar q) ?_
    change (Set.projIcc (0 : ℝ) 1 zero_le_one (‖q.1.1‖ / (1 + q.1.2)) : ℝ) < δ
    rw [Set.coe_projIcc]
    exact lt_of_le_of_lt (max_le_max le_rfl (min_le_right _ _)) (max_lt hδ hq)
  · exact (continuous_mcU.continuousAt.comp
      (((continuousAt_unitize hx).comp (f := fun q : SphE E => q.1.1)
        (by fun_prop : Continuous fun q : SphE E => q.1.1).continuousAt).prodMk
        (continuousAt_tPar hp'))).continuousWithinAt

theorem gLo_eq_gUp {p : SphE E} (h : p.1.2 = 0) : gLo p = gUp p := by
  have hx : ‖p.1.1‖ = 1 := by
    have := p.2
    rw [h] at this
    have h2 : ‖p.1.1‖ ^ 2 = 1 := by linarith
    have := norm_nonneg p.1.1
    nlinarith
  have hx0 : p.1.1 ≠ 0 := norm_ne_zero_iff.1 (by rw [hx]; norm_num)
  have ht : tPar p = 1 := by
    rw [tPar, h, hx, add_zero, div_one]; exact Set.projIcc_right _
  rw [gLo, gUp, ht, mcU_one, h, sub_zero, inv_one, one_smul]
  congr 1
  change p.1.1 = (unitize p.1.1 : E)
  rw [unitize_of_ne hx0, hx, inv_one, one_smul]

theorem continuous_gFun [FiniteDimensional ℝ E] : Continuous (gFun (E := E)) := by
  unfold gFun
  exact continuous_if_le (continuous_snd.comp continuous_subtype_val) continuous_const
    continuousOn_gLo continuousOn_gUp fun p h => gLo_eq_gUp h


theorem phiMC_mcA (a : E) : phiMC (mcA a : MC E) = ⟨stA a, stA_mem a⟩ := rfl

theorem phiMC_mcU (u : PU E) (t : I) : phiMC (mcU u t : MC E) = ⟨stU u t, stU_mem u t⟩ := rfl

theorem phiMC_gLo {p : SphE E} (hp : p.1.2 ≤ 0) : phiMC (gLo p) = p := by
  obtain ⟨⟨x, y⟩, hxy⟩ := p
  simp only at hp hxy
  have h1 : 0 < 1 - y := by linarith
  have hx2 : ‖x‖ ^ 2 = 1 - y ^ 2 := by linarith
  apply Subtype.ext
  change stA ((1 - y)⁻¹ • x) = (x, y)
  have hn : ‖(1 - y)⁻¹ • x‖ ^ 2 = ‖x‖ ^ 2 / (1 - y) ^ 2 := by
    rw [norm_smul, norm_inv, Real.norm_eq_abs, abs_of_pos h1, mul_pow, inv_pow, div_eq_inv_mul]
  have hD : ‖x‖ ^ 2 / (1 - y) ^ 2 + 1 = 2 / (1 - y) := by
    rw [hx2]; field_simp; ring
  simp only [stA, hn, hD]
  refine Prod.ext ?_ ?_
  · simp only [smul_smul]
    convert one_smul ℝ x using 2
    field_simp
  · simp only
    rw [hx2]; field_simp; ring

theorem phiMC_gUp {p : SphE E} (hp : 0 < p.1.2) : phiMC (gUp p) = p := by
  obtain ⟨⟨x, y⟩, hxy⟩ := p
  simp only at hp hxy
  have hx2 : ‖x‖ ^ 2 = 1 - y ^ 2 := by linarith
  by_cases hx : x = 0
  · have hy : y = 1 := by
      rw [hx, norm_zero] at hx2
      nlinarith
    apply Subtype.ext
    have ht : tPar (⟨(x, y), hxy⟩ : SphE E) = 0 := by
      rw [tPar]; simp only [hx, norm_zero, zero_div]; exact Set.projIcc_left _
    change (phiMC (mcU _ (tPar ⟨(x, y), hxy⟩) : _)).1 = _
    rw [ht, phiMC_mcU]
    change stU _ 0 = _
    rw [stU_zero]
    show ((0 : E), (1 : ℝ)) = (x, y)
    rw [hx, hy]
  · have hn : 0 < ‖x‖ := norm_pos_iff.2 hx
    have hle : ‖x‖ / (1 + y) ≤ 1 := by
      rw [div_le_one (by linarith)]
      nlinarith [norm_nonneg x]
    have ht : (tPar (⟨(x, y), hxy⟩ : SphE E) : ℝ) = ‖x‖ / (1 + y) := by
      rw [tPar, Set.coe_projIcc]
      simp only
      rw [max_eq_right (by positivity), min_eq_right hle]
    apply Subtype.ext
    change stU (unitize x) (tPar ⟨(x, y), hxy⟩ : ℝ) = (x, y)
    rw [ht]
    have hu : (unitize x : E) = ‖x‖⁻¹ • x := unitize_of_ne hx
    have hnu : ‖(unitize x : E)‖ = 1 := norm_unitize x
    have h1y : 0 < 1 + y := by linarith
    have hnu' : ‖‖x‖⁻¹ • x‖ = 1 := by rw [← hu]; exact hnu
    simp only [stU, hu, hnu']
    refine Prod.ext ?_ ?_
    · simp only [smul_smul]
      convert one_smul ℝ x using 2
      field_simp
      rw [hx2]
      ring
    · simp only
      field_simp
      rw [hx2]
      ring

/-- **`φ ∘ g = id`.** -/
theorem phiMC_gFun (p : SphE E) : phiMC (gFun p) = p := by
  unfold gFun
  split_ifs with h
  · exact phiMC_gLo h
  · exact phiMC_gUp (not_le.1 h)


/-! ### The homotopy `id ≃ g ∘ φ` -/

/-- Positive rescaling of a nonzero vector. -/
def posU (c : ℝ) (hc : 0 < c) (u : PU E) : PU E := ⟨c • (u : E), smul_ne_zero hc.ne' u.2⟩

theorem one_le_maxA (a : E) : 1 ≤ max ‖a‖ 1 := le_max_right _ _

/-- The cone point of the homotopy at `a ∈ E`, `‖a‖ ≥ 1`. -/
def hA (a : E) (s : I) : MC E :=
  if ‖a‖ ≤ 1 then mcA a
  else mcU (posU ((max ‖a‖ 1) ^ (1 - (s : ℝ))) (Real.rpow_pos_of_pos (by linarith [one_le_maxA a]) _)
    (unitize a)) (Set.projIcc 0 1 zero_le_one ((max ‖a‖ 1) ^ (-(s : ℝ))))

theorem maxU_pos (u : PU E) (t : I) : 0 < max ‖(u : E)‖ (t : ℝ) :=
  lt_max_of_lt_left (norm_pos_iff.2 u.2)

/-- The cone point of the homotopy at `(u, t)`. -/
def hU (u : PU E) (t : I) (s : I) : MC E :=
  mcU (posU ((max ‖(u : E)‖ (t : ℝ)) ^ (-(s : ℝ))) (Real.rpow_pos_of_pos (maxU_pos u t) _) u)
    (Set.projIcc 0 1 zero_le_one ((t : ℝ) * (max ‖(u : E)‖ (t : ℝ)) ^ (-(s : ℝ))))

/-- The representative homotopy. -/
def hRep : (Unit ⊕ E ⊕ (PU E × I)) → I → MC E
  | .inl _, _ => mcBase
  | .inr (.inl a), s => hA a s
  | .inr (.inr (u, t)), s => hU u t s

theorem hU_zero (u : PU E) (s : I) : hU u 0 s = mcBase := by
  have : Set.projIcc (0 : ℝ) 1 zero_le_one (((0 : I) : ℝ) * (max ‖(u : E)‖ ((0 : I) : ℝ)) ^ (-(s : ℝ))) = 0 := by
    rw [Set.Icc.coe_zero, zero_mul]; exact Set.projIcc_left _
  rw [hU, this, mcU_zero]

theorem hU_one (u : PU E) (s : I) : hU u 1 s = hA (u : E) s := by
  unfold hU hA
  have hm : max ‖(u : E)‖ ((1 : I) : ℝ) = max ‖(u : E)‖ 1 := by rw [Set.Icc.coe_one]
  by_cases h : ‖(u : E)‖ ≤ 1
  · rw [ite_eq_left h]
    have h1 : max ‖(u : E)‖ ((1 : I) : ℝ) = 1 := by rw [hm]; exact max_eq_right h
    have ht : Set.projIcc (0 : ℝ) 1 zero_le_one (((1 : I) : ℝ) * (max ‖(u : E)‖ ((1 : I) : ℝ)) ^ (-(s : ℝ))) = 1 := by
      rw [h1, Real.one_rpow, Set.Icc.coe_one, one_mul]; exact Set.projIcc_right _
    rw [ht, mcU_one]
    congr 1
    change (1 : ℝ) • (u : E) = (u : E) |> fun _ => _
    simp only [posU, h1, Real.one_rpow, one_smul]
    rfl
  · rw [ite_eq_right h]
    have hu1 : 1 < ‖(u : E)‖ := not_le.1 h
    have hmax : max ‖(u : E)‖ 1 = ‖(u : E)‖ := max_eq_left hu1.le
    have hupos : 0 < ‖(u : E)‖ := by linarith
    congr 1
    · apply Subtype.ext
      change ((max ‖(u : E)‖ ((1 : I) : ℝ)) ^ (-(s : ℝ))) • (u : E) =
        ((max ‖(u : E)‖ 1) ^ (1 - (s : ℝ))) • (unitize (u : E) : E)
      rw [hm, hmax, unitize_of_ne u.2, smul_smul]
      congr 1
      rw [Real.rpow_sub hupos, Real.rpow_one, Real.rpow_neg hupos.le]
      field_simp
    · first | rfl | simp [Set.Icc.coe_one]


theorem continuous_posU_pair {X : Type} [TopologicalSpace X] {c : X → ℝ} {v : X → PU E}
    (hc : Continuous c) (hv : Continuous v) (hpos : ∀ x, 0 < c x) :
    Continuous fun x => posU (c x) (hpos x) (v x) :=
  (hc.smul (continuous_subtype_val.comp hv)).subtype_mk _

theorem continuous_hU : Continuous fun p : (PU E × I) × I => hU p.1.1 p.1.2 p.2 := by
  have hm : Continuous fun p : (PU E × I) × I => max ‖(p.1.1 : E)‖ (p.1.2 : ℝ) := by fun_prop
  have hmpos : ∀ p : (PU E × I) × I, 0 < max ‖(p.1.1 : E)‖ (p.1.2 : ℝ) := fun p => maxU_pos _ _
  have hr : Continuous fun p : (PU E × I) × I => (max ‖(p.1.1 : E)‖ (p.1.2 : ℝ)) ^ (-(p.2 : ℝ)) :=
    hm.rpow (by fun_prop) fun p => Or.inl (hmpos p).ne'
  refine continuous_mcU.comp (Continuous.prodMk ?_ ?_)
  · exact continuous_posU_pair hr (by fun_prop) fun p => Real.rpow_pos_of_pos (hmpos p) _
  · exact (continuous_projIcc (h := zero_le_one (α := ℝ))).comp ((by fun_prop : Continuous fun p : (PU E × I) × I => (p.1.2 : ℝ)).mul hr)

theorem continuous_hA [FiniteDimensional ℝ E] : Continuous fun p : E × I => hA p.1 p.2 := by
  unfold hA
  refine continuous_if_le (f := fun p : E × I => ‖p.1‖) (g := fun _ => (1 : ℝ)) (by fun_prop)
    continuous_const (continuous_mcA.comp continuous_fst).continuousOn ?_ ?_
  · intro p hp
    have hp1 : 1 ≤ ‖p.1‖ := hp
    have hne : p.1 ≠ 0 := norm_ne_zero_iff.1 (by linarith)
    have hm : ContinuousAt (fun q : E × I => max ‖q.1‖ 1) p := by fun_prop
    have hmpos : ∀ q : E × I, 0 < max ‖q.1‖ 1 := fun q => by linarith [one_le_maxA q.1]
    have hr1 : ContinuousAt (fun q : E × I => (max ‖q.1‖ 1) ^ (1 - (q.2 : ℝ))) p :=
      hm.rpow (by fun_prop) (Or.inl (hmpos p).ne')
    have hr2 : ContinuousAt (fun q : E × I => (max ‖q.1‖ 1) ^ (-(q.2 : ℝ))) p :=
      hm.rpow (by fun_prop) (Or.inl (hmpos p).ne')
    have hu : ContinuousAt (fun q : E × I => unitize q.1) p :=
      (continuousAt_unitize hne).comp continuousAt_fst
    refine (continuous_mcU.continuousAt.comp (ContinuousAt.prodMk ?_ ?_)).continuousWithinAt
    · exact (Topology.IsInducing.subtypeVal.continuousAt_iff).2
        (hr1.smul ((continuous_subtype_val.continuousAt).comp hu))
    · exact (continuous_projIcc (h := zero_le_one (α := ℝ))).continuousAt.comp hr2
  · intro p hp
    have h1 : max ‖p.1‖ 1 = 1 := max_eq_right hp.le
    have hn1 : ‖p.1‖ = 1 := hp
    have hne : p.1 ≠ 0 := norm_ne_zero_iff.1 (by rw [hn1]; norm_num)
    have hpos : (posU ((max ‖p.1‖ 1) ^ (1 - (p.2 : ℝ)))
        (Real.rpow_pos_of_pos (by linarith [one_le_maxA p.1]) _) (unitize p.1)) =
          ⟨p.1, fun h => hne h⟩ := by
      apply Subtype.ext
      change (max ‖p.1‖ 1) ^ (1 - (p.2 : ℝ)) • (unitize p.1 : E) = p.1
      rw [h1, Real.one_rpow, one_smul, unitize_of_ne hne, hn1, inv_one, one_smul]
    have hpr : Set.projIcc (0 : ℝ) 1 zero_le_one ((max ‖p.1‖ 1) ^ (-(p.2 : ℝ))) = 1 := by
      rw [h1, Real.one_rpow]; exact Set.projIcc_right _
    change mcA p.1 = mcU _ _
    rw [hpos, hpr, mcU_one]
    rfl


theorem continuous_hRep_inr [FiniteDimensional ℝ E] :
    Continuous fun q : (E ⊕ (PU E × I)) × I => hRep (Sum.inr q.1) q.2 := by
  have e : (fun q : (E ⊕ (PU E × I)) × I => hRep (Sum.inr q.1) q.2) =
      (fun r : (E × I) ⊕ ((PU E × I) × I) => hRep (Sum.inr ((Homeomorph.sumProdDistrib).symm r).1)
        ((Homeomorph.sumProdDistrib).symm r).2) ∘ Homeomorph.sumProdDistrib := by
    funext q; simp
  rw [e]
  refine Continuous.comp ?_ (Homeomorph.continuous _)
  refine continuous_sum_dom.2 ⟨?_, ?_⟩
  · exact continuous_hA
  · exact continuous_hU

theorem continuous_hRep [FiniteDimensional ℝ E] :
    Continuous fun p : (Unit ⊕ E ⊕ (PU E × I)) × I => hRep p.1 p.2 := by
  have e : (fun p : (Unit ⊕ E ⊕ (PU E × I)) × I => hRep p.1 p.2) =
      (fun r : (Unit × I) ⊕ ((E ⊕ (PU E × I)) × I) => hRep ((Homeomorph.sumProdDistrib).symm r).1
        ((Homeomorph.sumProdDistrib).symm r).2) ∘ Homeomorph.sumProdDistrib := by
    funext q; simp
  rw [e]
  refine Continuous.comp ?_ (Homeomorph.continuous _)
  refine continuous_sum_dom.2 ⟨continuous_const, ?_⟩
  exact continuous_hRep_inr

/-- **The homotopy `H : M × I → M`.** -/
def hMC : MC E × I → MC E := fun p =>
  Quot.lift (fun x => hRep x p.2) (fun a b h => by
    cases h with
    | zero x => exact hU_zero x p.2
    | one x => exact hU_one x p.2) p.1

theorem continuous_hMC [FiniteDimensional ℝ E] : Continuous (hMC (E := E)) :=
  (isQuotientMap_mcMk (f := pIncl E)).continuous_lift_prod_left (g := hMC) continuous_hRep

theorem hMC_zero (x : MC E) : hMC (x, 0) = x := by
  induction x using Quot.ind with
  | mk p =>
    rcases p with _ | a | ⟨u, t⟩
    · rfl
    · change hA a 0 = mcA a
      unfold hA
      split_ifs with h
      · rfl
      · have h1 : 1 < ‖a‖ := not_le.1 h
        have hm : max ‖a‖ 1 = ‖a‖ := max_eq_left h1.le
        have hne : a ≠ 0 := norm_ne_zero_iff.1 (by linarith)
        have hp : posU ((max ‖a‖ 1) ^ (1 - ((0 : I) : ℝ)))
            (Real.rpow_pos_of_pos (by linarith [one_le_maxA a]) _) (unitize a) = ⟨a, hne⟩ := by
          apply Subtype.ext
          change (max ‖a‖ 1) ^ (1 - ((0 : I) : ℝ)) • (unitize a : E) = a
          rw [Set.Icc.coe_zero, sub_zero, Real.rpow_one, hm, unitize_of_ne hne, smul_smul,
            mul_inv_cancel₀ (by linarith), one_smul]
        have hq : Set.projIcc (0 : ℝ) 1 zero_le_one ((max ‖a‖ 1) ^ (-((0 : I) : ℝ))) = 1 := by
          rw [Set.Icc.coe_zero, neg_zero, Real.rpow_zero]; exact Set.projIcc_right _
        rw [hp, hq, mcU_one]
        rfl
    · change hU u t 0 = mcU u t
      unfold hU
      congr 1
      · apply Subtype.ext
        change (max ‖(u : E)‖ (t : ℝ)) ^ (-((0 : I) : ℝ)) • (u : E) = u
        rw [Set.Icc.coe_zero, neg_zero, Real.rpow_zero, one_smul]
      · rw [Set.Icc.coe_zero, neg_zero, Real.rpow_zero, mul_one]
        exact Set.projIcc_val zero_le_one t


theorem unitize_smul {c : ℝ} (hc : 0 < c) {x : E} (hx : x ≠ 0) :
    (unitize (c • x) : E) = ‖x‖⁻¹ • x := by
  rw [unitize_of_ne (smul_ne_zero hc.ne' hx), norm_smul, Real.norm_eq_abs, abs_of_pos hc, smul_smul]
  congr 1
  have : ‖x‖ ≠ 0 := norm_ne_zero_iff.2 hx
  field_simp

theorem gFun_eq_gLo {p : SphE E} (h : p.1.2 ≤ 0) : gFun p = gLo p := by
  simp [gFun, h]

theorem gFun_eq_gUp {p : SphE E} (h : 0 < p.1.2) : gFun p = gUp p := by
  simp [gFun, not_le.2 h]

theorem mcU_congr {u v : PU E} (huv : (u : E) = v) {t τ : I} (ht : (t : ℝ) = τ) :
    (mcU u t : MC E) = mcU v τ := by
  rw [Subtype.ext huv, Subtype.ext ht]

theorem hMC_one_A (a : E) : hA a 1 = gFun ⟨stA a, stA_mem a⟩ := by
  set n := ‖a‖
  have hD : 0 < n ^ 2 + 1 := by positivity
  by_cases h : n ≤ 1
  · have hy : (stA a).2 ≤ 0 := by
      simp only [stA]
      exact div_nonpos_of_nonpos_of_nonneg (by nlinarith [norm_nonneg a]) hD.le
    rw [gFun_eq_gLo hy, hA, ite_eq_left h, gLo]
    congr 1
    change a = (1 - (stA a).2)⁻¹ • (stA a).1
    simp only [stA, smul_smul]
    have : (1 - (n ^ 2 - 1) / (n ^ 2 + 1))⁻¹ * (2 / (n ^ 2 + 1)) = 1 := by
      field_simp; ring
    rw [this, one_smul]
  · have h1 : 1 < n := not_le.1 h
    have hne : a ≠ 0 := norm_ne_zero_iff.1 (by linarith)
    have hy : 0 < (stA a).2 := by
      simp only [stA]; exact div_pos (by nlinarith) hD
    rw [gFun_eq_gUp hy, hA, ite_eq_right h, gUp]
    have hm : max ‖a‖ 1 = n := max_eq_left h1.le
    refine mcU_congr ?_ ?_
    · change ((max ‖a‖ 1) ^ (1 - ((1 : I) : ℝ))) • (unitize a : E) = (unitize (stA a).1 : E)
      rw [Set.Icc.coe_one, sub_self, Real.rpow_zero, one_smul, unitize_of_ne hne]
      simp only [stA]
      rw [unitize_smul (by positivity) hne]
    · rw [tPar, Set.coe_projIcc, Set.coe_projIcc, hm, Set.Icc.coe_one, Real.rpow_neg_one]
      congr 2
      simp only [stA]
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity)]
      have hn0 : n ≠ 0 := by linarith
      field_simp
      ring


theorem gFun_north : gFun (⟨((0 : E), 1), by simp⟩ : SphE E) = (mcBase : MC E) := by
  rw [gFun_eq_gUp (by norm_num), gUp]
  have : tPar (⟨((0 : E), 1), by simp⟩ : SphE E) = 0 := by
    rw [tPar]; simp only [norm_zero, zero_div]; exact Set.projIcc_left _
  rw [this, mcU_zero]

theorem hMC_one_U (u : PU E) (t : I) : hU u t 1 = gFun ⟨stU u t, stU_mem u t⟩ := by
  set n := ‖(u : E)‖ with hn_def
  have hn : 0 < n := norm_pos_iff.2 u.2
  have hD : 0 < n ^ 2 + (t : ℝ) ^ 2 := den_pos u t
  have ht0 : 0 ≤ (t : ℝ) := t.2.1
  by_cases h : n ≤ (t : ℝ)
  · have htpos : 0 < (t : ℝ) := lt_of_lt_of_le hn h
    have hy : (stU u t).2 ≤ 0 := by
      simp only [stU]
      exact div_nonpos_of_nonpos_of_nonneg (by nlinarith) hD.le
    have hm : max n (t : ℝ) = t := max_eq_right h
    rw [gFun_eq_gLo hy, gLo, hU]
    have hpr : Set.projIcc (0 : ℝ) 1 zero_le_one ((t : ℝ) * (max n (t : ℝ)) ^ (-((1 : I) : ℝ))) = 1 := by
      rw [hm, Set.Icc.coe_one, Real.rpow_neg_one, mul_inv_cancel₀ htpos.ne']
      exact Set.projIcc_right _
    rw [hpr, mcU_one]
    congr 1
    change (max n (t : ℝ)) ^ (-((1 : I) : ℝ)) • (u : E) = (1 - (stU u t).2)⁻¹ • (stU u t).1
    simp only [stU, smul_smul]
    rw [hm, Set.Icc.coe_one, Real.rpow_neg_one]
    congr 1
    field_simp
    ring
  · have h' : (t : ℝ) < n := not_le.1 h
    have hy : 0 < (stU u t).2 := by
      simp only [stU]; exact div_pos (by nlinarith) hD
    have hm : max n (t : ℝ) = n := max_eq_left h'.le
    rw [gFun_eq_gUp hy, gUp, hU]
    rcases eq_or_lt_of_le ht0 with ht | ht
    · -- t = 0: both sides are the tip
      have htz : t = 0 := Subtype.ext ht.symm
      subst htz
      have h1 : Set.projIcc (0 : ℝ) 1 zero_le_one (((0 : I) : ℝ) * (max n ((0 : I) : ℝ)) ^ (-((1 : I) : ℝ))) = 0 := by
        rw [Set.Icc.coe_zero, zero_mul]; exact Set.projIcc_left _
      have h2 : tPar (⟨stU u ((0 : I) : ℝ), stU_mem u ((0 : I) : ℝ)⟩ : SphE E) = 0 := by
        rw [tPar]
        have : (stU u ((0 : I) : ℝ)).1 = 0 := by simp [stU]
        change Set.projIcc (0 : ℝ) 1 zero_le_one (‖(stU u ((0 : I) : ℝ)).1‖ / (1 + _)) = 0
        rw [this, norm_zero, zero_div]; exact Set.projIcc_left _
      rw [h1, h2, mcU_zero, mcU_zero]
    · refine mcU_congr ?_ ?_
      · change (max n (t : ℝ)) ^ (-((1 : I) : ℝ)) • (u : E) = (unitize (stU u t).1 : E)
        simp only [stU]
        rw [unitize_smul (by positivity) u.2, hm, Set.Icc.coe_one, Real.rpow_neg_one]
      · rw [tPar, Set.coe_projIcc, Set.coe_projIcc, hm, Set.Icc.coe_one, Real.rpow_neg_one]
        congr 2
        simp only [stU]
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity), ← hn_def]
        field_simp
        ring

/-- **The homotopy ends at `g ∘ φ`.** -/
theorem hMC_one (x : MC E) : hMC (x, 1) = gFun (phiMC x) := by
  induction x using Quot.ind with
  | mk p =>
    rcases p with _ | a | ⟨u, t⟩
    · exact gFun_north.symm
    · exact hMC_one_A a
    · exact hMC_one_U u t


/-! ### The homotopy equivalence -/

/-- The homotopy `id ≃ g ∘ φ`. -/
def mcHomotopy [FiniteDimensional ℝ E] :
    ContinuousMap.Homotopy (ContinuousMap.id (MC E)) ((⟨gFun, continuous_gFun⟩ : C(SphE E, MC E)).comp phiMC) where
  toFun p := hMC (p.2, p.1)
  continuous_toFun := continuous_hMC.comp (continuous_snd.prodMk continuous_fst)
  map_zero_left x := hMC_zero x
  map_one_left x := hMC_one x

/-- **`M(E ∖ 0 ↪ E) ≃ₕ S(E ⊕ ℝ)`.** -/
def mcSphereHE [FiniteDimensional ℝ E] : ContinuousMap.HomotopyEquiv (MC E) (SphE E) where
  toFun := phiMC
  invFun := ⟨gFun, continuous_gFun⟩
  left_inv := ⟨mcHomotopy.symm⟩
  right_inv := by
    have : (phiMC.comp (⟨gFun, continuous_gFun⟩ : C(SphE E, MC E))) = ContinuousMap.id _ :=
      ContinuousMap.ext phiMC_gFun
    rw [this]

omit [Nontrivial E] in
theorem toLp_mem_sphere (p : SphE E) : WithLp.toLp 2 p.1 ∈ Metric.sphere (0 : WithLp 2 (E × ℝ)) 1 := by
  rw [mem_sphere_iff_norm, sub_zero]
  have h2 : ‖WithLp.toLp 2 p.1‖ ^ 2 = 1 := by
    rw [WithLp.prod_norm_sq_eq_of_L2]; simpa [Real.norm_eq_abs, sq_abs] using p.2
  have := norm_nonneg (WithLp.toLp 2 p.1)
  nlinarith

omit [Nontrivial E] in
theorem ofLp_mem_sphE (q : Metric.sphere (0 : WithLp 2 (E × ℝ)) 1) :
    ‖(WithLp.ofLp q.1).1‖ ^ 2 + (WithLp.ofLp q.1).2 ^ 2 = 1 := by
  have h : ‖q.1‖ = 1 := by simpa using q.2
  have h2 := WithLp.prod_norm_sq_eq_of_L2 q.1
  rw [h] at h2
  simpa [Real.norm_eq_abs, sq_abs] using h2.symm

omit [Nontrivial E] in
/-- `S(E ⊕ ℝ)` as the unit sphere of the inner product space `WithLp 2 (E × ℝ)`. -/
def sphLpHomeo : SphE E ≃ₜ Metric.sphere (0 : WithLp 2 (E × ℝ)) 1 where
  toFun p := ⟨WithLp.toLp 2 p.1, toLp_mem_sphere p⟩
  invFun q := ⟨WithLp.ofLp q.1, ofLp_mem_sphE q⟩
  left_inv p := rfl
  right_inv q := rfl
  continuous_toFun := ((WithLp.prod_continuous_toLp 2 E ℝ).comp continuous_subtype_val).subtype_mk _
  continuous_invFun := ((WithLp.prod_continuous_ofLp 2 E ℝ).comp continuous_subtype_val).subtype_mk _

end StableAdams.ConnectiveComplexKTheory.SphereZigzagCoordinates
