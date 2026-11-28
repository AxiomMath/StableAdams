module

public import StableAdams.Analysis.Complex.Polydisc.CauchyIntegral
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Tactic.Lemma
import StableAdams.Analysis.Complex.RemovableFiniteSet

@[expose] public section

/-!
# The Riemann extension theorem across a hypersurface (bounded case)

Let `Z ⊆ ℂⁿ⁺¹` be closed with finite slices along every coordinate axis: for every `w` and `j`,
`{t | update w j t ∈ Z}` is finite. This holds for the zero set of a nonzero polynomial of positive
degree in each variable separately, e.g. after a generic linear change of coordinates. Let `f` be
continuous and separately holomorphic on `U ∖ Z` (`U` open) and locally bounded near every point
of `U`. Then (`riemann_extension`) some `F`, continuous and separately holomorphic on `U`, agrees
with `f` on `U ∖ Z`.

* `nhdsWithin_diff_neBot`: every point of `U` is a limit of points of `U ∖ Z`.
* `sepHolOn_of_eq_off`: a continuous function agreeing off `Z` with a separately holomorphic one is
  separately holomorphic. On each axis line the exceptional set is finite, and one-variable
  removability (`hasFPowerSeriesOnBall_of_differentiable_off_countable`) applies.
* `exists_local_extension`: near each point, the extension is the Cauchy integral in the `0`-th
  variable over a circle missing `Z` (`cauchy_off_finite`).
-/

noncomputable section

open Complex Set Function Filter Topology Metric
open scoped Real NNReal

namespace StableAdams.EtaleHomotopyType

namespace SCV

variable {n : ℕ}

/-- **Points of `U` are limits of points off `Z`.** -/
theorem nhdsWithin_diff_neBot {U Z : Set (Fin (n + 1) → ℂ)} (hU : IsOpen U)
    (hsl : ∀ (w : Fin (n + 1) → ℂ) (j : Fin (n + 1)), {t : ℂ | update w j t ∈ Z}.Finite)
    {z : Fin (n + 1) → ℂ} (hz : z ∈ U) : (𝓝[U \ Z] z).NeBot := by
  have hφ : Continuous fun t : ℂ => update z 0 t := by fun_prop
  have hφz : update z 0 (z 0) = z := update_eq_self _ _
  have hT : Tendsto (fun t : ℂ => update z 0 t) (𝓝[≠] (z 0)) (𝓝[U \ Z] z) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have := hφ.continuousAt (x := z 0)
      rw [ContinuousAt, hφz] at this
      exact this.mono_left nhdsWithin_le_nhds
    · have hU' : U ∈ 𝓝 (update z 0 (z 0)) := by rw [hφz]; exact hU.mem_nhds hz
      have h1 : ∀ᶠ t in 𝓝 (z 0), update z 0 t ∈ U := hφ.continuousAt.preimage_mem_nhds hU'
      have h2 : ∀ᶠ t in 𝓝 (z 0), t ∉ {t | update z 0 t ∈ Z} \ {z 0} :=
        ((hsl z 0).sdiff (t := {z 0})).isClosed.isOpen_compl.mem_nhds (by simp)
      filter_upwards [nhdsWithin_le_nhds h1, nhdsWithin_le_nhds h2, self_mem_nhdsWithin]
        with t ht1 ht2 ht3
      exact ⟨ht1, fun hZt => ht2 ⟨hZt, ht3⟩⟩
  exact hT.neBot

/-- **Continuous functions agreeing off `Z` with separately holomorphic ones are separately
holomorphic.** -/
theorem sepHolOn_of_eq_off {U Z Ω : Set (Fin (n + 1) → ℂ)} (hΩ : IsOpen Ω) (hΩU : Ω ⊆ U)
    (hZ : IsClosed Z)
    (hsl : ∀ (w : Fin (n + 1) → ℂ) (j : Fin (n + 1)), {t : ℂ | update w j t ∈ Z}.Finite)
    {f G : (Fin (n + 1) → ℂ) → ℂ} (hs : SepHolOn f (U \ Z)) (hG : ContinuousOn G Ω)
    (hGf : EqOn G f (Ω \ Z)) : SepHolOn G Ω := by
  intro z hz j
  set ψ : ℂ → ℂ := fun t => G (update z j t)
  have hcont : Continuous fun t : ℂ => update z j t := by fun_prop
  have hpre : IsOpen {t : ℂ | update z j t ∈ Ω} := hΩ.preimage hcont
  have hzj : z j ∈ {t : ℂ | update z j t ∈ Ω} := by simp [hz]
  obtain ⟨ε, hε, hεsub⟩ := Metric.isOpen_iff.1 hpre _ hzj
  set R : ℝ≥0 := ⟨ε / 2, by positivity⟩
  have hR : (0 : ℝ≥0) < R := by
    change (0 : ℝ) < ε / 2; positivity
  have hcb : closedBall (z j) R ⊆ {t : ℂ | update z j t ∈ Ω} := fun t ht =>
    hεsub (lt_of_le_of_lt (mem_closedBall.1 ht) (by change ε / 2 < ε; linarith))
  have hψc : ContinuousOn ψ (closedBall (z j) R) :=
    hG.comp hcont.continuousOn fun t ht => hcb ht
  have hψd : ∀ t ∈ ball (z j) R \ {t : ℂ | update z j t ∈ Z}, DifferentiableAt ℂ ψ t := by
    rintro t ⟨ht, htZ⟩
    have hmem : update z j t ∈ Ω \ Z := ⟨hcb (ball_subset_closedBall ht), htZ⟩
    have hopen : IsOpen (Ω \ Z) := hΩ.sdiff hZ
    have hev : ψ =ᶠ[𝓝 t] fun u => f (update z j u) := by
      filter_upwards [hcont.continuousAt.preimage_mem_nhds (hopen.mem_nhds hmem)] with u hu
      exact hGf hu
    have hfd := hs (update z j t) ⟨hΩU hmem.1, hmem.2⟩ j
    simp only [update_idem, update_self] at hfd
    exact hfd.congr_of_eventuallyEq hev
  have hps := hasFPowerSeriesOnBall_of_differentiable_off_countable (hsl z j).countable hψc hψd hR
  have := hps.analyticAt.differentiableAt
  simpa [ψ] using this

/-- A radius avoiding finitely many values. -/
lemma exists_radius_avoid {D : Set ℝ} (hD : D.Finite) {ε : ℝ} (hε : 0 < ε) :
    ∃ r, 0 < r ∧ r < ε ∧ r ∉ D := by
  have hinf : (Ioo 0 ε).Infinite := Ioo_infinite hε
  obtain ⟨r, hr, hrD⟩ := (hinf.sdiff hD).nonempty
  exact ⟨r, hr.1, hr.2, hrD⟩

/-- **Local extension by a Cauchy integral in the `0`-th variable.** -/
theorem exists_local_extension {U Z : Set (Fin (n + 1) → ℂ)} (hU : IsOpen U) (hZ : IsClosed Z)
    (hsl : ∀ (w : Fin (n + 1) → ℂ) (j : Fin (n + 1)), {t : ℂ | update w j t ∈ Z}.Finite)
    {f : (Fin (n + 1) → ℂ) → ℂ} (hc : ContinuousOn f (U \ Z)) (hs : SepHolOn f (U \ Z))
    (hb : ∀ p ∈ U, ∃ V ∈ 𝓝 p, BddAbove ((norm ∘ f) '' (V \ Z))) {p : Fin (n + 1) → ℂ}
    (hp : p ∈ U) :
    ∃ Ω : Set (Fin (n + 1) → ℂ), IsOpen Ω ∧ p ∈ Ω ∧ Ω ⊆ U ∧
      ∃ G : (Fin (n + 1) → ℂ) → ℂ, ContinuousOn G Ω ∧ EqOn G f (Ω \ Z) := by
  classical
  obtain ⟨V, hV, C, hC⟩ := hb p hp
  set O := U ∩ interior V
  have hO : IsOpen O := hU.inter isOpen_interior
  have hpO : p ∈ O := ⟨hp, mem_interior_iff_mem_nhds.2 hV⟩
  have hφ : ∀ q : Fin (n + 1) → ℂ, Continuous fun t : ℂ => update q 0 t := fun q => by fun_prop
  have hupd : Continuous fun x : (Fin (n + 1) → ℂ) × ℂ => update x.1 0 x.2 := by fun_prop
  -- the radius
  obtain ⟨ε, hε, hεsub⟩ := Metric.isOpen_iff.1 (hO.preimage (hφ p)) (p 0) (by simp [hpO])
  obtain ⟨r, hr, hrε, hrD⟩ := exists_radius_avoid ((hsl p 0).image fun t => ‖t - p 0‖) hε
  have hcbO : ∀ ζ ∈ closedBall (p 0) r, update p 0 ζ ∈ O := fun ζ hζ =>
    hεsub (lt_of_le_of_lt (mem_closedBall.1 hζ) hrε)
  have hsphZ : ∀ ζ ∈ sphere (p 0) r, update p 0 ζ ∉ Z := by
    intro ζ hζ hZζ
    apply hrD
    refine ⟨ζ, hZζ, ?_⟩
    simpa [dist_eq_norm] using hζ
  -- the neighbourhood conditions
  have ha : ∀ᶠ q in 𝓝 p, ∀ ζ ∈ closedBall (p 0) r, update q 0 ζ ∈ O :=
    (isCompact_closedBall _ _).eventually_forall_of_forall_eventually fun ζ hζ =>
      (hupd.continuousAt (x := (p, ζ))).preimage_mem_nhds (hO.mem_nhds (hcbO ζ hζ))
  have hbZ : ∀ᶠ q in 𝓝 p, ∀ ζ ∈ sphere (p 0) r, update q 0 ζ ∉ Z :=
    (isCompact_sphere _ _).eventually_forall_of_forall_eventually fun ζ hζ =>
      (hupd.continuousAt (x := (p, ζ))).preimage_mem_nhds (hZ.isOpen_compl.mem_nhds (hsphZ ζ hζ))
  have hcq : ∀ᶠ q in 𝓝 p, ‖q 0 - p 0‖ < r := by
    have : Continuous fun q : Fin (n + 1) → ℂ => ‖q 0 - p 0‖ := by fun_prop
    exact this.continuousAt.eventually_lt continuousAt_const (by simpa using hr)
  set P : Set (Fin (n + 1) → ℂ) := {q | (∀ ζ ∈ closedBall (p 0) r, update q 0 ζ ∈ O) ∧
    (∀ ζ ∈ sphere (p 0) r, update q 0 ζ ∉ Z) ∧ ‖q 0 - p 0‖ < r}
  have hPn : P ∈ 𝓝 p := (ha.and (hbZ.and hcq)).mono fun q h => h
  set Ω := interior P
  have hΩP : Ω ⊆ P := interior_subset
  have hqO : ∀ q ∈ Ω, q ∈ O := fun q hq => by
    have h := (hΩP hq).1 (q 0) (by
      rw [mem_closedBall, dist_eq_norm]; exact (hΩP hq).2.2.le)
    rwa [update_eq_self] at h
  refine ⟨Ω, isOpen_interior, mem_interior_iff_mem_nhds.2 hPn, fun q hq => (hqO q hq).1,
    fun q => (2 * π * I : ℂ)⁻¹ • ∮ ζ in C(p 0, r), (ζ - q 0)⁻¹ • f (update q 0 ζ), ?_, ?_⟩
  · -- continuity of the parametric integral
    rw [continuousOn_iff_continuous_domRestrict]
    have hsph : ∀ θ : ℝ, circleMap (p 0) r θ ∈ sphere (p 0) r :=
      fun θ => circleMap_mem_sphere _ hr.le θ
    have hder : Continuous fun θ : ℝ => deriv (circleMap (p 0) r) θ := by
      simp_rw [deriv_circleMap]; exact (continuous_circleMap 0 r).mul continuous_const
    have h1 : Continuous fun x : Ω × ℝ => (circleMap (p 0) r x.2 - (x.1 : Fin (n + 1) → ℂ) 0)⁻¹ := by
      have hcm : Continuous fun x : Ω × ℝ => circleMap (p 0) r x.2 :=
        (continuous_circleMap _ _).comp continuous_snd
      have hq0 : Continuous fun x : Ω × ℝ => (x.1 : Fin (n + 1) → ℂ) 0 :=
        (continuous_apply 0).comp (continuous_subtype_val.comp continuous_fst)
      refine Continuous.inv₀ (hcm.sub hq0) fun x h0 => ?_
      have h1 : ‖circleMap (p 0) r x.2 - p 0‖ = r := by
        simpa [dist_eq_norm] using hsph x.2
      rw [sub_eq_zero.1 h0] at h1
      exact (hΩP x.1.2).2.2.ne h1
    have h2 : Continuous fun x : Ω × ℝ =>
        f (update (x.1 : Fin (n + 1) → ℂ) 0 (circleMap (p 0) r x.2)) :=
      hc.comp_continuous (Continuous.update (continuous_subtype_val.comp continuous_fst) 0
        ((continuous_circleMap _ _).comp continuous_snd)) fun x => ⟨((hΩP x.1.2).1 _
        (sphere_subset_closedBall (hsph x.2))).1, (hΩP x.1.2).2.1 _ (hsph x.2)⟩
    have hint : Continuous (uncurry fun (q : Ω) (θ : ℝ) => deriv (circleMap (p 0) r) θ *
        ((circleMap (p 0) r θ - (q : Fin (n + 1) → ℂ) 0)⁻¹ *
          f (update (q : Fin (n + 1) → ℂ) 0 (circleMap (p 0) r θ)))) :=
      (hder.comp continuous_snd).mul (h1.mul h2)
    have := (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (μ := MeasureTheory.volume) hint 0
      (2 * π)).const_smul (2 * π * I : ℂ)⁻¹
    exact this
  · -- agreement off `Z`
    intro q ⟨hq, hqZ⟩
    have hPq := hΩP hq
    set s : Set ℂ := {t | update q 0 t ∈ O}
    have hs' : IsOpen s := hO.preimage (hφ q)
    set S : Finset ℂ := (hsl q 0).toFinset.filter (· ∈ s)
    have hsS : s \ ↑S = s \ {t | update q 0 t ∈ Z} := by
      ext t
      simp only [S, Set.mem_sdiff, Finset.coe_filter, Set.Finite.mem_toFinset, mem_ofPred_eq, s]
      tauto
    have hd : DifferentiableOn ℂ (fun t => f (update q 0 t)) (s \ ↑S) := by
      rw [hsS]
      rintro t ⟨ht, htZ⟩
      have hfd := hs (update q 0 t) ⟨ht.1, htZ⟩ 0
      simp only [update_idem, update_self] at hfd
      exact hfd.differentiableWithinAt
    have hbd : ∀ c ∈ S, ∃ V' ∈ 𝓝 c,
        BddAbove ((norm ∘ fun t => f (update q 0 t)) '' (V' \ ↑S)) := by
      intro c hcS
      have hcs : c ∈ s := (Finset.mem_filter.1 hcS).2
      refine ⟨s, hs'.mem_nhds hcs, C, ?_⟩
      rintro _ ⟨t, ht, rfl⟩
      rw [hsS] at ht
      exact hC ⟨update q 0 t, ⟨interior_subset ht.1.2, ht.2⟩, rfl⟩
    have hcbs : closedBall (p 0) r ⊆ s := fun ζ hζ => hPq.1 ζ hζ
    have hsph : ∀ z ∈ sphere (p 0) r, z ∉ S := fun z hz hzS =>
      hPq.2.1 z hz (((hsl q 0).mem_toFinset).1 (Finset.mem_filter.1 hzS).1)
    have hw : q 0 ∈ ball (p 0) r := by rw [mem_ball, dist_eq_norm]; exact hPq.2.2
    have hwS : q 0 ∉ S := fun h => hqZ (by
      have := ((hsl q 0).mem_toFinset).1 (Finset.mem_filter.1 h).1
      simpa [update_eq_self] using this)
    have := cauchy_off_finite S hs' hd hbd hr hcbs hsph hw hwS
    simp only [update_eq_self] at this
    exact this

/-- **The Riemann extension theorem** (bounded case, coordinate-finite exceptional set). -/
theorem riemann_extension {U Z : Set (Fin (n + 1) → ℂ)} (hU : IsOpen U) (hZ : IsClosed Z)
    (hsl : ∀ (w : Fin (n + 1) → ℂ) (j : Fin (n + 1)), {t : ℂ | update w j t ∈ Z}.Finite)
    {f : (Fin (n + 1) → ℂ) → ℂ} (hc : ContinuousOn f (U \ Z)) (hs : SepHolOn f (U \ Z))
    (hb : ∀ p ∈ U, ∃ V ∈ 𝓝 p, BddAbove ((norm ∘ f) '' (V \ Z))) :
    ∃ F : (Fin (n + 1) → ℂ) → ℂ, ContinuousOn F U ∧ SepHolOn F U ∧ EqOn F f (U \ Z) := by
  set F : (Fin (n + 1) → ℂ) → ℂ := fun z => limUnder (𝓝[U \ Z] z) f
  have hloc : ∀ p ∈ U, ∃ Ω : Set (Fin (n + 1) → ℂ), IsOpen Ω ∧ p ∈ Ω ∧ Ω ⊆ U ∧
      ∃ G : (Fin (n + 1) → ℂ) → ℂ, ContinuousOn G Ω ∧ EqOn G f (Ω \ Z) ∧ EqOn F G Ω := by
    intro p hp
    obtain ⟨Ω, hΩ, hpΩ, hΩU, G, hG, hGf⟩ := exists_local_extension hU hZ hsl hc hs hb hp
    refine ⟨Ω, hΩ, hpΩ, hΩU, G, hG, hGf, fun z hz => ?_⟩
    have := nhdsWithin_diff_neBot hU hsl (hΩU hz)
    have hGz : Tendsto G (𝓝 z) (𝓝 (G z)) := (hG z hz).continuousAt (hΩ.mem_nhds hz)
    have hev : G =ᶠ[𝓝[U \ Z] z] f := by
      filter_upwards [nhdsWithin_le_nhds (hΩ.mem_nhds hz), self_mem_nhdsWithin] with w hw hwUZ
      exact hGf ⟨hw, hwUZ.2⟩
    exact ((hGz.mono_left nhdsWithin_le_nhds).congr' hev).limUnder_eq
  refine ⟨F, fun p hp => ?_, fun z hz j => ?_, fun z hz => ?_⟩
  · obtain ⟨Ω, hΩ, hpΩ, -, G, hG, -, hFG⟩ := hloc p hp
    have hev : F =ᶠ[𝓝 p] G := Filter.eventually_of_mem (hΩ.mem_nhds hpΩ) hFG
    exact (((hG p hpΩ).continuousAt (hΩ.mem_nhds hpΩ)).congr hev.symm).continuousWithinAt
  · obtain ⟨Ω, hΩ, hzΩ, hΩU, G, hG, hGf, hFG⟩ := hloc z hz
    have hGs := sepHolOn_of_eq_off hΩ hΩU hZ hsl hs hG hGf z hzΩ j
    have hcont : Continuous fun t : ℂ => update z j t := by fun_prop
    have hev : (fun t => F (update z j t)) =ᶠ[𝓝 (z j)] fun t => G (update z j t) := by
      have : Ω ∈ 𝓝 (update z j (z j)) := by rw [update_eq_self]; exact hΩ.mem_nhds hzΩ
      filter_upwards [hcont.continuousAt.preimage_mem_nhds this] with t ht using hFG ht
    exact hGs.congr_of_eventuallyEq hev
  · obtain ⟨Ω, hΩ, hzΩ, -, G, -, hGf, hFG⟩ := hloc z hz.1
    rw [hFG hzΩ, hGf ⟨hzΩ, hz.2⟩]

end SCV

end StableAdams.EtaleHomotopyType
