module

public import StableAdams.Topology.Homotopy.Telescope.Collapse
public import StableAdams.Topology.Compactness.CompactlyGenerated.KProductCoherence
import Mathlib.Tactic.TypeStar
import StableAdams.Topology.Compactness.CompactlyGenerated.KProductQuotientMap

@[expose] public section

/-!
# Closed HEP inclusions, regular NDR data and cylinder retractions

A closed inclusion `A ⊂ X` has the homotopy extension property iff it admits regular NDR data
`(u, h)`: `u : X → I` with `u⁻¹(0) = A`, `h : X × I → X` with `h(x, 0) = x`, `h(a, t) = a`, and
`h(x, t) ∈ A` whenever `u x < 1` and `t ≥ u x`. Products `A × B ⊂ X × Y` and unions
`A × Y ∪ X × B ⊂ X × Y` of such pairs are again closed HEP inclusions, both for the ordinary
product topology and after `k`-ification (`kProd`).
-/

open unitInterval Topology Set Filter StableAdams.ArithmeticFractureSquare.PathModels StableAdams.ArithmeticFractureSquare.CompactTest

noncomputable section

universe u v w x

namespace StableAdams.ArithmeticFractureSquare.NDR

open StableAdams.ArithmeticFractureSquare.Telescope (HasHEP projI_of_one_le projI_of_nonpos)

/-- The inclusion of a subset as a continuous map. -/
def incl {X : Type*} [TopologicalSpace X] (A : Set X) : C(A, X) :=
  ⟨Subtype.val, continuous_subtype_val⟩

/-- A closed inclusion with the homotopy extension property for targets in universe `w`. -/
def IsClosedHEP.{w'} {X : Type*} [TopologicalSpace X] (A : Set X) : Prop :=
  IsClosed A ∧ HasHEP.{w'} (incl A)

/-- Regular NDR data for `A ⊂ X`. -/
structure NDRPair {X : Type*} [TopologicalSpace X] (A : Set X) where
  /-- The zero-set function. -/
  u : C(X, I)
  /-- The deformation. -/
  h : C(X × I, X)
  preimage_zero : u ⁻¹' {0} = A
  h_zero : ∀ x, h (x, 0) = x
  h_fix : ∀ a ∈ A, ∀ t, h (a, t) = a
  h_mem : ∀ x t, u x < 1 → u x ≤ t → h (x, t) ∈ A

/-! ### Interval arithmetic helpers -/

theorem projI_zero : projI 0 = 0 := projI_eq (t := 0) (by simp)

theorem projI_coe (t : I) : projI t = t := projI_eq rfl

theorem le_projI {a : I} {z : ℝ} (h : (a : ℝ) ≤ z) : a ≤ projI z := by
  have := Set.monotone_projIcc (zero_le_one' ℝ) h
  rwa [show Set.projIcc 0 1 zero_le_one (a : ℝ) = a from Set.projIcc_val _ a] at this

theorem le_projI_div {a b : I} (h : a ≤ b) : a ≤ projI (b / a) := by
  rcases eq_or_lt_of_le a.2.1 with h0 | h0
  · have : a = 0 := Subtype.ext h0.symm
    subst this; exact unitInterval.nonneg _
  · rw [projI_of_one_le ((one_le_div h0).2 h)]; exact unitInterval.le_one _

/-! ### The compact-time tube argument -/

/-- If `F (p₀, ·)` is constant then `w ↦ F (g w, k w)` is continuous at `w₀` for any `k`. -/
theorem continuousAt_of_const_slice {P Z W : Type*} [TopologicalSpace P] [TopologicalSpace Z]
    [TopologicalSpace W] (F : C(P × I, Z)) {p₀ : P} (hF : ∀ s, F (p₀, s) = F (p₀, 0))
    (g : W → P) (k : W → I) {w₀ : W} (hg : ContinuousAt g w₀) (hg₀ : g w₀ = p₀) :
    ContinuousAt (fun w => F (g w, k w)) w₀ := by
  rw [ContinuousAt, tendsto_nhds]
  intro U hU hmem
  have key : ∀ᶠ q in 𝓝 p₀, ∀ s ∈ (univ : Set I), F (q, s) ∈ U := by
    refine isCompact_univ.eventually_forall_of_forall_eventually fun s _ => ?_
    have hs : F (p₀, s) ∈ U := by
      rw [hF s, ← hF (k w₀)]; simpa only [hg₀] using hmem
    exact F.continuous.continuousAt.preimage_mem_nhds (hU.mem_nhds hs)
  rw [← hg₀] at key
  exact (hg.eventually key).mono fun w hw => hw (k w) trivial

/-- Rescaled time `F (g w, projI (n w / u (g w)))` is continuous when `F` is stationary over the
zero set of `u`. -/
theorem continuous_rescale {P Z W : Type*} [TopologicalSpace P] [TopologicalSpace Z]
    [TopologicalSpace W] (F : C(P × I, Z)) (u : C(P, I))
    (hF : ∀ p, u p = 0 → ∀ s, F (p, s) = F (p, 0)) {g : W → P} {n : W → ℝ} (hg : Continuous g)
    (hn : Continuous n) : Continuous fun w => F (g w, projI (n w / u (g w))) := by
  refine continuous_iff_continuousAt.2 fun w₀ => ?_
  by_cases h0 : u (g w₀) = 0
  · exact continuousAt_of_const_slice F (hF _ h0) g _ hg.continuousAt rfl
  · have hne : ((u (g w₀) : I) : ℝ) ≠ 0 := fun h => h0 (Subtype.ext h)
    have hd : ContinuousAt (fun w => n w / (u (g w) : ℝ)) w₀ :=
      hn.continuousAt.div (by fun_prop) hne
    exact F.continuous.continuousAt.comp
      (hg.continuousAt.prodMk (continuous_projI.continuousAt.comp hd))

/-! ### Cylinder retractions give HEP -/

/-- The bottom-plus-sides subspace `X × {0} ∪ A × I` of the cylinder. -/
def cylBase {X : Type*} (A : Set X) : Set (X × I) := {p | p.2 = 0} ∪ A ×ˢ univ

/-- A retraction of the cylinder onto `X × {0} ∪ A × I` gives the HEP, for closed `A`. -/
theorem hasHEP_of_retraction {X : Type*} [TopologicalSpace X] {A : Set X} (hA : IsClosed A)
    (R : C(X × I, X × I)) (hR : ∀ p, R p ∈ cylBase A) (hRfix : ∀ p ∈ cylBase A, R p = p) :
    HasHEP.{w} (incl A) := by
  intro Z _ g H hH
  classical
  let Φ : X × I → Z := fun p => if hp : p.1 ∈ A then H (⟨p.1, hp⟩, p.2) else g p.1
  have hΦ0 : ContinuousOn Φ {p | p.2 = 0} := by
    refine (g.continuous.comp continuous_fst).continuousOn.congr fun p hp => ?_
    obtain ⟨x, t⟩ := p
    simp only [mem_ofPred_eq] at hp
    subst hp
    simp only [Φ, Function.comp_apply]
    split_ifs with hx
    · exact hH ⟨x, hx⟩
    · rfl
  have hΦ1 : ContinuousOn Φ (A ×ˢ univ) := by
    rw [continuousOn_iff_continuous_domRestrict]
    have hc : Continuous fun q : ↥(A ×ˢ (univ : Set I)) =>
        H (⟨q.1.1, q.2.1⟩, q.1.2) := by fun_prop
    refine hc.congr fun q => ?_
    simp only [domRestrict_apply, Φ, dite_eq_left q.2.1]
  have hΦ : ContinuousOn Φ (cylBase A) :=
    hΦ0.union_of_isClosed hΦ1 (isClosed_eq continuous_snd continuous_const)
      (hA.prod isClosed_univ)
  refine ⟨⟨Φ ∘ R, hΦ.comp_continuous R.continuous hR⟩, fun x => ?_, fun a t => ?_⟩
  · simp only [ContinuousMap.coe_mk, Function.comp_apply]
    rw [hRfix (x, 0) (Or.inl rfl)]
    simp only [Φ]
    split_ifs with hx
    · exact hH ⟨x, hx⟩
    · rfl
  · change Φ (R (a.1, t)) = _
    rw [hRfix (a.1, t) (Or.inr ⟨a.2, trivial⟩)]
    simp only [Φ, dite_eq_left a.2]

/-! ### NDR data give closed HEP -/

namespace NDRPair

variable {X : Type*} [TopologicalSpace X] {A : Set X} (D : NDRPair A)

theorem u_eq_zero_iff (x : X) : D.u x = 0 ↔ x ∈ A := by
  have h := D.preimage_zero
  constructor
  · intro h0; rw [← h]; exact h0
  · intro hx; rw [← h] at hx; exact hx

theorem isClosed (D : NDRPair A) : IsClosed A := by
  rw [← D.preimage_zero]; exact isClosed_singleton.preimage D.u.continuous

theorem h_stationary (p : X) (hp : D.u p = 0) (s : I) : D.h (p, s) = D.h (p, 0) := by
  rw [D.h_fix p ((D.u_eq_zero_iff p).1 hp), D.h_fix p ((D.u_eq_zero_iff p).1 hp)]

/-- The cylinder retraction `(x, t) ↦ (h (x, min 1 (t / u x)), max 0 (t - u x))`. -/
def retraction : C(X × I, X × I) :=
  ⟨fun p => (D.h (p.1, projI (p.2 / D.u p.1)), projI (p.2 - D.u p.1)),
    (continuous_rescale D.h D.u D.h_stationary (g := Prod.fst)
      (n := fun p : X × I => (p.2 : ℝ)) continuous_fst (by fun_prop)).prodMk (by fun_prop)⟩

theorem retraction_mem (D : NDRPair A) (p : X × I) : D.retraction p ∈ cylBase A := by
  obtain ⟨x, t⟩ := p
  by_cases ht : (t : ℝ) ≤ D.u x
  · exact Or.inl (projI_of_nonpos (by linarith))
  · refine Or.inr ⟨D.h_mem x _ ?_ (le_projI_div (le_of_lt (not_le.1 ht))), trivial⟩
    exact lt_of_lt_of_le (not_le.1 ht) t.2.2

theorem retraction_fix (D : NDRPair A) (p : X × I) (hp : p ∈ cylBase A) : D.retraction p = p := by
  obtain ⟨x, t⟩ := p
  rcases hp with hp | ⟨hx, -⟩
  · simp only [mem_ofPred_eq] at hp
    subst hp
    change (D.h (x, projI (((0 : I) : ℝ) / D.u x)), projI (((0 : I) : ℝ) - D.u x)) = (x, 0)
    simp only [Icc.coe_zero, zero_div, projI_zero, D.h_zero, Prod.mk.injEq, true_and]
    exact projI_of_nonpos (by linarith [(D.u x).2.1])
  · have hu : D.u x = 0 := (D.u_eq_zero_iff x).2 hx
    change (D.h (x, projI ((t : ℝ) / D.u x)), projI ((t : ℝ) - D.u x)) = (x, t)
    simp only [hu, Icc.coe_zero, div_zero, projI_zero, D.h_zero, sub_zero, projI_coe]

/-- NDR data give a closed HEP inclusion, for targets in every universe. -/
theorem isClosedHEP (D : NDRPair A) : IsClosedHEP.{w} A :=
  ⟨D.isClosed, hasHEP_of_retraction D.isClosed D.retraction D.retraction_mem D.retraction_fix⟩

end NDRPair

/-- Converse direction of `closed-hep-regular-ndr-data`. -/
theorem closed_hep_of_ndr {X : Type*} [TopologicalSpace X] {A : Set X} (D : NDRPair A) :
    IsClosedHEP.{w} A :=
  D.isClosedHEP

/-! ### Closed HEP gives regular NDR data -/

section FromHEP

variable {X : Type u} [TopologicalSpace X] {A : Set X}

/-- The cylinder retraction extracted from the HEP (in the universe of `X`). -/
theorem exists_retraction (hA : HasHEP.{u} (incl A)) :
    ∃ R : C(X × I, X × I), (∀ p, R p ∈ cylBase A) ∧ (∀ x, R (x, 0) = (x, 0)) ∧
      ∀ a ∈ A, ∀ t, R (a, t) = (a, t) := by
  let gW : C(X, cylBase A) := ⟨fun x => ⟨(x, 0), Or.inl rfl⟩, by fun_prop⟩
  let HW : C(A × I, cylBase A) := ⟨fun p => ⟨(p.1.1, p.2), Or.inr ⟨p.1.2, trivial⟩⟩, by fun_prop⟩
  obtain ⟨G, hG0, hGA⟩ := hA (cylBase A) gW HW fun a => rfl
  refine ⟨⟨fun p => (G p).1, by fun_prop⟩, fun p => (G p).2, fun x => ?_, fun a ha t => ?_⟩
  · simp only [ContinuousMap.coe_mk, hG0]; rfl
  · have := hGA ⟨a, ha⟩ t
    simp only [ContinuousMap.coe_mk]
    exact congrArg Subtype.val this

/-- The defect `x ↦ max_t |t - v(x, t)|` of a cylinder retraction. -/
def defect (v : C(X × I, I)) (x : X) : ℝ :=
  sSup ((fun t : I => |(t : ℝ) - v (x, t)|) '' univ)

theorem continuous_defect (v : C(X × I, I)) : Continuous (defect v) :=
  isCompact_univ.continuous_sSup (f := fun x (t : I) => |(t : ℝ) - v (x, t)|)
    (by have := v.continuous; fun_prop)

theorem le_defect (v : C(X × I, I)) (x : X) (t : I) : |(t : ℝ) - v (x, t)| ≤ defect v x := by
  have hc : Continuous fun t : I => |(t : ℝ) - v (x, t)| := by have := v.continuous; fun_prop
  exact le_csSup (isCompact_univ.bddAbove_image hc.continuousOn) (mem_image_of_mem _ trivial)

theorem defect_le {v : C(X × I, I)} {x : X} {c : ℝ} (h : ∀ t : I, |(t : ℝ) - v (x, t)| ≤ c) :
    defect v x ≤ c :=
  csSup_le (image_nonempty.2 univ_nonempty) (by rintro _ ⟨t, -, rfl⟩; exact h t)

theorem defect_nonneg (v : C(X × I, I)) (x : X) : 0 ≤ defect v x :=
  (abs_nonneg _).trans (le_defect v x 0)

theorem defect_le_one (v : C(X × I, I)) (x : X) : defect v x ≤ 1 :=
  defect_le fun t => abs_le.2 ⟨by linarith [t.2.1, (v (x, t)).2.2],
    by linarith [t.2.2, (v (x, t)).2.1]⟩

/-- A closed HEP inclusion admits regular NDR data. -/
theorem ndr_of_closed_hep (hA : IsClosedHEP.{u} A) : Nonempty (NDRPair A) := by
  obtain ⟨R, hRmem, hR0, hRA⟩ := exists_retraction hA.2
  let r : C(X × I, X) := ContinuousMap.fst.comp R
  let v : C(X × I, I) := ContinuousMap.snd.comp R
  have hr0 : ∀ x, r (x, 0) = x := fun x => congrArg Prod.fst (hR0 x)
  have hrA : ∀ a ∈ A, ∀ t, r (a, t) = a := fun a ha t => congrArg Prod.fst (hRA a ha t)
  have hvA : ∀ a ∈ A, ∀ t, v (a, t) = t := fun a ha t => congrArg Prod.snd (hRA a ha t)
  have hmem : ∀ p, v p ≠ 0 → r p ∈ A := fun p hp =>
    ((hRmem p).resolve_left hp).1
  let u : C(X, I) := ⟨fun x => ⟨defect v x, defect_nonneg v x, defect_le_one v x⟩,
    (continuous_defect v).subtype_mk _⟩
  have hu : ∀ x, ((u x : I) : ℝ) = defect v x := fun _ => rfl
  have hpre : u ⁻¹' {0} = A := by
    ext x
    simp only [mem_preimage, mem_singleton_iff]
    constructor
    · intro h0
      have hd : defect v x = 0 := by rw [← hu, h0]; rfl
      have hvt : ∀ t : I, v (x, t) = t := fun t => by
        have h1 := le_defect v x t
        rw [hd] at h1
        exact (Subtype.ext (sub_eq_zero.1 (abs_nonpos_iff.1 h1))).symm
      let s : ℕ → I := fun n => projI (1 / ((n : ℝ) + 1))
      have hs : Tendsto s atTop (𝓝 0) := by
        have := (continuous_projI.tendsto 0).comp tendsto_one_div_add_atTop_nhds_zero_nat
        rwa [projI_zero] at this
      have hspos : ∀ n, s n ≠ 0 := fun n h => by
        have h' := congrArg Subtype.val h
        rw [coe_projI (by positivity) ((div_le_one (by positivity)).2 (by simp))] at h'
        simp at h'
        linarith
      have ht : Tendsto (fun n => r (x, s n)) atTop (𝓝 (r (x, 0))) :=
        (r.continuous.tendsto _).comp (tendsto_const_nhds.prodMk_nhds hs)
      rw [hr0] at ht
      exact hA.1.mem_of_tendsto ht (Eventually.of_forall fun n =>
        hmem _ (by rw [hvt]; exact hspos n))
    · intro hx
      apply Subtype.ext
      refine le_antisymm (defect_le fun t => ?_) (defect_nonneg v x)
      rw [hvA x hx t, sub_self, abs_zero]; simp
  have hstat : ∀ p, u p = 0 → ∀ s, r (p, s) = r (p, 0) := fun p hp s => by
    have hp' : p ∈ A := hpre ▸ hp
    rw [hrA p hp' s, hrA p hp' 0]
  refine ⟨⟨u, ⟨fun p => r (p.1, projI (p.2 / u p.1)),
    continuous_rescale r u hstat (g := Prod.fst) (n := fun p : X × I => (p.2 : ℝ))
      continuous_fst (by fun_prop)⟩,
    hpre, fun x => ?_, fun a ha t => ?_, fun x t hu1 hut => ?_⟩⟩
  · simp only [ContinuousMap.coe_mk, Icc.coe_zero, zero_div, projI_zero, hr0]
  · simp only [ContinuousMap.coe_mk]
    exact hrA a ha _
  · simp only [ContinuousMap.coe_mk]
    by_cases h0 : u x = 0
    · have hx : x ∈ A := hpre ▸ h0
      rw [hrA x hx]; exact hx
    · have hpos : (0 : ℝ) < u x := lt_of_le_of_ne (u x).2.1 fun h => h0 (Subtype.ext h.symm)
      rw [projI_of_one_le ((one_le_div hpos).2 hut)]
      refine hmem _ fun hv => ?_
      have h1 := le_defect v x 1
      rw [hv, ← hu] at h1
      simp only [Icc.coe_one, Icc.coe_zero, sub_zero, abs_one] at h1
      exact absurd (lt_of_le_of_lt h1 hu1) (lt_irrefl _)

end FromHEP

/-! ### Products and unions of coordinate subspaces -/

section Products

variable {X : Type*} {Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {A : Set X} {B : Set Y}

/-- NDR data for the product `A × B ⊂ X × Y`. -/
def ndrProd (DX : NDRPair A) (DY : NDRPair B) : NDRPair (A ×ˢ B) where
  u := ⟨fun p => max (DX.u p.1) (DY.u p.2), by fun_prop⟩
  h := ⟨fun q => (DX.h (q.1.1, q.2), DY.h (q.1.2, q.2)), by fun_prop⟩
  preimage_zero := by
    ext ⟨x, y⟩
    simp only [ContinuousMap.coe_mk, mem_preimage, mem_singleton_iff, mem_prod,
      ← DX.u_eq_zero_iff, ← DY.u_eq_zero_iff]
    constructor
    · intro h
      exact ⟨le_antisymm (h ▸ le_max_left _ _) (unitInterval.nonneg _),
        le_antisymm (h ▸ le_max_right _ _) (unitInterval.nonneg _)⟩
    · rintro ⟨h1, h2⟩; rw [h1, h2, max_self]
  h_zero := fun p => by simp [DX.h_zero, DY.h_zero]
  h_fix := fun p hp t => by
    simp only [ContinuousMap.coe_mk, DX.h_fix _ hp.1, DY.h_fix _ hp.2]
  h_mem := fun p t h1 ht => by
    simp only [ContinuousMap.coe_mk] at h1 ht ⊢
    exact ⟨DX.h_mem _ _ (lt_of_le_of_lt (le_max_left _ _) h1) ((le_max_left _ _).trans ht),
      DY.h_mem _ _ (lt_of_le_of_lt (le_max_right _ _) h1) ((le_max_right _ _).trans ht)⟩

/-- The union of coordinate subspaces `A × Y ∪ X × B ⊂ X × Y`. -/
def coordUnion (A : Set X) (B : Set Y) : Set (X × Y) := A ×ˢ univ ∪ univ ×ˢ B

theorem le_projI_mul_div {a b t : I} (hab : a ≤ b) (ht : a ≤ t) :
    a ≤ projI ((t : ℝ) * b / a) := by
  rcases eq_or_lt_of_le a.2.1 with h0 | h0
  · have : a = 0 := Subtype.ext h0.symm
    subst this; exact unitInterval.nonneg _
  · refine le_projI ?_
    rw [le_div_iff₀ h0]
    have hab' : (a : ℝ) ≤ b := hab
    have ht' : (a : ℝ) ≤ t := ht
    nlinarith [a.2.1]

/-- NDR data for the union of coordinate subspaces: `U = min u_X u_Y`, with the coordinate
deformations run for the times `t u_Y / u_X` and `t u_X / u_Y` (clamped). -/
def ndrProdUnion (DX : NDRPair A) (DY : NDRPair B) : NDRPair (coordUnion A B) where
  u := ⟨fun p => min (DX.u p.1) (DY.u p.2), by fun_prop⟩
  h := ⟨fun q => (DX.h (q.1.1, projI ((q.2 : ℝ) * DY.u q.1.2 / DX.u q.1.1)),
      DY.h (q.1.2, projI ((q.2 : ℝ) * DX.u q.1.1 / DY.u q.1.2))),
    (continuous_rescale DX.h DX.u DX.h_stationary (g := fun q : (X × Y) × I => q.1.1)
      (n := fun q : (X × Y) × I => (q.2 : ℝ) * DY.u q.1.2) (by fun_prop) (by fun_prop)).prodMk
    (continuous_rescale DY.h DY.u DY.h_stationary (g := fun q : (X × Y) × I => q.1.2)
      (n := fun q : (X × Y) × I => (q.2 : ℝ) * DX.u q.1.1) (by fun_prop) (by fun_prop))⟩
  preimage_zero := by
    ext ⟨x, y⟩
    simp only [ContinuousMap.coe_mk, mem_preimage, mem_singleton_iff, coordUnion, mem_union,
      mem_prod, mem_univ, and_true, true_and, ← DX.u_eq_zero_iff, ← DY.u_eq_zero_iff]
    constructor
    · intro h
      rcases min_choice (DX.u x) (DY.u y) with h' | h'
      · exact Or.inl (h' ▸ h)
      · exact Or.inr (h' ▸ h)
    · rintro (h | h)
      · exact le_antisymm (h ▸ min_le_left _ _) (unitInterval.nonneg _)
      · exact le_antisymm (h ▸ min_le_right _ _) (unitInterval.nonneg _)
  h_zero := fun p => by simp [DX.h_zero, DY.h_zero, projI_zero]
  h_fix := fun p hp t => by
    obtain ⟨x, y⟩ := p
    simp only [coordUnion, mem_union, mem_prod, mem_univ, and_true, true_and] at hp
    rcases hp with hx | hy
    · have hu : DX.u x = 0 := (DX.u_eq_zero_iff x).2 hx
      simp [hu, DX.h_fix _ hx, projI_zero, DY.h_zero]
    · have hu : DY.u y = 0 := (DY.u_eq_zero_iff y).2 hy
      simp [hu, DY.h_fix _ hy, projI_zero, DX.h_zero]
  h_mem := fun p t h1 ht => by
    obtain ⟨x, y⟩ := p
    simp only [ContinuousMap.coe_mk] at h1 ht ⊢
    rcases le_total (DX.u x) (DY.u y) with hle | hle
    · rw [min_eq_left hle] at h1 ht
      exact Or.inl ⟨DX.h_mem _ _ h1 (le_projI_mul_div hle ht), trivial⟩
    · rw [min_eq_right hle] at h1 ht
      exact Or.inr ⟨trivial, DY.h_mem _ _ h1 (le_projI_mul_div hle ht)⟩

/-- Trivial NDR data for the whole space. -/
def ndrUniv (Y : Type*) [TopologicalSpace Y] : NDRPair (univ : Set Y) where
  u := 0
  h := ContinuousMap.fst
  preimage_zero := by ext; simp
  h_zero := fun _ => rfl
  h_fix := fun _ _ _ => rfl
  h_mem := fun _ _ _ _ => trivial

end Products

section ProductHEP

variable {X : Type u} {Y : Type v} [TopologicalSpace X] [TopologicalSpace Y] {A : Set X}
  {B : Set Y}

/-- The union of two coordinate subspaces `A × Y ∪ X × B ⊂ X × Y` of closed HEP pairs is a closed
HEP inclusion. -/
theorem ndr_prod_union (hA : IsClosedHEP.{u} A) (hB : IsClosedHEP.{v} B) :
    IsClosedHEP.{w} (coordUnion A B) :=
  (ndrProdUnion (ndr_of_closed_hep hA).some (ndr_of_closed_hep hB).some).isClosedHEP

/-- The one-factor product `A × Y ⊂ X × Y`. -/
theorem hep_prod_right (hA : IsClosedHEP.{u} A) :
    IsClosedHEP.{w} (A ×ˢ (univ : Set Y)) :=
  (ndrProd (ndr_of_closed_hep hA).some (ndrUniv Y)).isClosedHEP

end ProductHEP

/-! ### Kification -/

section Kify

local instance : CompactSpace (ULift.{u} I) := Homeomorph.ulift.symm.compactSpace

/-- `kY × I` is a `k`-space (for the test universe `u`). -/
theorem isGeneratedBy_kify_prod_I (P : Type v) [TopologicalSpace P] :
    IsGeneratedBy tests.{u} (kify.{u} P × I) := by
  have : IsGeneratedBy tests.{u} (kify.{u} P × ULift.{u} I) :=
    isGeneratedBy_prod (X := kify.{u} P) (ULift.{u} I)
  exact ((Homeomorph.refl (kify.{u} P)).prodCongr Homeomorph.ulift).isQuotientMap.isGeneratedBy

/-- NDR data survive `k`-ification: data for `A ⊂ P` give data for `A ⊂ kP`. -/
def NDRPair.toKify {P : Type v} [TopologicalSpace P] {A : Set P} (D : NDRPair A) :
    NDRPair (WithGeneratedByTopology.equiv ⁻¹' A : Set (kify.{u} P)) :=
  haveI := isGeneratedBy_kify_prod_I.{u} P
  { u := D.u.comp ⟨_, WithGeneratedByTopology.continuous_equiv⟩
    h := ⟨fun q => WithGeneratedByTopology.equiv.symm
        (D.h (WithGeneratedByTopology.equiv q.1, q.2)),
      continuous_symm_comp (g := fun q : kify.{u} P × I =>
        D.h (WithGeneratedByTopology.equiv q.1, q.2))
        (D.h.continuous.comp ((WithGeneratedByTopology.continuous_equiv.comp continuous_fst).prodMk
          continuous_snd))⟩
    preimage_zero := by
      ext q
      simp only [ContinuousMap.comp_apply, ContinuousMap.coe_mk, mem_preimage, mem_singleton_iff]
      exact D.u_eq_zero_iff _
    h_zero := fun q => by simp [D.h_zero]
    h_fix := fun q hq t => by
      change WithGeneratedByTopology.equiv.symm (D.h (WithGeneratedByTopology.equiv q, t)) = q
      rw [D.h_fix (WithGeneratedByTopology.equiv q) hq]; simp
    h_mem := fun q t h1 ht => by
      simpa using D.h_mem (WithGeneratedByTopology.equiv q) t h1 ht }

/-- A closed HEP inclusion stays one after `k`-ification of the ambient space. -/
theorem kify_isClosedHEP {P : Type v} [TopologicalSpace P] {A : Set P} (hA : IsClosedHEP.{v} A) :
    IsClosedHEP.{w} (WithGeneratedByTopology.equiv ⁻¹' A : Set (kify.{u} P)) :=
  (ndr_of_closed_hep hA).some.toKify.isClosedHEP

variable {X : Type v} {Y : Type x} [TopologicalSpace X] [TopologicalSpace Y] {A : Set X}
  {B : Set Y}

end Kify

end StableAdams.ArithmeticFractureSquare.NDR
