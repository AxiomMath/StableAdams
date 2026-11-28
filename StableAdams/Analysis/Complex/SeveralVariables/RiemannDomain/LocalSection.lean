module

public import Mathlib.Topology.Covering.Basic
public import Mathlib.Analysis.Complex.Basic
import Mathlib.Combinatorics.Matroid.Init
import Mathlib.MeasureTheory.Covering.Besicovitch
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.Linter.HaveILetI
import Mathlib.Tactic.Positivity.Finset
import Mathlib.Tactic.TypeStar

@[expose] public section

/-!
# Riemann domains: finite coverings of open sets in `ℂⁿ`

Let `q : X → Ω` be a covering map onto an open `Ω ⊆ ℂⁿ`. This file sets up local calculus on `X`
through local sections.

* `trivB hq w`: the chosen trivialization over the base point `w`.
* `sec hq x : ℂⁿ → X`: the local section through `x`, defined near `q x`.
* `sec_eventually_eq`: two local sections agree near any point where they agree.
-/

noncomputable section

open Set Filter Topology Function Bundle

namespace StableAdams.EtaleHomotopyType

namespace RDom

variable {n : ℕ} {X : Type*} [TopologicalSpace X] {Ω : Set (Fin n → ℂ)} {q : X → Ω}

/-- The chosen trivialization over a base point with nonempty fibre. -/
def trivB (hq : IsCoveringMap q) (w : Ω) [Nonempty (q ⁻¹' {w})] :
    Trivialization (q ⁻¹' {w}) q :=
  (hq w).toTrivialization

lemma mem_trivB_baseSet (hq : IsCoveringMap q) (w : Ω) [Nonempty (q ⁻¹' {w})] :
    w ∈ (trivB hq w).baseSet :=
  (hq w).mem_toTrivialization_baseSet

/-- The local section through the point `i` of the fibre over `w`, on `Ω`. -/
def secΩ (hq : IsCoveringMap q) (w : Ω) (i : q ⁻¹' {w}) (z : Ω) : X :=
  haveI : Nonempty (q ⁻¹' {w}) := ⟨i⟩
  (trivB hq w).toPartialEquiv.symm (z, i)

open Classical in
/-- The local section through the point `i` of the fibre over `w`. -/
def secB (hq : IsCoveringMap q) (w : Ω) (i : q ⁻¹' {w}) (z : Fin n → ℂ) : X :=
  if h : z ∈ Ω then secΩ hq w i ⟨z, h⟩ else i.1

lemma secB_of_mem (hq : IsCoveringMap q) (w : Ω) (i : q ⁻¹' {w}) {z : Fin n → ℂ} (h : z ∈ Ω) :
    secB hq w i z = secΩ hq w i ⟨z, h⟩ := by
  simp [secB, h]

/-- The local section through `x`. -/
def sec (hq : IsCoveringMap q) (x : X) : (Fin n → ℂ) → X := secB hq (q x) ⟨x, rfl⟩

lemma sec_eq_secB (hq : IsCoveringMap q) {x : X} {w : Ω} (h : q x = w) :
    sec hq x = secB hq w ⟨x, h⟩ := by
  subst h; rfl

lemma trivB_apply_snd (hq : IsCoveringMap q) (x : X) [Nonempty (q ⁻¹' {q x})] :
    ((trivB hq (q x)) x).2 = ⟨x, rfl⟩ :=
  (hq (q x)).toTrivialization_apply

lemma sec_self (hq : IsCoveringMap q) (x : X) : sec hq x (q x) = x := by
  haveI : Nonempty (q ⁻¹' {q x}) := ⟨⟨x, rfl⟩⟩
  rw [sec, secB_of_mem hq _ _ (q x).2]
  have hx : x ∈ (trivB hq (q x)).source :=
    (trivB hq (q x)).mem_source.2 (mem_trivB_baseSet hq (q x))
  have := (trivB hq (q x)).symm_apply_mk_proj hx
  rw [trivB_apply_snd] at this
  exact this

/-- The base points over which `secB hq w i` is a genuine section. -/
def secDom (hq : IsCoveringMap q) (w : Ω) [Nonempty (q ⁻¹' {w})] : Set (Fin n → ℂ) :=
  Subtype.val '' (trivB hq w).baseSet

lemma isOpen_secDom (hΩ : IsOpen Ω) (hq : IsCoveringMap q) (w : Ω) [Nonempty (q ⁻¹' {w})] :
    IsOpen (secDom hq w) :=
  hΩ.isOpenMap_subtype_val _ (trivB hq w).open_baseSet

lemma mem_secDom (hq : IsCoveringMap q) (w : Ω) [Nonempty (q ⁻¹' {w})] :
    (w : Fin n → ℂ) ∈ secDom hq w :=
  ⟨w, mem_trivB_baseSet hq w, rfl⟩

lemma secDom_nhds (hΩ : IsOpen Ω) (hq : IsCoveringMap q) (w : Ω) [Nonempty (q ⁻¹' {w})] :
    secDom hq w ∈ 𝓝 (w : Fin n → ℂ) :=
  (isOpen_secDom hΩ hq w).mem_nhds (mem_secDom hq w)

lemma secDom_subset (hq : IsCoveringMap q) (w : Ω) [Nonempty (q ⁻¹' {w})] :
    secDom hq w ⊆ Ω := by
  rintro _ ⟨z, -, rfl⟩; exact z.2

lemma q_secΩ (hq : IsCoveringMap q) (w : Ω) (i : q ⁻¹' {w}) {z : Ω}
    (hz : haveI : Nonempty (q ⁻¹' {w}) := ⟨i⟩; z ∈ (trivB hq w).baseSet) :
    q (secΩ hq w i z) = z := by
  haveI : Nonempty (q ⁻¹' {w}) := ⟨i⟩
  exact (trivB hq w).proj_symm_apply ((trivB hq w).mem_target.2 hz : (z, i) ∈ _)

lemma q_secB (hq : IsCoveringMap q) (w : Ω) (i : q ⁻¹' {w}) {z : Fin n → ℂ}
    (hz : haveI : Nonempty (q ⁻¹' {w}) := ⟨i⟩; z ∈ secDom hq w) :
    ((q (secB hq w i z) : Ω) : Fin n → ℂ) = z := by
  haveI : Nonempty (q ⁻¹' {w}) := ⟨i⟩
  obtain ⟨z', hz', rfl⟩ := hz
  rw [secB_of_mem hq w i z'.2, q_secΩ hq w i hz']

lemma continuousAt_of_subtype (hΩ : IsOpen Ω) {Y : Type*} [TopologicalSpace Y]
    {f : (Fin n → ℂ) → Y} {z : Fin n → ℂ} (h : z ∈ Ω)
    (hf : ContinuousAt (f ∘ Subtype.val) (⟨z, h⟩ : Ω)) : ContinuousAt f z := by
  unfold ContinuousAt
  rw [← hΩ.isOpenEmbedding_subtypeVal.map_nhds_eq ⟨z, h⟩]
  exact hf

lemma continuousOn_secB (hΩ : IsOpen Ω) (hq : IsCoveringMap q) (w : Ω) (i : q ⁻¹' {w}) :
    haveI : Nonempty (q ⁻¹' {w}) := ⟨i⟩
    ContinuousOn (secB hq w i) (secDom hq w) := by
  haveI : Nonempty (q ⁻¹' {w}) := ⟨i⟩
  refine continuousOn_of_forall_continuousAt fun z hz => ?_
  obtain ⟨z', hz', rfl⟩ := hz
  refine continuousAt_of_subtype hΩ z'.2 ?_
  have e : secB hq w i ∘ Subtype.val = secΩ hq w i := by
    funext y; exact secB_of_mem hq w i y.2
  rw [e]
  have hc : ContinuousOn (fun y : Ω => (trivB hq w).toPartialEquiv.symm (y, i))
      (trivB hq w).baseSet :=
    (trivB hq w).toOpenPartialHomeomorph.continuousOn_symm.comp
      (continuousOn_id.prodMk continuousOn_const) fun y hy => (trivB hq w).mem_target.2 hy
  exact hc.continuousAt ((trivB hq w).open_baseSet.mem_nhds hz')

section sec

variable (hΩ : IsOpen Ω) (hq : IsCoveringMap q)

include hΩ in
lemma continuousOn_sec (x : X) :
    haveI : Nonempty (q ⁻¹' {q x}) := ⟨⟨x, rfl⟩⟩
    ContinuousOn (sec hq x) (secDom hq (q x)) :=
  continuousOn_secB hΩ hq (q x) ⟨x, rfl⟩

include hΩ in
lemma continuousAt_sec_of_mem (x : X) {z : Fin n → ℂ}
    (hz : haveI : Nonempty (q ⁻¹' {q x}) := ⟨⟨x, rfl⟩⟩; z ∈ secDom hq (q x)) :
    ContinuousAt (sec hq x) z := by
  haveI : Nonempty (q ⁻¹' {q x}) := ⟨⟨x, rfl⟩⟩
  exact (continuousOn_sec hΩ hq x).continuousAt ((isOpen_secDom hΩ hq (q x)).mem_nhds hz)

include hΩ in
lemma continuousAt_sec (x : X) : ContinuousAt (sec hq x) (q x : Fin n → ℂ) := by
  haveI : Nonempty (q ⁻¹' {q x}) := ⟨⟨x, rfl⟩⟩
  exact continuousAt_sec_of_mem hΩ hq x (mem_secDom hq (q x))

include hΩ in
lemma q_sec_eventually (x : X) :
    ∀ᶠ z in 𝓝 (q x : Fin n → ℂ), ((q (sec hq x z) : Ω) : Fin n → ℂ) = z := by
  haveI : Nonempty (q ⁻¹' {q x}) := ⟨⟨x, rfl⟩⟩
  filter_upwards [secDom_nhds hΩ hq (q x)] with z hz
  exact q_secB hq (q x) ⟨x, rfl⟩ hz

/-- Points near `x` lie on the sheet of `sec hq x`. -/
lemma sec_apply_eventually (x : X) :
    haveI : Nonempty (q ⁻¹' {q x}) := ⟨⟨x, rfl⟩⟩
    ∀ᶠ y in 𝓝 x, (q y : Fin n → ℂ) ∈ secDom hq (q x) ∧ sec hq x (q y) = y := by
  haveI : Nonempty (q ⁻¹' {q x}) := ⟨⟨x, rfl⟩⟩
  set e := trivB hq (q x)
  have hxs : x ∈ e.source := e.mem_source.2 (mem_trivB_baseSet hq (q x))
  have hsrc : e.source ∈ 𝓝 x := e.open_source.mem_nhds hxs
  have hsnd : ∀ᶠ y in 𝓝 x, (e y).2 = (e x).2 := by
    have hc : ContinuousAt (fun y => (e y).2) x :=
      continuous_snd.continuousAt.comp (e.toOpenPartialHomeomorph.continuousOn.continuousAt hsrc)
    have hdisc : DiscreteTopology (q ⁻¹' {q x}) := (hq (q x)).1
    exact hc.eventually (isOpen_discrete {(e x).2} |>.mem_nhds rfl)
  filter_upwards [hsrc, hsnd] with y hy hy2
  refine ⟨⟨q y, e.mem_source.1 hy, rfl⟩, ?_⟩
  rw [sec, secB_of_mem hq _ _ (q y).2]
  change e.toPartialEquiv.symm (q y, ⟨x, rfl⟩) = y
  rw [← trivB_apply_snd hq x, ← hy2]
  exact e.symm_apply_mk_proj hy

include hΩ in
/-- **Local sections are unique.** -/
lemma sec_eventually_eq (x : X) :
    ∀ᶠ y in 𝓝 x, ∀ᶠ z in 𝓝 (q y : Fin n → ℂ), sec hq y z = sec hq x z := by
  haveI : Nonempty (q ⁻¹' {q x}) := ⟨⟨x, rfl⟩⟩
  filter_upwards [sec_apply_eventually hq x] with y ⟨hyD, hy⟩
  obtain ⟨φ, hyφ, hqφ⟩ := hq.isLocalHomeomorph y
  have hsrc : φ.source ∈ 𝓝 y := φ.open_source.mem_nhds hyφ
  have h1 : ∀ᶠ z in 𝓝 (q y : Fin n → ℂ), sec hq y z ∈ φ.source := by
    have := (continuousAt_sec hΩ hq y).eventually (by rw [sec_self]; exact hsrc)
    exact this
  have h2 : ∀ᶠ z in 𝓝 (q y : Fin n → ℂ), sec hq x z ∈ φ.source := by
    have hc := continuousAt_sec_of_mem hΩ hq x hyD
    exact hc.eventually (by rw [hy]; exact hsrc)
  have h3 : ∀ᶠ z in 𝓝 (q y : Fin n → ℂ), ((q (sec hq x z) : Ω) : Fin n → ℂ) = z := by
    filter_upwards [(isOpen_secDom hΩ hq (q x)).mem_nhds hyD] with z hz
    exact q_secB hq (q x) ⟨x, rfl⟩ hz
  filter_upwards [h1, h2, q_sec_eventually hΩ hq y, h3] with z hz1 hz2 hz3 hz4
  refine φ.injOn hz1 hz2 ?_
  rw [← hqφ]
  exact Subtype.ext (hz3.trans hz4.symm)

end sec

end RDom

end StableAdams.EtaleHomotopyType
