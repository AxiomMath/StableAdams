module

public import StableAdams.Analysis.Complex.BergmanSpace.Representative
public import Mathlib.Geometry.Manifold.ChartedSpace
public import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Data.Nat.Factorial.DoubleFactorial
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# `L²` Čech cochains on a disc atlas

For a finite family of charts `e i` of a one-dimensional complex manifold `X`:

* `Dsc e ρ i = (e i).source ∩ (e i)⁻¹ (ball 0 ρ)`; `Ac e ρ j k = e j '' (Dsc ρ j ∩ Dsc ρ k)`;
* `C1 e ρ`: the Hilbert sum of the Bergman spaces `berg (Ac e ρ j k)`; `cf c j k = bergRep (c (j,k)) ∘ e j`;
* `Z1 e ρ`: the closed subspace of `L²` cocycles (`isClosed_Z1`);
* `resC1`: restriction to smaller radius, preserving cocycles (`resC1_mem`), and a compact operator
  for `ρ < σ` when the balls of radius `σ` lie in the chart targets (`isCompactOperator_resC1`).
-/

noncomputable section

open MeasureTheory Complex Set Filter Topology Metric
open scoped Manifold ContDiff

namespace StableAdams.EtaleHomotopyType

namespace Artin

/-- **Componentwise compact maps on a finite Hilbert sum are compact.** -/
theorem isCompactOperator_piMap {κ : Type*} [Fintype κ] {β γ : κ → Type*}
    [∀ p, NormedAddCommGroup (β p)] [∀ p, NormedSpace ℂ (β p)]
    [∀ p, NormedAddCommGroup (γ p)] [∀ p, NormedSpace ℂ (γ p)]
    (T : ∀ p, β p →L[ℂ] γ p) (hT : ∀ p, IsCompactOperator (T p)) :
    IsCompactOperator fun x : PiLp 2 β => (WithLp.toLp 2 (fun p => T p (x p)) : PiLp 2 γ) := by
  choose K hK hKT using hT
  refine ⟨(PiLp.continuousLinearEquiv 2 ℂ γ).symm '' Set.pi univ K,
    (isCompact_univ_pi hK).image (PiLp.continuousLinearEquiv 2 ℂ γ).symm.continuous, ?_⟩
  have hmem : (⋂ p, (fun x : PiLp 2 β => x p) ⁻¹' (T p ⁻¹' K p)) ∈ 𝓝 (0 : PiLp 2 β) := by
    refine Filter.iInter_mem.2 fun p => ?_
    have hc : Continuous fun x : PiLp 2 β => x p := (PiLp.proj 2 (𝕜 := ℂ) β p).continuous
    exact hc.continuousAt.preimage_mem_nhds (by simpa using hKT p)
  refine mem_of_superset hmem fun x hx => ?_
  refine ⟨fun p => T p (x p), fun p _ => mem_iInter.1 hx p, rfl⟩

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]
variable {ι : Type} [Fintype ι] (e : ι → OpenPartialHomeomorph X ℂ)

/-- The chart disc of radius `ρ`. -/
def Dsc (ρ : ℝ) (i : ι) : Set X := (e i).source ∩ e i ⁻¹' ball (0 : ℂ) ρ

lemma isOpen_Dsc (ρ : ℝ) (i : ι) : IsOpen (Dsc e ρ i) :=
  (e i).isOpen_inter_preimage isOpen_ball

lemma Dsc_subset_source (ρ : ℝ) (i : ι) : Dsc e ρ i ⊆ (e i).source := inter_subset_left

lemma Dsc_mono {ρ σ : ℝ} (h : ρ ≤ σ) (i : ι) : Dsc e ρ i ⊆ Dsc e σ i :=
  fun _ hx => ⟨hx.1, Set.preimage_mono (ball_subset_ball h) hx.2⟩

lemma image_Dsc {ρ : ℝ} {i : ι} (hT : ball (0 : ℂ) ρ ⊆ (e i).target) : e i '' Dsc e ρ i = ball 0 ρ := by
  ext w
  constructor
  · rintro ⟨x, hx, rfl⟩; exact hx.2
  · intro hw
    refine ⟨(e i).symm w, ⟨(e i).map_target (hT hw), ?_⟩, (e i).right_inv (hT hw)⟩
    change e i ((e i).symm w) ∈ ball 0 ρ
    rw [(e i).right_inv (hT hw)]; exact hw

/-- The coordinate image of a double intersection, in chart `j`. -/
def Ac (ρ : ℝ) (j k : ι) : Set ℂ := e j '' (Dsc e ρ j ∩ Dsc e ρ k)

lemma isOpen_Ac (ρ : ℝ) (j k : ι) : IsOpen (Ac e ρ j k) :=
  (e j).isOpen_image_of_subset_source ((isOpen_Dsc e ρ j).inter (isOpen_Dsc e ρ k))
    (inter_subset_left.trans (Dsc_subset_source e ρ j))

lemma Ac_subset_ball (ρ : ℝ) (j k : ι) : Ac e ρ j k ⊆ ball 0 ρ := by
  rintro _ ⟨x, hx, rfl⟩; exact hx.1.2

lemma volume_Ac_ne_top (ρ : ℝ) (j k : ι) : volume (Ac e ρ j k) ≠ ⊤ :=
  ((measure_mono (Ac_subset_ball e ρ j k)).trans_lt measure_ball_lt_top).ne

lemma Ac_mono {ρ σ : ℝ} (h : ρ ≤ σ) (j k : ι) : Ac e ρ j k ⊆ Ac e σ j k :=
  image_mono (inter_subset_inter (Dsc_mono e h j) (Dsc_mono e h k))

lemma mem_Ac {ρ : ℝ} {j k : ι} {x : X} (hx : x ∈ Dsc e ρ j ∩ Dsc e ρ k) : e j x ∈ Ac e ρ j k :=
  ⟨x, hx, rfl⟩

/-- A compact set between two chart discs. -/
lemma exists_compact_Dsc {ρ σ : ℝ} (hρσ : ρ < σ) {i : ι} (hT : ball (0 : ℂ) σ ⊆ (e i).target) :
    ∃ K, IsCompact K ∧ Dsc e ρ i ⊆ K ∧ K ⊆ Dsc e σ i := by
  have hcb : closedBall (0 : ℂ) ρ ⊆ (e i).target := (closedBall_subset_ball hρσ).trans hT
  refine ⟨(e i).symm '' closedBall 0 ρ,
    (isCompact_closedBall 0 ρ).image_of_continuousOn ((e i).continuousOn_symm.mono hcb), ?_, ?_⟩
  · intro x hx
    exact ⟨e i x, ball_subset_closedBall hx.2, (e i).left_inv hx.1⟩
  · rintro _ ⟨w, hw, rfl⟩
    refine ⟨(e i).map_target (hcb hw), ?_⟩
    change e i ((e i).symm w) ∈ ball 0 σ
    rw [(e i).right_inv (hcb hw)]
    exact closedBall_subset_ball hρσ hw

/-- **A function continuous on a larger double intersection is bounded on the smaller one.** -/
lemma exists_bound_Ac [T2Space X] {ρ σ : ℝ} (hρσ : ρ < σ) {j k : ι}
    (hTj : ball (0 : ℂ) σ ⊆ (e j).target) (hTk : ball (0 : ℂ) σ ⊆ (e k).target) {f : X → ℂ}
    (hf : ContinuousOn f (Dsc e σ j ∩ Dsc e σ k)) :
    ∃ M, ∀ w ∈ Ac e ρ j k, ‖(f ∘ (e j).symm) w‖ ≤ M := by
  obtain ⟨Kj, hKj, hjK, hKjs⟩ := exists_compact_Dsc e hρσ hTj
  obtain ⟨Kk, hKk, hkK, hKks⟩ := exists_compact_Dsc e hρσ hTk
  obtain ⟨M, hM⟩ := (hKj.inter hKk).exists_bound_of_continuousOn
    (hf.mono (inter_subset_inter hKjs hKks))
  refine ⟨M, ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  simp only [Function.comp_apply, (e j).left_inv hx.1.1]
  exact hM x ⟨hjK hx.1, hkK hx.2⟩

/-- **Closure of the smaller coordinate set lies in the larger one.** -/
lemma closure_Ac_subset [T2Space X] {ρ σ : ℝ} (hρσ : ρ < σ) {j k : ι}
    (hTj : ball (0 : ℂ) σ ⊆ (e j).target) (hTk : ball (0 : ℂ) σ ⊆ (e k).target) :
    IsCompact (closure (Ac e ρ j k)) ∧ closure (Ac e ρ j k) ⊆ Ac e σ j k := by
  obtain ⟨Kj, hKj, hjK, hKjs⟩ := exists_compact_Dsc e hρσ hTj
  obtain ⟨Kk, hKk, hkK, hKks⟩ := exists_compact_Dsc e hρσ hTk
  have hc : IsCompact (e j '' (Kj ∩ Kk)) :=
    (hKj.inter hKk).image_of_continuousOn ((e j).continuousOn.mono
      (inter_subset_left.trans (hKjs.trans (Dsc_subset_source e σ j))))
  have hsub : closure (Ac e ρ j k) ⊆ e j '' (Kj ∩ Kk) :=
    closure_minimal (image_mono (inter_subset_inter hjK hkK)) hc.isClosed
  exact ⟨hc.of_isClosed_subset isClosed_closure hsub,
    hsub.trans (image_mono (inter_subset_inter hKjs hKks))⟩

instance completeSpace_berg_Ac (ρ : ℝ) (j k : ι) : CompleteSpace (berg (Ac e ρ j k)) :=
  (isClosed_berg (isOpen_Ac e ρ j k)).completeSpace_coe

/-- **`L²` Čech 1-cochains** on the chart discs of radius `ρ`. -/
abbrev C1 (ρ : ℝ) : Type := PiLp 2 fun p : ι × ι => berg (Ac e ρ p.1 p.2)

instance innerProductSpace_C1 (ρ : ℝ) : InnerProductSpace ℂ (C1 e ρ) := PiLp.innerProductSpace _

/-- The `(j,k)` component of a cochain as a function on `X`. -/
def cf {ρ : ℝ} (c : C1 e ρ) (j k : ι) : X → ℂ := bergRep (c (j, k)) ∘ e j

variable {e}

lemma cf_add {ρ : ℝ} (a b : C1 e ρ) {j k : ι} {x : X} (hx : x ∈ Dsc e ρ j ∩ Dsc e ρ k) :
    cf e (a + b) j k x = cf e a j k x + cf e b j k x := by
  simp only [cf, Function.comp_apply, PiLp.add_apply]
  exact bergRep_add (isOpen_Ac e ρ j k) _ _ (mem_Ac e hx)

lemma cf_sub {ρ : ℝ} (a b : C1 e ρ) {j k : ι} {x : X} (hx : x ∈ Dsc e ρ j ∩ Dsc e ρ k) :
    cf e (a - b) j k x = cf e a j k x - cf e b j k x := by
  simp only [cf, Function.comp_apply, PiLp.sub_apply]
  exact bergRep_sub (isOpen_Ac e ρ j k) _ _ (mem_Ac e hx)

lemma cf_smul {ρ : ℝ} (t : ℂ) (a : C1 e ρ) {j k : ι} {x : X} (hx : x ∈ Dsc e ρ j ∩ Dsc e ρ k) :
    cf e (t • a) j k x = t * cf e a j k x := by
  simp only [cf, Function.comp_apply]
  exact bergRep_smul (isOpen_Ac e ρ j k) _ _ (mem_Ac e hx)

lemma bergRep_zero' {U : Set ℂ} (hU : IsOpen U) : EqOn (bergRep (0 : berg U)) 0 U := by
  have h := bergRep_sub hU (0 : berg U) 0
  intro w hw
  have := h hw
  simp only [sub_self, Pi.sub_apply] at this
  rw [Pi.zero_apply]
  linear_combination this

lemma cf_zero {ρ : ℝ} {j k : ι} {x : X} (hx : x ∈ Dsc e ρ j ∩ Dsc e ρ k) :
    cf e (0 : C1 e ρ) j k x = 0 := by
  simp only [cf, Function.comp_apply, PiLp.zero_apply]
  exact bergRep_zero' (isOpen_Ac e ρ j k) (mem_Ac e hx)

lemma cf_sum {ρ : ℝ} {n : ℕ} (t : Fin n → ℂ) (a : Fin n → C1 e ρ) {j k : ι} {x : X}
    (hx : x ∈ Dsc e ρ j ∩ Dsc e ρ k) :
    cf e (∑ m, t m • a m) j k x = ∑ m, t m * cf e (a m) j k x := by
  classical
  have : ∀ s : Finset (Fin n), cf e (∑ m ∈ s, t m • a m) j k x = ∑ m ∈ s, t m * cf e (a m) j k x := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp only [Finset.sum_empty]; exact cf_zero hx
    | insert m s hm ih => rw [Finset.sum_insert hm, Finset.sum_insert hm, cf_add _ _ hx, cf_smul _ _ hx, ih]
  exact this Finset.univ

lemma tendsto_cf {ρ : ℝ} {cs : ℕ → C1 e ρ} {c : C1 e ρ} (hlim : Tendsto cs atTop (𝓝 c)) {j k : ι}
    {x : X} (hx : x ∈ Dsc e ρ j ∩ Dsc e ρ k) :
    Tendsto (fun n => cf e (cs n) j k x) atTop (𝓝 (cf e c j k x)) := by
  have hp : Tendsto (fun n => cs n (j, k)) atTop (𝓝 (c (j, k))) :=
    ((PiLp.proj 2 (𝕜 := ℂ) (fun p : ι × ι => berg (Ac e ρ p.1 p.2)) (j, k)).continuous.tendsto c).comp hlim
  exact tendsto_bergRep (isOpen_Ac e ρ j k) hp (mem_Ac e hx)

/-- **`L²` Čech 1-cocycles**. -/
def Z1 (ρ : ℝ) : Submodule ℂ (C1 e ρ) where
  carrier := {c | ∀ j k l, ∀ x ∈ Dsc e ρ j ∩ Dsc e ρ k ∩ Dsc e ρ l,
    cf e c j l x = cf e c j k x + cf e c k l x}
  zero_mem' := fun j k l x hx => by
    rw [cf_zero ⟨hx.1.1, hx.2⟩, cf_zero hx.1, cf_zero ⟨hx.1.2, hx.2⟩, add_zero]
  add_mem' := fun {a b} ha hb j k l x hx => by
    rw [cf_add _ _ ⟨hx.1.1, hx.2⟩, cf_add _ _ hx.1, cf_add _ _ ⟨hx.1.2, hx.2⟩, ha j k l x hx,
      hb j k l x hx]
    ring
  smul_mem' := fun t a ha j k l x hx => by
    rw [cf_smul _ _ ⟨hx.1.1, hx.2⟩, cf_smul _ _ hx.1, cf_smul _ _ ⟨hx.1.2, hx.2⟩, ha j k l x hx]
    ring

/-- **The `L²` cocycles form a closed subspace.** -/
theorem isClosed_Z1 (ρ : ℝ) : IsClosed (Z1 (e := e) ρ : Set (C1 e ρ)) := by
  refine IsSeqClosed.isClosed fun cs c hcs hlim => ?_
  intro j k l x hx
  have h1 := tendsto_cf hlim (j := j) (k := l) ⟨hx.1.1, hx.2⟩
  have h2 := (tendsto_cf hlim (j := j) (k := k) hx.1).add (tendsto_cf hlim (j := k) (k := l) ⟨hx.1.2, hx.2⟩)
  refine tendsto_nhds_unique h1 ?_
  refine h2.congr fun n => ?_
  exact ((hcs n) j k l x hx).symm

instance completeSpace_Z1 (ρ : ℝ) : CompleteSpace (Z1 (e := e) ρ) := (isClosed_Z1 ρ).completeSpace_coe

lemma bergRep_bergRes {U V : Set ℂ} (hV : IsOpen V) (hVU : V ⊆ U) (F : berg U) :
    EqOn (bergRep (bergRes hVU F)) (bergRep F) V :=
  bergRep_eq_of hV ((differentiableOn_bergRep F).mono hVU)
    ((bergRes_coe hVU F).trans (ae_restrict_of_ae_restrict_of_subset hVU (bergRep_ae F)))

/-- Restriction of cochains to a smaller radius. -/
def resC1 {ρ σ : ℝ} (h : ρ ≤ σ) : C1 e σ →L[ℂ] C1 e ρ :=
  (PiLp.continuousLinearEquiv 2 ℂ (fun p : ι × ι => berg (Ac e ρ p.1 p.2))).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi fun p => (bergRes (Ac_mono e h p.1 p.2)).comp
      (PiLp.proj 2 (𝕜 := ℂ) (fun p : ι × ι => berg (Ac e σ p.1 p.2)) p))

lemma cf_resC1 {ρ σ : ℝ} (h : ρ ≤ σ) (c : C1 e σ) {j k : ι} {x : X} (hx : x ∈ Dsc e ρ j ∩ Dsc e ρ k) :
    cf e (resC1 h c) j k x = cf e c j k x :=
  bergRep_bergRes (isOpen_Ac e ρ j k) (Ac_mono e h j k) (c (j, k)) (mem_Ac e hx)

lemma resC1_mem {ρ σ : ℝ} (h : ρ ≤ σ) {c : C1 e σ} (hc : c ∈ Z1 σ) : resC1 h c ∈ Z1 (e := e) ρ := by
  intro j k l x hx
  have hx' : x ∈ Dsc e σ j ∩ Dsc e σ k ∩ Dsc e σ l :=
    ⟨⟨Dsc_mono e h j hx.1.1, Dsc_mono e h k hx.1.2⟩, Dsc_mono e h l hx.2⟩
  rw [cf_resC1 h c ⟨hx.1.1, hx.2⟩, cf_resC1 h c hx.1, cf_resC1 h c ⟨hx.1.2, hx.2⟩]
  exact hc j k l x hx'

lemma isCompactOperator_resC1 [T2Space X] {ρ σ : ℝ} (hρσ : ρ < σ)
    (hT : ∀ i, ball (0 : ℂ) σ ⊆ (e i).target) : IsCompactOperator (resC1 (e := e) hρσ.le) := by
  have := isCompactOperator_piMap (fun p : ι × ι => bergRes (Ac_mono e hρσ.le p.1 p.2)) fun p =>
    isCompactOperator_bergRes (isOpen_Ac e σ p.1 p.2) (isOpen_Ac e ρ p.1 p.2)
      (closure_Ac_subset e hρσ (hT p.1) (hT p.2)).1 (closure_Ac_subset e hρσ (hT p.1) (hT p.2)).2
  exact this

end Artin

end StableAdams.EtaleHomotopyType
