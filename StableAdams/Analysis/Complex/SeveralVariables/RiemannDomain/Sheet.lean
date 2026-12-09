module

public import StableAdams.Analysis.Complex.SeveralVariables.L2Estimate.MollificationWeakDerivative
public import StableAdams.Analysis.Complex.SeveralVariables.RiemannDomain.CompactlySupportedSmooth
import Mathlib.Combinatorics.Matroid.Init
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.Linter.HaveILetI
import Mathlib.Tactic.TypeStar

@[expose] public section

/-!
# Sheets

For `x : X` and an open `W ⊆ secDom (q x)`, the sheet `sheet hq x W = sec hq x '' W` is open in `X`,
and `q` maps it homeomorphically onto `W`.

* `isOpen_sheet`; `q_of_mem_sheet`: for `y` in the sheet, `q y ∈ W` and `sec hq x (q y) = y`.
* `pushF_of_sheet`: a function vanishing off the sheet has fibre sum `F ∘ sec x` on `W`, `0` off `W`.
* `lb hq x W G`: the lift to `X` of a function `G` on `ℂⁿ` supported in `W`, which is smooth and
  compactly supported when `G` is a test function on `W` (`niceX_lb`).
-/

noncomputable section

open Set Filter Topology Function MeasureTheory Bundle
open scoped ContDiff

namespace StableAdams.EtaleHomotopyType

namespace RDom

open L2 SCV

variable {n : ℕ} {X : Type*} [TopologicalSpace X] {Ω : Set (Fin n → ℂ)} {q : X → Ω}
  (hΩ : IsOpen Ω) (hq : IsCoveringMap q)

/-- The sheet through `x` over `W`. -/
def sheet (x : X) (W : Set (Fin n → ℂ)) : Set X := sec hq x '' W

variable {x : X} {W : Set (Fin n → ℂ)}

include hΩ in
lemma isOpen_sheet (hW : IsOpen W)
    (hWs : haveI : Nonempty (q ⁻¹' {q x}) := ⟨⟨x, rfl⟩⟩; W ⊆ secDom hq (q x)) :
    IsOpen (sheet hq x W) := by
  haveI : Nonempty (q ⁻¹' {q x}) := ⟨⟨x, rfl⟩⟩
  set e := trivB hq (q x)
  set W' : Set Ω := Subtype.val ⁻¹' W ∩ e.baseSet
  have hW' : IsOpen W' := (hW.preimage continuous_subtype_val).inter e.open_baseSet
  have hdisc : DiscreteTopology (q ⁻¹' {q x}) := (hq (q x)).1
  have hs : IsOpen (W' ×ˢ ({⟨x, rfl⟩} : Set (q ⁻¹' {q x}))) := hW'.prod (isOpen_discrete _)
  have hst : W' ×ˢ ({⟨x, rfl⟩} : Set (q ⁻¹' {q x})) ⊆ e.toOpenPartialHomeomorph.symm.source := by
    intro p hp
    exact e.mem_target.2 hp.1.2
  have himg := e.toOpenPartialHomeomorph.symm.isOpen_image_of_subset_source hs hst
  convert himg using 1
  ext y
  constructor
  · rintro ⟨z, hz, rfl⟩
    obtain ⟨z', hz', rfl⟩ := hWs hz
    refine ⟨(z', ⟨x, rfl⟩), ⟨⟨hz, hz'⟩, rfl⟩, ?_⟩
    change e.toPartialEquiv.symm (z', ⟨x, rfl⟩) = sec hq x z'
    rw [sec, secB_of_mem hq _ _ z'.2]
    rfl
  · rintro ⟨⟨z', i⟩, ⟨⟨hz1, hz2⟩, hi⟩, rfl⟩
    have hi' : i = ⟨x, rfl⟩ := hi
    subst hi'
    refine ⟨z', hz1, ?_⟩
    change sec hq x z' = e.toPartialEquiv.symm (z', ⟨x, rfl⟩)
    rw [sec, secB_of_mem hq _ _ z'.2]
    rfl

lemma q_of_mem_sheet
    (hWs : haveI : Nonempty (q ⁻¹' {q x}) := ⟨⟨x, rfl⟩⟩; W ⊆ secDom hq (q x))
    {y : X} (hy : y ∈ sheet hq x W) : (q y : Fin n → ℂ) ∈ W ∧ sec hq x (q y) = y := by
  haveI : Nonempty (q ⁻¹' {q x}) := ⟨⟨x, rfl⟩⟩
  obtain ⟨z, hz, rfl⟩ := hy
  have hq' : ((q (sec hq x z) : Ω) : Fin n → ℂ) = z := q_secB hq (q x) ⟨x, rfl⟩ (hWs hz)
  rw [hq']
  exact ⟨hz, rfl⟩

variable (hfin : ∀ w, (q ⁻¹' {w}).Finite)

include hfin in
/-- **Fibre sums of functions supported in a sheet.** -/
lemma pushF_of_sheet
    (hWs : haveI : Nonempty (q ⁻¹' {q x}) := ⟨⟨x, rfl⟩⟩; W ⊆ secDom hq (q x))
    {E : Type*} [AddCommMonoid E] {F : X → E} (hF : ∀ y ∉ sheet hq x W, F y = 0)
    (z : Fin n → ℂ) :
    pushF q F z = W.indicator (fun z => F (sec hq x z)) z := by
  classical
  haveI : Nonempty (q ⁻¹' {q x}) := ⟨⟨x, rfl⟩⟩
  by_cases hz : z ∈ W
  · rw [indicator_of_mem hz, pushF]
    have hq' : ((q (sec hq x z) : Ω) : Fin n → ℂ) = z := q_secB hq (q x) ⟨x, rfl⟩ (hWs hz)
    rw [finsum_mem_eq_finite_toFinset_sum _ (finite_fib hfin z)]
    rw [Finset.sum_eq_single (sec hq x z)]
    · intro y hy hne
      have hy' : (q y : Fin n → ℂ) = z := (finite_fib hfin z).mem_toFinset.1 hy
      refine hF y fun hys => hne ?_
      obtain ⟨-, h2⟩ := q_of_mem_sheet hq hWs hys
      rw [← h2, hy']
    · intro h
      exact absurd ((finite_fib hfin z).mem_toFinset.2 hq') h
  · rw [indicator_of_notMem hz]
    refine pushF_eq_zero fun y hy => hF y fun hys => hz ?_
    have := (q_of_mem_sheet hq hWs hys).1
    rwa [hy] at this

open Classical in
/-- The lift to `X` of a function on `ℂⁿ`, supported in the sheet through `x` over `W`. -/
def lb (x : X) (W : Set (Fin n → ℂ)) (G : (Fin n → ℂ) → ℂ) (y : X) : ℂ :=
  if y ∈ sheet hq x W then G (q y) else 0

lemma lb_of_mem {G : (Fin n → ℂ) → ℂ} {y : X} (hy : y ∈ sheet hq x W) :
    lb hq x W G y = G (q y) := by simp [lb, hy]

lemma lb_of_notMem {G : (Fin n → ℂ) → ℂ} {y : X} (hy : y ∉ sheet hq x W) :
    lb hq x W G y = 0 := by simp [lb, hy]

section lift

variable [T2Space X] (hW : IsOpen W)
  (hWs : haveI : Nonempty (q ⁻¹' {q x}) := ⟨⟨x, rfl⟩⟩; W ⊆ secDom hq (q x))
  {G : (Fin n → ℂ) → ℂ} (hGW : tsupport G ⊆ W)

include hΩ hW hWs in
lemma lb_eventuallyEq_of_mem {y : X} (hy : y ∈ sheet hq x W) :
    lb hq x W G =ᶠ[𝓝 y] fun y' => G (q y') := by
  filter_upwards [(isOpen_sheet hΩ hq hW hWs).mem_nhds hy] with y' hy'
  exact lb_of_mem hq hy'

include hΩ hWs hGW in
lemma lb_eventuallyEq_of_notMem {y : X} (hy : y ∉ sheet hq x W) :
    lb hq x W G =ᶠ[𝓝 y] fun _ => 0 := by
  haveI : Nonempty (q ⁻¹' {q x}) := ⟨⟨x, rfl⟩⟩
  have hqc : Continuous fun y : X => (q y : Fin n → ℂ) := continuous_subtype_val.comp hq.continuous
  by_cases hyG : (q y : Fin n → ℂ) ∈ tsupport G
  · have hyW : (q y : Fin n → ℂ) ∈ W := hGW hyG
    set y' := sec hq x (q y)
    have hne : y ≠ y' := fun h => hy ⟨_, hyW, h.symm⟩
    obtain ⟨U, U', hU, hU', hyU, hyU', hUU'⟩ := t2_separation hne
    have hcont := continuousAt_sec_of_mem hΩ hq x (hWs hyW)
    have hN : ∀ᶠ z in 𝓝 (q y : Fin n → ℂ), sec hq x z ∈ U' :=
      hcont.eventually (hU'.mem_nhds hyU')
    have hN' : ∀ᶠ y'' in 𝓝 y, sec hq x (q y'') ∈ U' := hqc.continuousAt.eventually hN
    filter_upwards [hU.mem_nhds hyU, hN'] with y'' h1 h2
    by_cases hs : y'' ∈ sheet hq x W
    · exfalso
      have := (q_of_mem_sheet hq hWs hs).2
      rw [this] at h2
      exact Set.disjoint_left.1 hUU' h1 h2
    · exact lb_of_notMem hq hs
  · have hopen := (isClosed_tsupport G).isOpen_compl
    filter_upwards [hqc.continuousAt.eventually (hopen.mem_nhds hyG)] with y'' hy''
    by_cases hs : y'' ∈ sheet hq x W
    · rw [lb_of_mem hq hs, image_eq_zero_of_notMem_tsupport hy'']
    · exact lb_of_notMem hq hs

include hΩ hW hWs hGW in
/-- **Lifts of test functions are smooth on `X`.** -/
lemma smoothX_lb (hG : ContDiff ℝ ∞ G) : SmoothX hq (lb hq x W G) := fun y => by
  by_cases hy : y ∈ sheet hq x W
  · have h1 := lb_eventuallyEq_of_mem hΩ hq hW hWs (G := G) hy
    have h2 : lift hq (lb hq x W G) y =ᶠ[𝓝 (q y : Fin n → ℂ)] G := by
      filter_upwards [(tendsto_sec hΩ hq y).eventually h1, q_sec_eventually hΩ hq y] with z hz1 hz2
      simp only [lift, hz1, hz2]
    exact hG.contDiffAt.congr_of_eventuallyEq h2
  · have h1 := lb_eventuallyEq_of_notMem hΩ hq hWs hGW hy
    have h2 : lift hq (lb hq x W G) y =ᶠ[𝓝 (q y : Fin n → ℂ)] fun _ => 0 :=
      (tendsto_sec hΩ hq y).eventually h1
    exact contDiffAt_const.congr_of_eventuallyEq h2

include hΩ hWs hGW in
lemma tsupport_lb_subset (hGc : HasCompactSupport G) :
    tsupport (lb hq x W G) ⊆ sec hq x '' tsupport G := by
  haveI : Nonempty (q ⁻¹' {q x}) := ⟨⟨x, rfl⟩⟩
  have hK : IsCompact (sec hq x '' tsupport G) :=
    hGc.image_of_continuousOn ((continuousOn_sec hΩ hq x).mono (hGW.trans hWs))
  refine closure_minimal (fun y hy => by_contra fun hyK => hy ?_) hK.isClosed
  by_cases hs : y ∈ sheet hq x W
  · rw [lb_of_mem hq hs]
    refine image_eq_zero_of_notMem_tsupport fun h => hyK ⟨_, h, ?_⟩
    exact (q_of_mem_sheet hq hWs hs).2
  · exact lb_of_notMem hq hs

include hΩ hW hWs hGW in
/-- **Lifts of test functions are compactly supported smooth functions on `X`.** -/
lemma niceX_lb (hG : IsTest G) : NiceX hq (lb hq x W G) := by
  haveI : Nonempty (q ⁻¹' {q x}) := ⟨⟨x, rfl⟩⟩
  refine ⟨smoothX_lb hΩ hq hW hWs hGW hG.1, ?_⟩
  exact (hG.2.image_of_continuousOn ((continuousOn_sec hΩ hq x).mono (hGW.trans hWs))).of_isClosed_subset
    (isClosed_tsupport _) (tsupport_lb_subset hΩ hq hWs hGW hG.2)

include hΩ hW hWs hGW in
lemma opX_lb {D : ((Fin n → ℂ) → ℂ) → (Fin n → ℂ) → ℂ} (hD : IsLocalOp D)
    (hD0 : ∀ z, D (fun _ => 0) z = 0) (y : X) :
    opX hq D (lb hq x W G) y = lb hq x W (D G) y := by
  by_cases hy : y ∈ sheet hq x W
  · rw [lb_of_mem hq hy, opX]
    refine hD _ _ _ ?_
    filter_upwards [(tendsto_sec hΩ hq y).eventually
      (lb_eventuallyEq_of_mem hΩ hq hW hWs (G := G) hy), q_sec_eventually hΩ hq y] with z hz1 hz2
    change lb hq x W G (sec hq y z) = G z
    rw [hz1]
    exact congrArg G hz2
  · rw [lb_of_notMem hq hy, opX]
    have h : lift hq (lb hq x W G) y =ᶠ[𝓝 (q y : Fin n → ℂ)] fun _ => 0 :=
      (tendsto_sec hΩ hq y).eventually (lb_eventuallyEq_of_notMem hΩ hq hWs hGW hy)
    rw [hD _ _ _ h, hD0]

include hΩ hW hWs hGW in
lemma dbarX_lb (j : Fin n) (y : X) :
    dbarX hq j (lb hq x W G) y = lb hq x W (SCV.dbarJ j G) y :=
  opX_lb hΩ hq hW hWs hGW (isLocalOp_dbarJ j)
    (fun z => dbarJ_of_eventually_zero j (Eventually.of_forall fun _ => rfl)) y

include hΩ hW hWs hGW in
lemma dzX_lb (j : Fin n) (y : X) :
    dzX hq j (lb hq x W G) y = lb hq x W (dzJ j G) y :=
  opX_lb hΩ hq hW hWs hGW (isLocalOp_dzJ j) (fun z => by simp [dzJ]) y

include hWs hGW hfin in
/-- **The fibre sum of a lift is the original function.** -/
lemma pushF_lb (z : Fin n → ℂ) : pushF q (lb hq x W G) z = G z := by
  haveI : Nonempty (q ⁻¹' {q x}) := ⟨⟨x, rfl⟩⟩
  rw [pushF_of_sheet hq hfin hWs (fun y hy => lb_of_notMem hq hy) z]
  by_cases hz : z ∈ W
  · rw [indicator_of_mem hz]
    have hs : sec hq x z ∈ sheet hq x W := ⟨z, hz, rfl⟩
    rw [lb_of_mem hq hs]
    exact congrArg G (q_secB hq (q x) ⟨x, rfl⟩ (hWs hz))
  · rw [indicator_of_notMem hz, image_eq_zero_of_notMem_tsupport fun h => hz (hGW h)]

end lift

end RDom

end StableAdams.EtaleHomotopyType
