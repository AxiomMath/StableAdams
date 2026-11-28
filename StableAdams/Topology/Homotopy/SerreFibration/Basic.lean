module

public import Mathlib.Topology.UnitInterval
import Mathlib.Order.CompletePartialOrder
import Mathlib.RingTheory.WittVector.IsPoly
import Mathlib.Tactic.Basify
import Mathlib.Tactic.ReduceModChar
import Mathlib.Tactic.TypeStar
import Mathlib.Topology.UniformSpace.Uniformizable
import Std.Internal.Order.Automation
import Std.Tactic.BVDecide.Normalize.Prop
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Cube-tested Serre fibrations: basic lifting API

Cube-tested Serre fibrations `IsSerre`, the restricted variant `SerreOver q U` (lifting problems
whose base homotopy lands in `U`), right lifting against subspace inclusions `HasRLPSet`, and
relative lifting against retracts of cubes.
-/

open scoped unitInterval Topology
open Set

noncomputable section

namespace StableAdams.GammaSpaceHomotopyTheory.Serre

/-- The cube `I^m`. -/
abbrev Cube (m : ℕ) := Fin m → I

variable {E B : Type*} [TopologicalSpace E] [TopologicalSpace B]

/-- Right lifting property of `q` against the inclusion of a subset `S ⊆ X`. -/
def HasRLPSet {X : Type*} [TopologicalSpace X] (S : Set X) (q : C(E, B)) : Prop :=
  ∀ (g : C(S, E)) (h : C(X, B)), (∀ s : S, h s = q (g s)) →
    ∃ l : C(X, E), (∀ s : S, l s = g s) ∧ q.comp l = h

/-- Cube lifting problems whose base homotopy lies in `U`. -/
def SerreOver (q : C(E, B)) (U : Set B) : Prop :=
  ∀ (m : ℕ) (g : C(Cube m, E)) (H : C(Cube m × I, B)), Set.range H ⊆ U →
    (∀ x, H (x, 0) = q (g x)) → ∃ L : C(Cube m × I, E), (∀ x, L (x, 0) = g x) ∧ q.comp L = H

/-- Serre fibrations, tested on cubes. -/
def IsSerre (q : C(E, B)) : Prop := SerreOver q Set.univ

variable {q : C(E, B)}

theorem SerreOver.mono {U V : Set B} (hq : SerreOver q V) (hUV : U ⊆ V) : SerreOver q U :=
  fun m g H hH h0 => hq m g H (hH.trans hUV) h0

theorem IsSerre.serreOver (hq : IsSerre q) (U : Set B) : SerreOver q U :=
  SerreOver.mono hq (subset_univ U)

/-! ### Clamping into the unit interval -/

/-- Clamp a real number into `I`. -/
def toI (x : ℝ) : I := Set.projIcc 0 1 zero_le_one x

theorem continuous_toI : Continuous toI := continuous_projIcc (h := zero_le_one)

theorem coe_toI {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1) : (toI x : ℝ) = x := by
  simp [toI, Set.projIcc_of_mem _ ⟨h0, h1⟩]

theorem toI_coe (t : I) : toI t = t := by
  simp [toI, Set.projIcc_of_mem _ t.2]

/-! ### Retracts of cubes -/

/-- Coordinatewise path from `r` to `y`, each coordinate moving at unit speed. -/
def clampPath (k : ℕ) : C(Cube k × Cube k × I, Cube k) :=
  ⟨fun q i => toI ((q.1 i : ℝ) + max (-(q.2.2 : ℝ)) (min (q.2.2 : ℝ) ((q.2.1 i : ℝ) - q.1 i))),
    continuous_pi fun i => continuous_toI.comp (by fun_prop)⟩

theorem clampPath_zero {k : ℕ} (r y : Cube k) : clampPath k (r, y, 0) = r := by
  funext i
  have : max (-(0 : ℝ)) (min 0 ((y i : ℝ) - r i)) = 0 := by
    rw [neg_zero]; exact max_eq_left (min_le_left _ _)
  simp only [clampPath, ContinuousMap.coe_mk, Set.Icc.coe_zero, this, add_zero]
  exact toI_coe _

theorem clampPath_of_le {k : ℕ} (r y : Cube k) (s : I) (hs : ∀ i, |(y i : ℝ) - r i| ≤ s) :
    clampPath k (r, y, s) = y := by
  funext i
  have h1 := hs i
  have : max (-(s : ℝ)) (min (s : ℝ) ((y i : ℝ) - r i)) = (y i : ℝ) - r i := by
    rw [min_eq_right ((le_abs_self _).trans h1), max_eq_right (neg_le.1 ((neg_le_abs _).trans h1))]
  simp only [clampPath, ContinuousMap.coe_mk, this, add_sub_cancel]
  exact toI_coe _

/-- The deformation parameter `τ(y) = d(y, r y)`, clamped into `I`. -/
def retractTime {k : ℕ} (f : C(Cube k, Cube k)) : C(Cube k, I) :=
  ⟨fun y => toI (dist (f y) y), continuous_toI.comp (by fun_prop)⟩

theorem abs_sub_le_retractTime {k : ℕ} (f : C(Cube k, Cube k)) (y : Cube k) (i : Fin k) :
    |(y i : ℝ) - f y i| ≤ retractTime f y := by
  have hd : |(y i : ℝ) - f y i| ≤ dist (f y) y := by
    rw [abs_sub_comm, ← Real.dist_eq, ← Subtype.dist_eq]; exact dist_le_pi_dist _ _ i
  have h1 : dist (f y) y ≤ 1 := (dist_pi_le_iff zero_le_one).2 fun j => by
    rw [Subtype.dist_eq, Real.dist_eq, abs_le]
    constructor <;> linarith [(f y j).2.1, (f y j).2.2, (y j).2.1, (y j).2.2]
  simp only [retractTime, ContinuousMap.coe_mk]
  rw [coe_toI dist_nonneg h1]; exact hd

/-- (S1) Relative lifting against a retract `A` of a cube, for base maps landing in `U`. -/
theorem SerreOver.lift_of_retraction {U : Set B} (hq : SerreOver q U) {k : ℕ} {A : Set (Cube k)}
    (r : C(Cube k, A)) (hr : ∀ a ∈ A, (r a : Cube k) = a) (g : C(A, E)) (h : C(Cube k, B))
    (hU : Set.range h ⊆ U) (hgh : ∀ a : A, h a = q (g a)) :
    ∃ l : C(Cube k, E), (∀ a : A, l a = g a) ∧ q.comp l = h := by
  let f : C(Cube k, Cube k) := ⟨fun y => r y, by fun_prop⟩
  let H : C(Cube k × I, B) := ⟨fun p => h (clampPath k (f p.1, p.1, p.2)), by fun_prop⟩
  have hH : Set.range H ⊆ U := by
    rintro _ ⟨p, rfl⟩; exact hU ⟨_, rfl⟩
  obtain ⟨L, hL0, hL⟩ := hq k (g.comp r) H hH fun y => by
    simp only [H, f, ContinuousMap.coe_mk, clampPath_zero, ContinuousMap.comp_apply]
    exact hgh (r y)
  refine ⟨⟨fun y => L (y, retractTime f y), by fun_prop⟩, fun a => ?_, ?_⟩
  · have hra : r a = a := Subtype.ext (hr a a.2)
    have ht : retractTime f a = 0 := by
      simp only [retractTime, ContinuousMap.coe_mk, f, hra, dist_self]
      exact toI_coe 0
    simp only [ContinuousMap.coe_mk, ht, hL0, ContinuousMap.comp_apply, hra]
  · ext y
    have := congrArg (fun F : C(Cube k × I, B) => F (y, retractTime f y)) hL
    simp only [ContinuousMap.comp_apply, ContinuousMap.coe_mk] at this ⊢
    rw [this]
    simp only [H, ContinuousMap.coe_mk]
    rw [clampPath_of_le _ _ _ (abs_sub_le_retractTime f y)]

/-! ### Transport of right lifting -/

/-- Right lifting passes to retracts of inclusions. -/
theorem HasRLPSet.of_retract {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {A : Set X}
    {C : Set Y} (sec : C(X, Y)) (ret : C(Y, X)) (hsec : MapsTo sec A C) (hret : MapsTo ret C A)
    (hretsec : ∀ x, ret (sec x) = x) (hC : HasRLPSet C q) : HasRLPSet A q := by
  intro g h hgh
  let retC : C(C, A) := ⟨fun c => ⟨ret c, hret c.2⟩, by fun_prop⟩
  obtain ⟨l, hl, hpl⟩ := hC (g.comp retC) (h.comp ret) fun c => hgh (retC c)
  refine ⟨l.comp sec, fun a => ?_, ?_⟩
  · have := hl ⟨sec a, hsec a.2⟩
    simp only [ContinuousMap.comp_apply] at this ⊢
    rw [this]
    congr 1
    exact Subtype.ext (hretsec a)
  · ext x
    have := congrArg (fun f : C(Y, B) => f (sec x)) hpl
    simp only [ContinuousMap.comp_apply] at this ⊢
    rw [this, hretsec]

/-- Right lifting is invariant under homeomorphisms of pairs. -/
theorem HasRLPSet.of_homeomorph {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {A : Set X} {C : Set Y} (e : X ≃ₜ Y) (he : ∀ x, e x ∈ C ↔ x ∈ A) (hC : HasRLPSet C q) :
    HasRLPSet A q :=
  hC.of_retract (e : C(X, Y)) (e.symm : C(Y, X)) (fun x hx => (he x).2 hx)
    (fun y hy => (he _).1 (by simpa using hy)) e.symm_apply_apply

/-- (S4) A retract of a space homeomorphic to a cube has the right lifting property against every
Serre fibration. -/
theorem IsSerre.hasRLPSet_of_retraction {X : Type*} [TopologicalSpace X] {k : ℕ} (φ : X ≃ₜ Cube k)
    {A : Set X} (r : C(X, A)) (hr : ∀ a ∈ A, (r a : X) = a) (hq : IsSerre q) : HasRLPSet A q := by
  have hmem : ∀ x, φ x ∈ φ '' A ↔ x ∈ A := fun x => φ.injective.mem_set_image
  let r' : C(Cube k, φ '' A) :=
    ⟨fun y => ⟨φ (r (φ.symm y)), mem_image_of_mem _ (r _).2⟩, by fun_prop⟩
  have hr' : ∀ b ∈ φ '' A, (r' b : Cube k) = b := by
    rintro _ ⟨a, ha, rfl⟩
    simp [r', hr a ha]
  refine HasRLPSet.of_homeomorph φ hmem ?_
  intro g h hgh
  exact (hq.serreOver univ).lift_of_retraction r' hr' g h (subset_univ _) hgh

/-! ### Gluing along a closed binary cover -/

theorem exists_glue {X Z : Type*} [TopologicalSpace X] [TopologicalSpace Z] {A C : Set X}
    (hA : IsClosed A) (hC : IsClosed C) (hAC : ∀ x, x ∈ A ∨ x ∈ C) (f : C(A, Z)) (f' : C(C, Z))
    (hff : ∀ x (ha : x ∈ A) (hc : x ∈ C), f ⟨x, ha⟩ = f' ⟨x, hc⟩) :
    ∃ F : C(X, Z), (∀ a : A, F a = f a) ∧ ∀ c : C, F c = f' c := by
  classical
  let F : X → Z := fun x =>
    if hx : x ∈ A then f ⟨x, hx⟩ else f' ⟨x, (hAC x).resolve_left hx⟩
  have hFA : ∀ a : A, F a = f a := fun a => by simp [F, a.2]
  have hFC : ∀ c : C, F c = f' c := fun c => by
    by_cases hc : (c : X) ∈ A
    · simp only [F, hc, dite_true]; exact hff _ hc c.2
    · simp [F, hc]
  have hcont : Continuous F := by
    rw [← continuousOn_univ]
    have huniv : (univ : Set X) = A ∪ C := by
      ext x; simp only [mem_univ, mem_union, true_iff]; exact hAC x
    rw [huniv]
    refine ContinuousOn.union_of_isClosed ?_ ?_ hA hC
    · rw [continuousOn_iff_continuous_domRestrict]
      have : A.domRestrict F = f := funext hFA
      rw [this]; exact f.continuous
    · rw [continuousOn_iff_continuous_domRestrict]
      have : C.domRestrict F = f' := funext hFC
      rw [this]; exact f'.continuous
  exact ⟨⟨F, hcont⟩, hFA, hFC⟩

end StableAdams.GammaSpaceHomotopyTheory.Serre
