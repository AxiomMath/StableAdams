module

public import StableAdams.Topology.Homotopy.Path.BoundarySquare
public import Mathlib.Topology.CWComplex.Classical.Basic
public import StableAdams.Topology.Homotopy.Cube.OpenBox.Basic
import Mathlib.Tactic.Linter.Style
import Mathlib.Tactic.TypeStar
import StableAdams.Topology.Homotopy.Cube.OpenBox.Retraction

@[expose] public section

/-!
# Disk products and relative cylinder lifting

Cubes `I^m = Fin m → I` with
boundary `∂I^m`; the boundary of `I^{r+s}` under coordinate concatenation and the closed pasting
on `∂I^r × I^s ∪ I^r × ∂I^s`; relative disk-cylinder lifting
`I^m × {0} ∪ ∂I^m × I ⊆ I^m × I` against Serre fibrations (cube tests); relative homotopy
lifting over finite relative CW pairs (Mathlib `RelCWComplex`, by induction over `skeletonLT`);
and right lifting against all disk boundaries giving right lifting against every finite relative
CW inclusion and every bottom-cylinder inclusion.

The retraction onto `I^m × {0} ∪ ∂I^m × I` is `StableAdams.CubicalRelativeHomotopy.directJarRetraction`.
-/

open scoped unitInterval Topology
open Set StableAdams.ArithmeticFractureSquare.PathModels

noncomputable section

namespace StableAdams.ArithmeticFractureSquare.Serre

/-- The cube `I^m`. -/
abbrev Cube (m : ℕ) := Fin m → I

/-- The boundary `∂I^m`; empty for `m = 0`. -/
def cubeBoundary (m : ℕ) : Set (Cube m) := {x | ∃ i, x i = 0 ∨ x i = 1}

theorem cubeBoundary_eq_boundary (m : ℕ) : cubeBoundary m = _root_.Cube.boundary (Fin m) := rfl

theorem cubeBoundary_zero : cubeBoundary 0 = ∅ :=
  eq_empty_iff_forall_notMem.2 fun _ ⟨i, _⟩ => i.elim0

theorem isClosed_cubeBoundary (m : ℕ) : IsClosed (cubeBoundary m) := by
  have : cubeBoundary m = ⋃ i, ((fun x : Cube m => x i) ⁻¹' {0} ∪ (fun x : Cube m => x i) ⁻¹' {1}) := by
    ext x; simp [cubeBoundary]
  rw [this]
  exact isClosed_iUnion_of_finite fun i =>
    (isClosed_singleton.preimage (continuous_apply i)).union
      (isClosed_singleton.preimage (continuous_apply i))

/-! ### Clause (1): products of boundary inclusions -/

/-- Under coordinate concatenation `I^r × I^s ≃ₜ I^{r+s}`, the boundary `∂I^{r+s}` corresponds to
`∂I^r × I^s ∪ I^r × ∂I^s`. -/
theorem appendHomeomorph_preimage_cubeBoundary (r s : ℕ) :
    Fin.appendHomeomorph (X := I) r s ⁻¹' cubeBoundary (r + s) =
      cubeBoundary r ×ˢ univ ∪ univ ×ˢ cubeBoundary s := by
  ext ⟨x, y⟩
  simp only [mem_preimage, Fin.appendHomeomorph_apply, cubeBoundary, mem_union, mem_prod,
    mem_ofPred_eq, mem_univ, and_true, true_and]
  constructor
  · rintro ⟨i, hi⟩
    induction i using Fin.addCases with
    | left i => exact Or.inl ⟨i, by simpa [Fin.append_left] using hi⟩
    | right j => exact Or.inr ⟨j, by simpa [Fin.append_right] using hi⟩
  · rintro (⟨i, hi⟩ | ⟨j, hj⟩)
    · exact ⟨Fin.castAdd s i, by simpa [Fin.append_left] using hi⟩
    · exact ⟨Fin.natAdd r j, by simpa [Fin.append_right] using hj⟩

/-! ### Serre fibrations and right lifting -/

variable {E B : Type*} [TopologicalSpace E] [TopologicalSpace B]

/-- Serre fibrations, tested on cubes: every homotopy `I^m × I → B` with a lift of its start lifts. -/
def IsSerreFibration (p : C(E, B)) : Prop :=
  ∀ (m : ℕ) (g : C(Cube m, E)) (H : C(Cube m × I, B)), (∀ x, H (x, 0) = p (g x)) →
    ∃ L : C(Cube m × I, E), (∀ x, L (x, 0) = g x) ∧ p.comp L = H

/-- Right lifting property of `p` against the inclusion of a subset `S ⊆ X`. -/
def HasRLPSet {X : Type*} [TopologicalSpace X] (S : Set X) (p : C(E, B)) : Prop :=
  ∀ (g : C(S, E)) (h : C(X, B)), (∀ s : S, h s = p (g s)) →
    ∃ l : C(X, E), (∀ s : S, l s = g s) ∧ p.comp l = h

/-- The bottom `X × {0}` of the cylinder. -/
def bottom (X : Type*) : Set (X × I) := {q | q.2 = 0}

/-- The relative disk cylinder `I^m × {0} ∪ ∂I^m × I ⊆ I^m × I`. -/
def diskCylinder (m : ℕ) : Set (Cube m × I) := bottom (Cube m) ∪ cubeBoundary m ×ˢ univ

variable {p : C(E, B)}

/-- Right lifting passes to retracts of inclusions. -/
theorem HasRLPSet.of_retract {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {A : Set X}
    {C : Set Y} (sec : C(X, Y)) (ret : C(Y, X)) (hsec : MapsTo sec A C) (hret : MapsTo ret C A)
    (hretsec : ∀ x, ret (sec x) = x) (hC : HasRLPSet C p) : HasRLPSet A p := by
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
    {A : Set X} {C : Set Y} (e : X ≃ₜ Y) (he : ∀ x, e x ∈ C ↔ x ∈ A) (hC : HasRLPSet C p) :
    HasRLPSet A p :=
  hC.of_retract (e : C(X, Y)) (e.symm : C(Y, X)) (fun x hx => (he x).2 hx)
    (fun y hy => (he _).1 (by simpa using hy)) e.symm_apply_apply

/-- The cube test is the right lifting property against the bottom inclusion. -/
theorem IsSerreFibration.hasRLPSet_bottom (hp : IsSerreFibration p) (m : ℕ) :
    HasRLPSet (bottom (Cube m)) p := by
  intro g h hgh
  let i0 : C(Cube m, bottom (Cube m)) := ⟨fun x => ⟨(x, 0), rfl⟩, by fun_prop⟩
  obtain ⟨L, hL, hpL⟩ := hp m (g.comp i0) h fun x => hgh (i0 x)
  refine ⟨L, ?_, hpL⟩
  rintro ⟨⟨x, t⟩, ht⟩
  simp only [bottom, mem_ofPred_eq] at ht
  subst ht
  exact hL x

theorem isSerreFibration_iff_hasRLPSet_bottom :
    IsSerreFibration p ↔ ∀ m, HasRLPSet (bottom (Cube m)) p := by
  refine ⟨fun hp => hp.hasRLPSet_bottom, fun hp m g H hH => ?_⟩
  let pr : C(bottom (Cube m), Cube m) := ⟨fun q => q.1.1, by fun_prop⟩
  obtain ⟨L, hL, hpL⟩ := hp m (g.comp pr) H fun ⟨⟨x, t⟩, ht⟩ => by
    simp only [bottom, mem_ofPred_eq] at ht
    subst ht
    exact hH x
  exact ⟨L, fun x => hL ⟨(x, 0), rfl⟩, hpL⟩

/-! ### Retracts of cubes -/

/-- Coordinatewise path from `r` to `y`, each coordinate moving at unit speed. -/
def clampPath (k : ℕ) : C(Cube k × Cube k × I, Cube k) :=
  ⟨fun q i => projI ((q.1 i : ℝ) + max (-(q.2.2 : ℝ)) (min (q.2.2 : ℝ) ((q.2.1 i : ℝ) - q.1 i))),
    continuous_pi fun i => continuous_projI.comp (by fun_prop)⟩

theorem clampPath_zero {k : ℕ} (r y : Cube k) : clampPath k (r, y, 0) = r := by
  funext i
  have : max (-(0 : ℝ)) (min 0 ((y i : ℝ) - r i)) = 0 := by
    rw [neg_zero]; exact max_eq_left (min_le_left _ _)
  simp only [clampPath, ContinuousMap.coe_mk, Set.Icc.coe_zero, this, add_zero]
  exact projI_eq rfl

theorem clampPath_of_le {k : ℕ} (r y : Cube k) (s : I) (hs : ∀ i, |(y i : ℝ) - r i| ≤ s) :
    clampPath k (r, y, s) = y := by
  funext i
  have h1 := hs i
  have : max (-(s : ℝ)) (min (s : ℝ) ((y i : ℝ) - r i)) = (y i : ℝ) - r i := by
    rw [min_eq_right ((le_abs_self _).trans h1), max_eq_right (neg_le.1 ((neg_le_abs _).trans h1))]
  simp only [clampPath, ContinuousMap.coe_mk, this, add_sub_cancel]
  exact projI_eq rfl

/-- The deformation parameter `τ(y) = d(y, r y)`, clamped into `I`. -/
def retractTime {k : ℕ} (f : C(Cube k, Cube k)) : C(Cube k, I) :=
  ⟨fun y => projI (dist (f y) y), continuous_projI.comp (by fun_prop)⟩

theorem abs_sub_le_retractTime {k : ℕ} (f : C(Cube k, Cube k)) (y : Cube k) (i : Fin k) :
    |(y i : ℝ) - f y i| ≤ retractTime f y := by
  have hd : |(y i : ℝ) - f y i| ≤ dist (f y) y := by
    rw [abs_sub_comm, ← Real.dist_eq, ← Subtype.dist_eq]; exact dist_le_pi_dist _ _ i
  have h1 : dist (f y) y ≤ 1 := (dist_pi_le_iff zero_le_one).2 fun j => by
    rw [Subtype.dist_eq, Real.dist_eq, abs_le]
    constructor <;> linarith [(f y j).2.1, (f y j).2.2, (y j).2.1, (y j).2.2]
  simp only [retractTime, ContinuousMap.coe_mk]
  rw [coe_projI dist_nonneg h1]; exact hd

/-- A retract `A` of a cube is the source of a lifting problem solved by every Serre fibration:
`A ⊆ I^k` is a retract of the bottom inclusion `I^k × {0} ⊆ I^k × I`. -/
theorem IsSerreFibration.hasRLPSet_of_retraction (hp : IsSerreFibration p) {k : ℕ}
    {A : Set (Cube k)} (r : C(Cube k, A)) (hr : ∀ a ∈ A, (r a : Cube k) = a) :
    HasRLPSet A p := by
  let f : C(Cube k, Cube k) := ⟨fun y => r y, by fun_prop⟩
  let sec : C(Cube k, Cube k × I) := ⟨fun y => (y, retractTime f y), by fun_prop⟩
  let ret : C(Cube k × I, Cube k) := ⟨fun q => clampPath k (f q.1, q.1, q.2), by fun_prop⟩
  refine (hp.hasRLPSet_bottom k).of_retract sec ret (fun a ha => ?_) (fun q hq => ?_) (fun y => ?_)
  · show retractTime f a = 0
    simp only [retractTime, ContinuousMap.coe_mk, f, hr a ha, dist_self]
    exact projI_eq rfl
  · obtain ⟨y, t⟩ := q
    simp only [bottom, mem_ofPred_eq] at hq
    subst hq
    show clampPath k (f y, y, 0) ∈ A
    rw [clampPath_zero]; exact (r y).2
  · exact clampPath_of_le _ _ _ (abs_sub_le_retractTime f y)

/-! ### Clause (2): the relative disk cylinder -/

theorem splitAtLastComm_mem_diskCylinder_iff {m : ℕ} (y : Cube (m + 1)) :
    StableAdams.CubicalRelativeHomotopy.Cube.splitAtLastComm y ∈ diskCylinder m ↔ y ∈ StableAdams.CubicalRelativeHomotopy.Cube.boundaryJar (m + 1) := by
  rw [StableAdams.CubicalRelativeHomotopy.Cube.mem_boundaryJar_iff_splitAtLast, StableAdams.CubicalRelativeHomotopy.Cube.splitAtLast_fst_eq,
    StableAdams.CubicalRelativeHomotopy.Cube.splitAtLast_snd_eq, ← StableAdams.CubicalRelativeHomotopy.Cube.splitAtLastComm_snd_eq y]
  simp only [diskCylinder, bottom, mem_union, mem_ofPred_eq, mem_prod, mem_univ, and_true]
  rfl

/-- Every Serre fibration lifts relative disk-cylinder problems
`I^m × {0} ∪ ∂I^m × I ⊆ I^m × I`. -/
theorem IsSerreFibration.hasRLPSet_diskCylinder (hp : IsSerreFibration p) (m : ℕ) :
    HasRLPSet (diskCylinder m) p := by
  have hJ : HasRLPSet (StableAdams.CubicalRelativeHomotopy.Cube.boundaryJar (m + 1)) p :=
    hp.hasRLPSet_of_retraction (StableAdams.CubicalRelativeHomotopy.directJarRetraction m).retract
      (StableAdams.CubicalRelativeHomotopy.directJarRetraction m).fixes
  exact hJ.of_homeomorph StableAdams.CubicalRelativeHomotopy.Cube.splitAtLastComm.symm fun q => by
    rw [← splitAtLastComm_mem_diskCylinder_iff, Homeomorph.apply_symm_apply]


/-! ### Clause (4), cube form: disk-boundary lifting gives cube-cylinder lifting -/

/-- The center coordinate `1/2`. -/
def half : I := ⟨1 / 2, by norm_num, by norm_num⟩

/-- Sup-distance from the center of the cube. -/
def dev {m : ℕ} (w : Cube m) : ℝ := dist w (fun _ => half)

theorem continuous_dev (m : ℕ) : Continuous (dev (m := m)) :=
  continuous_id.dist (continuous_const : Continuous fun _ : Cube m => (fun _ => half : Cube m))

theorem dist_half (a : I) : dist a half = |(a : ℝ) - 1 / 2| := by
  rw [Subtype.dist_eq, Real.dist_eq]; rfl

theorem abs_le_dev {m : ℕ} (w : Cube m) (i : Fin m) : |(w i : ℝ) - 1 / 2| ≤ dev w := by
  rw [← dist_half]; exact dist_le_pi_dist w (fun _ => half) i

theorem dev_le {m : ℕ} {w : Cube m} {r : ℝ} (hr : 0 ≤ r) (h : ∀ i, |(w i : ℝ) - 1 / 2| ≤ r) :
    dev w ≤ r :=
  (dist_pi_le_iff hr).2 fun i => by rw [dist_half]; exact h i

theorem abs_sub_half_le (a : I) : |(a : ℝ) - 1 / 2| ≤ 1 / 2 := by
  rw [abs_le]; constructor <;> linarith [a.2.1, a.2.2]

theorem dev_nonneg {m : ℕ} (w : Cube m) : 0 ≤ dev w := dist_nonneg

theorem dev_le_half {m : ℕ} (w : Cube m) : dev w ≤ 1 / 2 :=
  dev_le (by norm_num) fun i => abs_sub_half_le _

theorem dev_of_mem_cubeBoundary {m : ℕ} {x : Cube m} (hx : x ∈ cubeBoundary m) :
    dev x = 1 / 2 := by
  refine le_antisymm (dev_le_half x) ?_
  obtain ⟨i, hi⟩ := hx
  refine le_trans ?_ (abs_le_dev x i)
  rcases hi with h | h <;> (simp [h]; try norm_num)

theorem dev_scale {m : ℕ} {w x : Cube m} {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ i, (w i : ℝ) - 1 / 2 = c * ((x i : ℝ) - 1 / 2)) : dev w = c * dev x := by
  refine le_antisymm (dev_le (mul_nonneg hc (dev_nonneg x)) fun i => ?_) ?_
  · rw [h, abs_mul, abs_of_nonneg hc]
    exact mul_le_mul_of_nonneg_left (abs_le_dev x i) hc
  · rcases hc.eq_or_lt with hc0 | hc0
    · rw [← hc0, zero_mul]; exact dev_nonneg w
    · rw [mul_comm, ← le_div_iff₀ hc0]
      refine dev_le (div_nonneg (dev_nonneg w) hc0.le) fun i => ?_
      rw [le_div_iff₀ hc0]
      calc |(x i : ℝ) - 1 / 2| * c = |(w i : ℝ) - 1 / 2| := by
            rw [h, abs_mul, abs_of_pos hc0, mul_comm]
        _ ≤ dev w := abs_le_dev w i

/-- The lid-and-sides `I^m × {1} ∪ ∂I^m × I`. -/
def lidSides (m : ℕ) : Set (Cube m × I) := {q | q.2 = 1} ∪ cubeBoundary m ×ˢ univ

/-- Embedding of the cylinder into the cube, homeomorphic on the lid-and-sides with the
sides going to the annulus `1/4 ≤ dev ≤ 1/2` and the lid to `dev ≤ 1/4`. -/
def capSec (m : ℕ) : C(Cube m × I, Cube m) :=
  ⟨fun q i => projI (1 / 2 + ((q.1 i : ℝ) - 1 / 2) * ((2 - q.2) / 2)),
    continuous_pi fun i => continuous_projI.comp (by fun_prop)⟩

theorem coe_capSec {m : ℕ} (q : Cube m × I) (i : Fin m) :
    (capSec m q i : ℝ) = 1 / 2 + ((q.1 i : ℝ) - 1 / 2) * ((2 - q.2) / 2) := by
  have h1 := abs_sub_half_le (q.1 i)
  have ht0 := q.2.2.1
  have ht1 := q.2.2.2
  have hc : |((q.1 i : ℝ) - 1 / 2) * ((2 - q.2) / 2)| ≤ 1 / 2 := by
    rw [abs_mul, abs_of_nonneg (by linarith : (0 : ℝ) ≤ (2 - q.2) / 2)]
    nlinarith [abs_nonneg ((q.1 i : ℝ) - 1 / 2)]
  rw [abs_le] at hc
  exact coe_projI (by linarith) (by linarith)

theorem capSec_zero {m : ℕ} (x : Cube m) : capSec m (x, 0) = x := by
  funext i
  apply Subtype.ext
  rw [coe_capSec]; simp

/-- The retraction of the cube onto the lid-and-sides, inverse to `capSec` there. -/
def capRet (m : ℕ) : C(Cube m, Cube m × I) :=
  ⟨fun w => (fun i => projI (1 / 2 + ((w i : ℝ) - 1 / 2) / (2 * max (dev w) (1 / 4))),
      projI (2 - 4 * dev w)), by
    have hd := continuous_dev m
    refine Continuous.prodMk (continuous_pi fun i => continuous_projI.comp ?_)
      (continuous_projI.comp (by fun_prop))
    refine continuous_const.add (((continuous_apply i).subtype_val.sub continuous_const).div
      (continuous_const.mul (hd.max continuous_const)) fun w => ?_)
    have : (0 : ℝ) < max (dev w) (1 / 4) := lt_max_of_lt_right (by norm_num)
    exact mul_ne_zero two_ne_zero this.ne'⟩

theorem capRet_of_mem_cubeBoundary {m : ℕ} {w : Cube m} (hw : w ∈ cubeBoundary m) :
    capRet m w = (w, 0) := by
  have hd := dev_of_mem_cubeBoundary hw
  simp only [capRet, ContinuousMap.coe_mk, hd]
  refine Prod.ext (funext fun i => projI_eq ?_) (projI_eq ?_) <;> norm_num

theorem capRet_capSec {m : ℕ} {q : Cube m × I} (hq : q ∈ lidSides m) :
    capRet m (capSec m q) = q := by
  obtain ⟨x, t⟩ := q
  have ht0 := t.2.1
  have ht1 := t.2.2
  set c : ℝ := (2 - t) / 2 with hc
  have hc0 : 0 ≤ c := by rw [hc]; linarith
  have hdev : dev (capSec m (x, t)) = c * dev x :=
    dev_scale hc0 fun i => by rw [coe_capSec]; ring
  have hdx := dev_le_half x
  have hdx0 := dev_nonneg x
  simp only [lidSides, mem_union, mem_ofPred_eq, mem_prod, mem_univ, and_true] at hq
  rcases hq with ht | hx
  · subst ht
    have hc' : c = 1 / 2 := by rw [hc]; simp; norm_num
    have hmax : max (dev (capSec m (x, 1))) (1 / 4) = 1 / 4 := by
      rw [hdev, hc']; exact max_eq_right (by linarith)
    simp only [capRet, ContinuousMap.coe_mk, hmax]
    refine Prod.ext (funext fun i => projI_eq ?_) ?_
    · rw [coe_capSec, ← hc, hc']; ring
    · show projI _ = 1
      rw [hdev, hc']
      exact Subtype.ext (by
        simp only [projI, Set.projIcc_of_right_le _ (by linarith : (1 : ℝ) ≤ 2 - 4 * (1 / 2 * dev x))]
        rfl)
  · have hd := dev_of_mem_cubeBoundary hx
    have hcpos : 0 < c := by rw [hc]; linarith
    have hmax : max (dev (capSec m (x, t))) (1 / 4) = c * (1 / 2) := by
      rw [hdev, hd]; exact max_eq_left (show (1 : ℝ) / 4 ≤ c * (1 / 2) by rw [hc]; linarith)
    simp only [capRet, ContinuousMap.coe_mk, hmax]
    refine Prod.ext (funext fun i => projI_eq ?_) (projI_eq ?_)
    · rw [coe_capSec, ← hc]; field_simp; ring
    · rw [hdev, hd, hc]; ring

theorem isClosed_bottom (X : Type*) [TopologicalSpace X] : IsClosed (bottom X) :=
  isClosed_eq continuous_snd continuous_const

theorem isClosed_lidSides (m : ℕ) : IsClosed (lidSides m) :=
  (isClosed_eq continuous_snd continuous_const).union
    ((isClosed_cubeBoundary m).prod isClosed_univ)

theorem splitAtLastComm_fst_apply {m : ℕ} (y : Cube (m + 1)) (i : Fin m) :
    (StableAdams.CubicalRelativeHomotopy.Cube.splitAtLastComm y).1 i = y i.castSucc := by
  rw [← StableAdams.CubicalRelativeHomotopy.Cube.splitAtLast_snd_eq, StableAdams.CubicalRelativeHomotopy.Cube.splitAtLast_snd_apply_eq]

/-- Under `I^{m+1} ≃ₜ I^m × I`, the boundary is `I^m × {0} ∪ (I^m × {1} ∪ ∂I^m × I)`. -/
theorem splitAtLastComm_mem_cylBoundary_iff {m : ℕ} (y : Cube (m + 1)) :
    StableAdams.CubicalRelativeHomotopy.Cube.splitAtLastComm y ∈ bottom (Cube m) ∪ lidSides m ↔ y ∈ cubeBoundary (m + 1) := by
  simp only [bottom, lidSides, cubeBoundary, mem_union, mem_ofPred_eq, mem_prod, mem_univ,
    and_true, StableAdams.CubicalRelativeHomotopy.Cube.splitAtLastComm_snd_eq, splitAtLastComm_fst_apply]
  rw [Fin.exists_fin_succ']
  constructor
  · rintro (h | h | h)
    exacts [Or.inr (Or.inl h), Or.inr (Or.inr h), Or.inl h]
  · rintro (h | h | h)
    exacts [Or.inr (Or.inr h), Or.inl h, Or.inr (Or.inl h)]

/-- Right lifting against all disk boundaries `∂I^k ⊆ I^k` gives the cube-cylinder (Serre) lifting
property. -/
theorem isSerreFibration_of_hasRLPSet_cubeBoundary (hp : ∀ k, HasRLPSet (cubeBoundary k) p) :
    IsSerreFibration p := by
  classical
  intro m g H hH
  -- lift over the lid-and-sides, relative to `∂I^m × {0}`
  obtain ⟨l₀, hl₀, hpl₀⟩ := hp m (g.restrict (cubeBoundary m)) (H.comp (capRet m)) fun s => by
    simp only [ContinuousMap.comp_apply, ContinuousMap.restrict_apply,
      capRet_of_mem_cubeBoundary s.2]
    exact hH s
  let Φ : Cube m × I → E := fun q => if q.2 = 0 then g q.1 else l₀ (capSec m q)
  have hΦb : ContinuousOn Φ (bottom (Cube m)) :=
    (g.continuous.comp continuous_fst).continuousOn.congr fun q hq => by
      simp only [bottom, mem_ofPred_eq] at hq
      simp [Φ, hq]
  have hΦl : ContinuousOn Φ (lidSides m) :=
    (l₀.continuous.comp (capSec m).continuous).continuousOn.congr fun q hq => by
      obtain ⟨x, t⟩ := q
      simp only [Φ, Function.comp_apply]
      split_ifs with ht
      · change t = 0 at ht
        subst ht
        have hx : x ∈ cubeBoundary m := by
          simp only [lidSides, mem_union, mem_ofPred_eq, mem_prod, mem_univ, and_true] at hq
          exact hq.resolve_left (by simp)
        rw [capSec_zero]; exact (hl₀ ⟨x, hx⟩).symm
      · rfl
  have hΦ : ContinuousOn Φ (bottom (Cube m) ∪ lidSides m) :=
    hΦb.union_of_isClosed hΦl (isClosed_bottom _) (isClosed_lidSides m)
  let G : C(↥(bottom (Cube m) ∪ lidSides m), E) := ⟨_, hΦ.domRestrict⟩
  have hBd : HasRLPSet (bottom (Cube m) ∪ lidSides m) p :=
    (hp (m + 1)).of_homeomorph StableAdams.CubicalRelativeHomotopy.Cube.splitAtLastComm.symm fun q => by
      rw [← splitAtLastComm_mem_cylBoundary_iff, Homeomorph.apply_symm_apply]
  obtain ⟨L, hL, hpL⟩ := hBd G H fun ⟨q, hq⟩ => by
    show H q = p (Φ q)
    simp only [Φ]
    split_ifs with h0
    · obtain ⟨x, t⟩ := q
      change t = 0 at h0
      subst h0
      exact hH x
    · have hq' : q ∈ lidSides m := hq.resolve_left h0
      have := congrArg (fun f : C(Cube m, B) => f (capSec m q)) hpl₀
      simp only [ContinuousMap.comp_apply] at this
      rw [this, capRet_capSec hq']
  refine ⟨L, fun x => ?_, hpL⟩
  have := hL ⟨(x, 0), Or.inl rfl⟩
  simpa [G, Φ] using this

/-! ### Cube coordinates on characteristic maps -/

/-- The affine identification `I^n → [-1,1]^n = closedBall 0 1` (sup norm). -/
def toBall (n : ℕ) : C(Cube n, Fin n → ℝ) := ⟨fun x i => 2 * (x i : ℝ) - 1, by fun_prop⟩

theorem norm_toBall_coord_le {n : ℕ} (x : Cube n) (i : Fin n) : ‖toBall n x i‖ ≤ 1 := by
  simp only [toBall, ContinuousMap.coe_mk, Real.norm_eq_abs, abs_le]
  constructor <;> linarith [(x i).2.1, (x i).2.2]

theorem toBall_mem_closedBall {n : ℕ} (x : Cube n) : toBall n x ∈ Metric.closedBall 0 1 := by
  rw [mem_closedBall_zero_iff]
  exact (pi_norm_le_iff_of_nonneg zero_le_one).2 (norm_toBall_coord_le x)

theorem toBall_mem_ball_iff {n : ℕ} (x : Cube n) :
    toBall n x ∈ Metric.ball 0 1 ↔ x ∉ cubeBoundary n := by
  rw [mem_ball_zero_iff, pi_norm_lt_iff zero_lt_one]
  simp only [toBall, ContinuousMap.coe_mk, Real.norm_eq_abs, cubeBoundary, mem_ofPred_eq,
    not_exists, not_or]
  refine forall_congr' fun i => ?_
  have h0 := (x i).2.1
  have h1 := (x i).2.2
  rw [abs_lt]
  constructor
  · rintro ⟨ha, hb⟩
    exact ⟨fun h => by rw [h] at ha; norm_num at ha, fun h => by rw [h] at hb; norm_num at hb⟩
  · rintro ⟨ha, hb⟩
    have ha' : (x i : ℝ) ≠ 0 := fun h => ha (Subtype.ext h)
    have hb' : (x i : ℝ) ≠ 1 := fun h => hb (Subtype.ext h)
    constructor
    · linarith [lt_of_le_of_ne h0 (Ne.symm ha')]
    · linarith [lt_of_le_of_ne h1 hb']

theorem toBall_mem_sphere {n : ℕ} {x : Cube n} (hx : x ∈ cubeBoundary n) :
    toBall n x ∈ Metric.sphere 0 1 := by
  have hb := toBall_mem_closedBall x
  have hnb : toBall n x ∉ Metric.ball 0 1 := fun h => (toBall_mem_ball_iff x).1 h hx
  rw [mem_closedBall_zero_iff] at hb
  rw [mem_ball_zero_iff, not_lt] at hnb
  rw [mem_sphere_zero_iff_norm]
  exact le_antisymm hb hnb

theorem toBall_injective (n : ℕ) : Function.Injective (toBall n) := by
  intro x y h
  funext i
  have := congrFun h i
  simp only [toBall, ContinuousMap.coe_mk] at this
  exact Subtype.ext (by linarith)

theorem toBall_surjOn (n : ℕ) {y : Fin n → ℝ} (hy : y ∈ Metric.closedBall 0 1) :
    ∃ x, toBall n x = y := by
  rw [mem_closedBall_zero_iff] at hy
  have hi := fun i => (pi_norm_le_iff_of_nonneg zero_le_one).1 hy i
  refine ⟨fun i => projI ((y i + 1) / 2), funext fun i => ?_⟩
  have := hi i
  rw [Real.norm_eq_abs, abs_le] at this
  simp only [toBall, ContinuousMap.coe_mk]
  rw [coe_projI (by linarith) (by linarith)]
  ring

/-- A map out of a compact space into a Hausdorff space is a quotient onto its range: continuity
on the range can be tested after composing. -/
theorem continuousOn_range_of_comp {Y Z W : Type*} [TopologicalSpace Y] [TopologicalSpace Z]
    [TopologicalSpace W] [CompactSpace Y] [T2Space Z] {f : Y → Z} (hf : Continuous f) (F : Z → W)
    (hF : Continuous (F ∘ f)) : ContinuousOn F (range f) := by
  rw [continuousOn_iff_continuous_domRestrict]
  have hq : Topology.IsQuotientMap (rangeFactorization f) :=
    Topology.IsQuotientMap.of_surjective_continuous rangeFactorization_surjective
      (hf.subtype_mk _)
  exact hq.continuous_iff.2 hF

section CW

open Topology RelCWComplex

variable {X : Type*} [TopologicalSpace X] {C D : Set X} [RelCWComplex C D]

/-- The characteristic map of a cell, in cube coordinates. -/
def cellMap (n : ℕ) (j : cell C n) (x : Cube n) : X := map n j (toBall n x)

theorem continuous_cellMap (n : ℕ) (j : cell C n) : Continuous (cellMap n j) :=
  (continuousOn n j).comp_continuous (toBall n).continuous toBall_mem_closedBall

theorem range_cellMap (n : ℕ) (j : cell C n) : range (cellMap n j) = closedCell n j := by
  ext y
  constructor
  · rintro ⟨x, rfl⟩
    exact mem_image_of_mem _ (toBall_mem_closedBall x)
  · rintro ⟨z, hz, rfl⟩
    obtain ⟨x, rfl⟩ := toBall_surjOn n hz
    exact ⟨x, rfl⟩

theorem cellMap_mem_complex (n : ℕ) (j : cell C n) (x : Cube n) : cellMap n j x ∈ C :=
  closedCell_subset_complex n j (range_cellMap n j ▸ mem_range_self x)

theorem cellMap_mem_skeletonLT [T2Space X] {n : ℕ} (j : cell C n) {x : Cube n} (hx : x ∈ cubeBoundary n) :
    cellMap n j x ∈ (skeletonLT C n : Set X) :=
  cellFrontier_subset_skeletonLT n j (mem_image_of_mem _ (toBall_mem_sphere hx))

theorem cellMap_mem_openCell {n : ℕ} (j : cell C n) {x : Cube n} (hx : x ∉ cubeBoundary n) :
    cellMap n j x ∈ openCell n j :=
  mem_image_of_mem _ ((toBall_mem_ball_iff x).2 hx)

theorem cellMap_notMem_skeletonLT [T2Space X] {n : ℕ} (j : cell C n) {x : Cube n}
    (hx : x ∉ cubeBoundary n) : cellMap n j x ∉ (skeletonLT C n : Set X) := fun h =>
  (disjoint_skeletonLT_openCell (C := C) (j := j) le_rfl).le_bot ⟨h, cellMap_mem_openCell j hx⟩

theorem cellMap_inj {n : ℕ} {j j' : cell C n} {x x' : Cube n} (hx : x ∉ cubeBoundary n)
    (hx' : x' ∉ cubeBoundary n) (h : cellMap n j' x' = cellMap n j x) : j' = j ∧ x' = x := by
  have hj : j' = j := by
    by_contra hne
    have hd := disjoint_openCell_of_ne (C := C) (i := j') (j := j)
      (fun h' => hne (eq_of_heq (Sigma.mk.inj h').2))
    exact hd.le_bot ⟨cellMap_mem_openCell j' hx', h ▸ cellMap_mem_openCell j hx⟩
  subst hj
  refine ⟨rfl, toBall_injective n ?_⟩
  refine (map n j').injOn ?_ ?_ h
  · rw [source_eq]; exact (toBall_mem_ball_iff x').2 hx'
  · rw [source_eq]; exact (toBall_mem_ball_iff x).2 hx

variable {T : Type*} [TopologicalSpace T] [CompactSpace T] [T2Space T] {T₀ : Set T}

theorem diskCylinder_eq (m : ℕ) :
    (cubeBoundary m ×ˢ univ ∪ univ ×ˢ {0} : Set (Cube m × I)) = diskCylinder m := by
  ext ⟨x, t⟩
  simp only [diskCylinder, bottom, mem_union, mem_prod, mem_univ, and_true, true_and,
    mem_singleton_iff, mem_ofPred_eq]
  exact or_comm

end CW

end StableAdams.ArithmeticFractureSquare.Serre
