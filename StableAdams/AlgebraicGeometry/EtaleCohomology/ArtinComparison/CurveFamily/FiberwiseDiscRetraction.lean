module

public import Mathlib.Topology.Homotopy.Lifting
public import StableAdams.AlgebraicGeometry.EtaleCohomology.ArtinComparison.SemialgebraicWindow.FiberExtension
public import StableAdams.Topology.Covering.PuncturedPlane.Cohomology
import Mathlib.Algebra.Order.Star.Real
import Mathlib.RingTheory.WittVector.IsPoly
import Mathlib.Tactic.Basify
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.Linter.Style
import Mathlib.Tactic.ReduceModChar
import StableAdams.AlgebraicGeometry.EtaleCohomology.ArtinComparison.CurveFamily.FiniteStalkDegreeOne
import StableAdams.AlgebraicGeometry.EtaleCohomology.ArtinComparison.CurveFamily.DiscRetraction
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Fibrewise disc retraction for families that are coverings at infinity

The family version of `hasRetract_disc`: let `p : E → ℂ` and `s : E → Y` be
continuous with `(p, s)` a covering map over `{(z, y) | ‖z‖ ≥ R}` (for a curve family finite over `ℂ × Y` with branch
values bounded by `R` over `Y`). The fibrewise radial deformation of `{‖z‖ ≥ R} × Y` onto `{‖z‖ = R} × Y` (which
does not move the base coordinate) lifts (Mathlib `IsCoveringMap.liftHomotopy`), and its endpoint glued with the
identity retracts `E` onto `{‖p‖ ≤ R}` compatibly with `s`. This removes the `x₀`-window from the curve-family
germ statements: restriction onto the window is onto.

* `famOut`, `famBase`, `famProj`, `famRadial`, `famLift`;
* `famLift_norm`, `famLift_boundary`, `famLift_base`;
* **`hasRetract_famDisc`**: the retraction `famRetrFun`, which preserves `s` (`famRetrFun_mem`);
* **`restrict_surj_famDisc`**: restriction onto the window is onto.
-/

noncomputable section

open Set Topology CategoryTheory unitInterval StableAdams.EtaleHomotopyType

namespace StableAdams.AlgebraicPermutativeCategories.HigherKilling

variable {E : TopCat.{0}} {Y : Type} [TopologicalSpace Y] (p : E → ℂ) (s : E → Y) (R : ℝ)

/-- The part of `E` over `{‖z‖ ≥ R}`. -/
abbrev famOut : Type := {x : E // R ≤ ‖p x‖}

/-- The base `{(z, y) | ‖z‖ ≥ R}`. -/
abbrev famBase : Type := {w : ℂ × Y // R ≤ ‖w.1‖}

/-- The restriction of `(p, s)`. -/
def famProj (x : famOut p R) : famBase (Y := Y) R := ⟨(p x.1, s x.1), x.2⟩

variable {p s R}

/-- The fibrewise radial deformation. -/
def famRadial (hp : Continuous p) (hs : Continuous s) (hR : 0 < R) : C(I × famOut p R, famBase (Y := Y) R) where
  toFun q := ⟨(((((1 : ℝ) - q.1) + q.1 * (R / ‖p q.2.1‖) : ℝ) : ℂ) * p q.2.1, s q.2.1), by
    show R ≤ ‖((((1 : ℝ) - q.1) + q.1 * (R / ‖p q.2.1‖) : ℝ) : ℂ) * p q.2.1‖
    rw [radial_norm hR q.2.2]
    nlinarith [q.1.2.1, q.1.2.2, q.2.2]⟩
  continuous_toFun := by
    refine Continuous.subtype_mk ?_ _
    have hpc : Continuous fun q : I × famOut p R => p q.2.1 := hp.comp (continuous_subtype_val.comp continuous_snd)
    have hn : Continuous fun q : I × famOut p R => ‖p q.2.1‖ := continuous_norm.comp hpc
    have ht : Continuous fun q : I × famOut p R => ((q.1 : I) : ℝ) := continuous_subtype_val.comp continuous_fst
    refine Continuous.prodMk ?_ (hs.comp (continuous_subtype_val.comp continuous_snd))
    refine (Complex.continuous_ofReal.comp ?_).mul hpc
    refine (continuous_const.sub ht).add (ht.mul (continuous_const.div hn fun q => ?_))
    exact (hR.trans_le q.2.2).ne'

lemma famRadial_zero (hp : Continuous p) (hs : Continuous s) (hR : 0 < R) (x : famOut p R) :
    famRadial hp hs hR (0, x) = famProj p s R (ContinuousMap.id _ x) := by
  apply Subtype.ext
  simp [famRadial, famProj]

variable (hcov : IsCoveringMap (famProj p s R))

/-- The lifted deformation. -/
def famLift (hp : Continuous p) (hs : Continuous s) (hR : 0 < R) : C(I × famOut p R, famOut p R) :=
  hcov.liftHomotopy (famRadial hp hs hR) (ContinuousMap.id _) (famRadial_zero hp hs hR)

lemma famLift_proj (hp : Continuous p) (hs : Continuous s) (hR : 0 < R) (x : famOut p R) :
    famProj p s R (famLift hcov hp hs hR (1, x)) = famRadial hp hs hR (1, x) :=
  congrFun (hcov.liftHomotopy_lifts (famRadial hp hs hR) (ContinuousMap.id _) (famRadial_zero hp hs hR)) (1, x)

lemma famLift_norm (hp : Continuous p) (hs : Continuous s) (hR : 0 < R) (x : famOut p R) :
    ‖p (famLift hcov hp hs hR (1, x)).1‖ = R := by
  have h' : p (famLift hcov hp hs hR (1, x)).1 = ((famRadial hp hs hR) (1, x)).1.1 :=
    congrArg (fun w : famBase (Y := Y) R => w.1.1) (famLift_proj hcov hp hs hR x)
  rw [h']
  show ‖((((1 : ℝ) - ((1 : I) : ℝ)) + ((1 : I) : ℝ) * (R / ‖p x.1‖) : ℝ) : ℂ) * p x.1‖ = R
  rw [radial_norm hR x.2]
  simp

lemma famLift_base (hp : Continuous p) (hs : Continuous s) (hR : 0 < R) (x : famOut p R) :
    s (famLift hcov hp hs hR (1, x)).1 = s x.1 :=
  congrArg (fun w : famBase (Y := Y) R => w.1.2) (famLift_proj hcov hp hs hR x)

lemma famLift_boundary (hp : Continuous p) (hs : Continuous s) (hR : 0 < R) (x : famOut p R)
    (hx : ‖p x.1‖ = R) : famLift hcov hp hs hR (1, x) = x := by
  let γ : C(I, famBase (Y := Y) R) :=
    (famRadial hp hs hR).comp ((ContinuousMap.id I).prodMk (ContinuousMap.const I x))
  have h0 : γ 0 = famProj p s R x := famRadial_zero hp hs hR x
  have hγ := (hcov.eq_liftPath_iff (γ := γ) (e := x) (γ_0 := h0) (Γ := fun _ => x)).2
    ⟨continuous_const, funext fun t => Subtype.ext (by
      show (p x.1, s x.1) = (((((1 : ℝ) - t) + t * (R / ‖p x.1‖) : ℝ) : ℂ) * p x.1, s x.1)
      have h1 : R / ‖p x.1‖ = 1 := by rw [hx]; exact div_self hR.ne'
      rw [h1, mul_one, sub_add_cancel, Complex.ofReal_one, one_mul]), rfl⟩
  show (hcov.liftHomotopy (famRadial hp hs hR) (ContinuousMap.id _) (famRadial_zero hp hs hR)) (1, x) = x
  rw [IsCoveringMap.liftHomotopy_apply]
  exact (congrFun hγ 1).symm

/-- The retraction map. -/
def famRetrFun (hp : Continuous p) (hs : Continuous s) (hR : 0 < R) (x : E) : E := by
  classical
  exact if h : R ≤ ‖p x‖ then (if ‖p x‖ ≤ R then x else (famLift hcov hp hs hR (1, ⟨x, h⟩)).1) else x

lemma famRetrFun_eq (hp : Continuous p) (hs : Continuous s) (hR : 0 < R) (x : E) :
    famRetrFun hcov hp hs hR x =
      if ‖p x‖ ≤ R then x else
        (if h : R ≤ ‖p x‖ then (famLift hcov hp hs hR (1, ⟨x, h⟩)).1 else x) := by
  classical
  unfold famRetrFun
  by_cases h1 : R ≤ ‖p x‖ <;> by_cases h2 : ‖p x‖ ≤ R <;> simp [h1, h2]

lemma continuous_famRetrFun (hp : Continuous p) (hs : Continuous s) (hR : 0 < R) :
    Continuous (famRetrFun hcov hp hs hR) := by
  classical
  let g : E → E := fun x => if h : R ≤ ‖p x‖ then (famLift hcov hp hs hR (1, ⟨x, h⟩)).1 else x
  have hg : ContinuousOn g {x | R ≤ ‖p x‖} := by
    rw [continuousOn_iff_continuous_domRestrict]
    have : ({x | R ≤ ‖p x‖} : Set E).domRestrict g = fun x => (famLift hcov hp hs hR (1, x)).1 := by
      funext x
      have hx : R ≤ ‖p x.1‖ := x.2
      simp only [Set.domRestrict_apply, g, hx, dite_true]
      rfl
    rw [this]
    exact continuous_subtype_val.comp ((famLift hcov hp hs hR).continuous.comp (Continuous.prodMk_right _))
  have hn : Continuous fun x : E => ‖p x‖ := continuous_norm.comp hp
  have hcont : Continuous fun x : E => if ‖p x‖ ≤ R then x else g x := by
    refine continuous_if_le hn continuous_const continuous_id.continuousOn hg fun x hx => ?_
    have h : R ≤ ‖p x‖ := hx.ge
    show x = g x
    simp only [g, h, dite_true]
    exact (congrArg Subtype.val (famLift_boundary hcov hp hs hR ⟨x, h⟩ hx)).symm
  have : famRetrFun hcov hp hs hR = fun x : E => if ‖p x‖ ≤ R then x else g x := by
    funext x; rw [famRetrFun_eq]
  rw [this]
  exact hcont

lemma famRetrFun_mem (hp : Continuous p) (hs : Continuous s) (hR : 0 < R) (x : E) :
    ‖p (famRetrFun hcov hp hs hR x)‖ ≤ R ∧ s (famRetrFun hcov hp hs hR x) = s x := by
  rw [famRetrFun_eq]
  split_ifs with h h'
  · exact ⟨h, rfl⟩
  · exact ⟨(famLift_norm hcov hp hs hR ⟨x, h'⟩).le, famLift_base hcov hp hs hR ⟨x, h'⟩⟩
  · exact absurd (not_le.1 h).le h'

include hcov in
/-- **`{‖p‖ ≤ R}` is a retract of `E`.** -/
theorem hasRetract_famDisc (hp : Continuous p) (hs : Continuous s) (hR : 0 < R) :
    HasRetract {x : E | ‖p x‖ ≤ R} Set.univ := by
  refine ⟨Set.subset_univ _, ⟨fun x => ⟨famRetrFun hcov hp hs hR x.1, (famRetrFun_mem hcov hp hs hR x.1).1⟩,
    ((continuous_famRetrFun hcov hp hs hR).comp continuous_subtype_val).subtype_mk _⟩, fun z => ?_⟩
  apply Subtype.ext
  show famRetrFun hcov hp hs hR z.1 = z.1
  have hz : ‖p z.1‖ ≤ R := z.2
  rw [famRetrFun_eq]
  simp only [hz, ite_true]

include hcov in
/-- **Restriction onto the windowed family is onto.** -/
theorem restrict_surj_famDisc (k : Type) [Field k] (hp : Continuous p) (hs : Continuous s) (hR : 0 < R) (m : ℕ) :
    Function.Surjective (ConstCoh.Hmap k (TopCat.toSSet.map (inclU {x : E | ‖p x‖ ≤ R})) m) :=
  restrict_surj_of_retract_univ k (hasRetract_famDisc hcov hp hs hR) m

end StableAdams.AlgebraicPermutativeCategories.HigherKilling
