module

public import StableAdams.AlgebraicGeometry.EtaleCohomology.ArtinComparison.CurveFamily.FiberwiseDiscRetraction
import Mathlib.RingTheory.WittVector.IsPoly
import Mathlib.Tactic.Basify
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.Linter.Style
import StableAdams.AlgebraicGeometry.EtaleCohomology.ArtinComparison.SemialgebraicWindow.RetractVanishing
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The fibrewise disc retraction is a deformation retraction

The lifted fibrewise radial homotopy, glued with
the identity on `{‖p‖ ≤ R}`, is a homotopy from the identity of `E` to the retraction, fixed on `{‖p‖ ≤ R}` (the
lift of a constant path is constant). So by `restrict_zero_of_retract` a class on `E` vanishing
on `{‖p‖ ≤ R}` vanishes on `E`: restriction onto the windowed family is injective as well as surjective.

* `famLift_const`: the lift is constant over the circle;
* `famHtpyFun`, `continuous_famHtpyFun`, `famHtpyFun_zero`, `famHtpyFun_one`;
* **`famDisc_restrict_zero`**.
-/

noncomputable section

open Set Topology CategoryTheory unitInterval StableAdams.EtaleHomotopyType

namespace StableAdams.AlgebraicPermutativeCategories.HigherKilling

variable {E : TopCat.{0}} {Y : Type} [TopologicalSpace Y] {p : E → ℂ} {s : E → Y} {R : ℝ}
  (hcov : IsCoveringMap (famProj p s R))

/-- The lift is constant at points over the circle. -/
lemma famLift_const (hp : Continuous p) (hs : Continuous s) (hR : 0 < R) (x : famOut p R)
    (hx : ‖p x.1‖ = R) (t : I) : famLift hcov hp hs hR (t, x) = x := by
  let γ : C(I, famBase (Y := Y) R) :=
    (famRadial hp hs hR).comp ((ContinuousMap.id I).prodMk (ContinuousMap.const I x))
  have h0 : γ 0 = famProj p s R x := famRadial_zero hp hs hR x
  have hγ := (hcov.eq_liftPath_iff (γ := γ) (e := x) (γ_0 := h0) (Γ := fun _ => x)).2
    ⟨continuous_const, funext fun t => Subtype.ext (by
      show (p x.1, s x.1) = (((((1 : ℝ) - t) + t * (R / ‖p x.1‖) : ℝ) : ℂ) * p x.1, s x.1)
      have h1 : R / ‖p x.1‖ = 1 := by rw [hx]; exact div_self hR.ne'
      rw [h1, mul_one, sub_add_cancel, Complex.ofReal_one, one_mul]), rfl⟩
  show (hcov.liftHomotopy (famRadial hp hs hR) (ContinuousMap.id _) (famRadial_zero hp hs hR)) (t, x) = x
  rw [IsCoveringMap.liftHomotopy_apply]
  exact (congrFun hγ t).symm

/-- The deformation. -/
def famHtpyFun (hp : Continuous p) (hs : Continuous s) (hR : 0 < R) (q : I × E) : E := by
  classical
  exact if ‖p q.2‖ ≤ R then q.2 else
    (if h : R ≤ ‖p q.2‖ then (famLift hcov hp hs hR (q.1, ⟨q.2, h⟩)).1 else q.2)

lemma continuous_famHtpyFun (hp : Continuous p) (hs : Continuous s) (hR : 0 < R) :
    Continuous (famHtpyFun hcov hp hs hR) := by
  classical
  let g : I × E → E := fun q => if h : R ≤ ‖p q.2‖ then (famLift hcov hp hs hR (q.1, ⟨q.2, h⟩)).1 else q.2
  have hg : ContinuousOn g {q | R ≤ ‖p q.2‖} := by
    rw [continuousOn_iff_continuous_domRestrict]
    have : ({q | R ≤ ‖p q.2‖} : Set (I × E)).domRestrict g =
        fun q => (famLift hcov hp hs hR (q.1.1, ⟨q.1.2, q.2⟩)).1 := by
      funext q
      have hq : R ≤ ‖p q.1.2‖ := q.2
      simp only [Set.domRestrict_apply, g, hq, dite_true]
    rw [this]
    refine continuous_subtype_val.comp ((famLift hcov hp hs hR).continuous.comp ?_)
    exact (continuous_fst.comp continuous_subtype_val).prodMk
      (Continuous.subtype_mk (continuous_snd.comp continuous_subtype_val) _)
  have hn : Continuous fun q : I × E => ‖p q.2‖ := continuous_norm.comp (hp.comp continuous_snd)
  have : famHtpyFun hcov hp hs hR = fun q : I × E => if ‖p q.2‖ ≤ R then q.2 else g q := rfl
  rw [this]
  refine continuous_if_le hn continuous_const continuous_snd.continuousOn hg fun q hq => ?_
  have h : R ≤ ‖p q.2‖ := hq.ge
  show q.2 = g q
  simp only [g, h, dite_true]
  exact (congrArg Subtype.val (famLift_const hcov hp hs hR ⟨q.2, h⟩ hq q.1)).symm

lemma famHtpyFun_zero (hp : Continuous p) (hs : Continuous s) (hR : 0 < R) (x : E) :
    famHtpyFun hcov hp hs hR (0, x) = x := by
  classical
  unfold famHtpyFun
  split_ifs with h1 h2
  · rfl
  · exact congrArg Subtype.val
      (hcov.liftHomotopy_zero (famRadial hp hs hR) (ContinuousMap.id _) (famRadial_zero hp hs hR) ⟨x, h2⟩)
  · rfl

lemma famHtpyFun_one (hp : Continuous p) (hs : Continuous s) (hR : 0 < R) (x : E) :
    famHtpyFun hcov hp hs hR (1, x) = famRetrFun hcov hp hs hR x := by
  rw [famRetrFun_eq]
  rfl

include hcov in
/-- **Restriction onto the windowed family is injective**: a class on `E` vanishing on `{‖p‖ ≤ R}` vanishes. -/
theorem famDisc_restrict_zero (k : Type) [Field k] (hp : Continuous p) (hs : Continuous s) (hR : 0 < R) {m : ℕ}
    (c : ConstCoh.H k (TopCat.toSSet.obj E) m)
    (hc : ConstCoh.Hmap k (TopCat.toSSet.map (inclU {x : E | ‖p x‖ ≤ R})) m c = 0) : c = 0 := by
  have hAN : {x : E | ‖p x‖ ≤ R} ⊆ (Set.univ : Set E) := Set.subset_univ _
  let r : C((Set.univ : Set E), {x : E | ‖p x‖ ≤ R}) :=
    ⟨fun x => ⟨famRetrFun hcov hp hs hR x.1, (famRetrFun_mem hcov hp hs hR x.1).1⟩,
      ((continuous_famRetrFun hcov hp hs hR).comp continuous_subtype_val).subtype_mk _⟩
  have hr : ∀ a : {x : E | ‖p x‖ ≤ R}, r (Set.inclusion hAN a) = a := fun a => by
    apply Subtype.ext
    show famRetrFun hcov hp hs hR a.1 = a.1
    have ha : ‖p a.1‖ ≤ R := a.2
    rw [famRetrFun_eq]
    simp only [ha, ite_true]
  let Hm : ContinuousMap.Homotopy (ContinuousMap.id (Set.univ : Set E))
      ((⟨Set.inclusion hAN, continuous_inclusion hAN⟩ : C({x : E | ‖p x‖ ≤ R}, (Set.univ : Set E))).comp r) :=
    { toFun := fun q => ⟨famHtpyFun hcov hp hs hR (q.1, q.2.1), Set.mem_univ _⟩
      continuous_toFun := ((continuous_famHtpyFun hcov hp hs hR).comp
        (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))).subtype_mk _
      map_zero_left := fun x => Subtype.ext (famHtpyFun_zero hcov hp hs hR x.1)
      map_one_left := fun x => Subtype.ext (famHtpyFun_one hcov hp hs hR x.1) }
  have hU := restrict_zero_of_retract hAN k r hr Hm m c hc
  let φ := TopCat.isoOfHomeo (X := TopCat.of (Set.univ : Set E)) (Y := E) (Homeomorph.Set.univ E)
  have hφ : φ.hom = inclU (Set.univ : Set E) := rfl
  apply (ConstCoh.Hmap_bijective_of_isIso k (TopCat.toSSet.map φ.hom) m).1
  rw [map_zero, hφ]
  exact hU

end StableAdams.AlgebraicPermutativeCategories.HigherKilling
