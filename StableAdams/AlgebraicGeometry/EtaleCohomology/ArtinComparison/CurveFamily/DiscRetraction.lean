module

public import StableAdams.AlgebraicGeometry.EtaleCohomology.ArtinComparison.SemialgebraicWindow.FiberExtension
public import Mathlib.Analysis.CStarAlgebra.Classes
public import Mathlib.Topology.Homotopy.Lifting
public import StableAdams.AlgebraicTopology.SimplicialSet.Homology.FieldCohomology
import Mathlib.Algebra.Order.Star.Real
import Mathlib.RingTheory.WittVector.IsPoly
import Mathlib.Tactic.Basify
import Mathlib.Tactic.ENatToNat
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.Linter.Style
import Mathlib.Tactic.ReduceModChar
import StableAdams.Topology.Covering.PuncturedPlane.Cohomology
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Retraction onto the preimage of a closed disc, for maps that are coverings at infinity

If `p : E → ℂ` restricts to a covering map over `{‖z‖ ≥ R}` (for instance a finite map from an affine
curve, off a disc containing the branch values), then `E` retracts onto `p⁻¹ D̄_R`. The retraction is the endpoint
of the lift (Mathlib `IsCoveringMap.liftHomotopy`) of the radial deformation of `{‖z‖ ≥ R}` onto the circle
`‖z‖ = R`, glued with the identity on `p⁻¹ D̄_R` (the radial path is constant on the circle, so its lift is too).
Hence any cohomology vanishing on `E` passes to `p⁻¹ D̄_R`, in the actual `ConstCoh` model.

* `discOut`, `discBase`, `discProj`: the part over `{‖z‖ ≥ R}`;
* `discRadial`: the radial deformation; `discLift`, `discLift_norm`, `discLift_boundary`;
* **`hasRetract_disc`**: `p⁻¹ D̄_R` is a retract of `E`;
* **`constCoh_disc_zero`**: vanishing of `H^m(E)` gives vanishing of `H^m(p⁻¹ D̄_R)`.
-/

noncomputable section

open Set Topology CategoryTheory unitInterval StableAdams.EtaleHomotopyType

namespace StableAdams.AlgebraicPermutativeCategories.HigherKilling

variable {E : TopCat.{0}} (p : E → ℂ) (R : ℝ)

/-- The part of `E` over `{‖z‖ ≥ R}`. -/
abbrev discOut : Type := {x : E // R ≤ ‖p x‖}

/-- The base `{‖z‖ ≥ R}`. -/
abbrev discBase : Type := {z : ℂ // R ≤ ‖z‖}

/-- The restriction of `p`. -/
def discProj (x : discOut p R) : discBase R := ⟨p x.1, x.2⟩

variable {p R}

lemma radial_norm {w : ℂ} (hR : 0 < R) (hw : R ≤ ‖w‖) (t : I) :
    ‖((((1 : ℝ) - t) + t * (R / ‖w‖) : ℝ) : ℂ) * w‖ = (1 - t) * ‖w‖ + t * R := by
  have hw0 : 0 < ‖w‖ := hR.trans_le hw
  have hc : 0 ≤ ((1 : ℝ) - t) + t * (R / ‖w‖) :=
    add_nonneg (sub_nonneg.2 t.2.2) (mul_nonneg t.2.1 (div_nonneg hR.le hw0.le))
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hc]
  field_simp

/-- The radial deformation of `{‖z‖ ≥ R}` onto the circle, pulled back to `discOut`. -/
def discRadial (hp : Continuous p) (hR : 0 < R) : C(I × discOut p R, discBase R) where
  toFun q := ⟨((((1 : ℝ) - q.1) + q.1 * (R / ‖p q.2.1‖) : ℝ) : ℂ) * p q.2.1, by
    rw [radial_norm hR q.2.2]
    nlinarith [q.1.2.1, q.1.2.2, q.2.2]⟩
  continuous_toFun := by
    refine Continuous.subtype_mk ?_ _
    have hpc : Continuous fun q : I × discOut p R => p q.2.1 := hp.comp (continuous_subtype_val.comp continuous_snd)
    have hn : Continuous fun q : I × discOut p R => ‖p q.2.1‖ := continuous_norm.comp hpc
    have ht : Continuous fun q : I × discOut p R => ((q.1 : I) : ℝ) := continuous_subtype_val.comp continuous_fst
    refine (Complex.continuous_ofReal.comp ?_).mul hpc
    refine (continuous_const.sub ht).add (ht.mul (continuous_const.div hn fun q => ?_))
    exact (hR.trans_le q.2.2).ne'

lemma discRadial_zero (hp : Continuous p) (hR : 0 < R) (x : discOut p R) :
    discRadial hp hR (0, x) = discProj p R (ContinuousMap.id _ x) := by
  apply Subtype.ext
  simp [discRadial, discProj]

variable (hcov : IsCoveringMap (discProj p R))

/-- The lifted deformation. -/
def discLift (hp : Continuous p) (hR : 0 < R) : C(I × discOut p R, discOut p R) :=
  hcov.liftHomotopy (discRadial hp hR) (ContinuousMap.id _) (discRadial_zero hp hR)

lemma discLift_norm (hp : Continuous p) (hR : 0 < R) (x : discOut p R) :
    ‖p (discLift hcov hp hR (1, x)).1‖ = R := by
  have h := congrFun (hcov.liftHomotopy_lifts (discRadial hp hR) (ContinuousMap.id _) (discRadial_zero hp hR)) (1, x)
  have h' : p (discLift hcov hp hR (1, x)).1 = ((discRadial hp hR) (1, x)).1 := congrArg Subtype.val h
  rw [h']
  show ‖((((1 : ℝ) - ((1 : I) : ℝ)) + ((1 : I) : ℝ) * (R / ‖p x.1‖) : ℝ) : ℂ) * p x.1‖ = R
  rw [radial_norm hR x.2]
  simp

lemma discLift_boundary (hp : Continuous p) (hR : 0 < R) (x : discOut p R) (hx : ‖p x.1‖ = R) :
    discLift hcov hp hR (1, x) = x := by
  let γ : C(I, discBase R) := (discRadial hp hR).comp ((ContinuousMap.id I).prodMk (ContinuousMap.const I x))
  have h0 : γ 0 = discProj p R x := discRadial_zero hp hR x
  have hγ := (hcov.eq_liftPath_iff (γ := γ) (e := x) (γ_0 := h0) (Γ := fun _ => x)).2
    ⟨continuous_const, funext fun t => Subtype.ext (by
      show p x.1 = ((((1 : ℝ) - t) + t * (R / ‖p x.1‖) : ℝ) : ℂ) * p x.1
      have h1 : R / ‖p x.1‖ = 1 := by rw [hx]; exact div_self hR.ne'
      rw [h1, mul_one, sub_add_cancel, Complex.ofReal_one, one_mul]), rfl⟩
  show (hcov.liftHomotopy (discRadial hp hR) (ContinuousMap.id _) (discRadial_zero hp hR)) (1, x) = x
  rw [IsCoveringMap.liftHomotopy_apply]
  exact (congrFun hγ 1).symm

include hcov in
/-- **`p⁻¹ D̄_R` is a retract of `E`.** -/
theorem hasRetract_disc (hp : Continuous p) (hR : 0 < R) :
    HasRetract {x : E | ‖p x‖ ≤ R} Set.univ := by
  classical
  let g : E → E := fun x => if h : R ≤ ‖p x‖ then (discLift hcov hp hR (1, ⟨x, h⟩)).1 else x
  have hg : ContinuousOn g {x | R ≤ ‖p x‖} := by
    rw [continuousOn_iff_continuous_domRestrict]
    have : ({x | R ≤ ‖p x‖} : Set E).domRestrict g = fun x => (discLift hcov hp hR (1, x)).1 := by
      funext x
      have hx : R ≤ ‖p x.1‖ := x.2
      simp only [Set.domRestrict_apply, g, hx, dite_true]
      rfl
    rw [this]
    exact continuous_subtype_val.comp ((discLift hcov hp hR).continuous.comp (Continuous.prodMk_right _))
  have hn : Continuous fun x : E => ‖p x‖ := continuous_norm.comp hp
  have hcont : Continuous fun x : E => if ‖p x‖ ≤ R then x else g x := by
    refine continuous_if_le hn continuous_const continuous_id.continuousOn hg fun x hx => ?_
    have h : R ≤ ‖p x‖ := hx.ge
    show x = g x
    simp only [g, h, dite_true]
    exact (congrArg Subtype.val (discLift_boundary hcov hp hR ⟨x, h⟩ hx)).symm
  have hmem : ∀ x : E, ‖p (if ‖p x‖ ≤ R then x else g x)‖ ≤ R := fun x => by
    split_ifs with h
    · exact h
    · have h' : R ≤ ‖p x‖ := (not_le.1 h).le
      simp only [g, h', dite_true]
      exact (discLift_norm hcov hp hR ⟨x, h'⟩).le
  refine ⟨Set.subset_univ _, ⟨fun x => ⟨if ‖p x.1‖ ≤ R then x.1 else g x.1, hmem x.1⟩,
    (hcont.comp continuous_subtype_val).subtype_mk _⟩, fun z => ?_⟩
  apply Subtype.ext
  show (if ‖p z.1‖ ≤ R then z.1 else g z.1) = z.1
  have hz : ‖p z.1‖ ≤ R := z.2
  simp only [hz, ite_true]

include hcov in
/-- **Cohomology vanishing on `E` passes to `p⁻¹ D̄_R`.** -/
theorem constCoh_disc_zero (k : Type) [Field k] (hp : Continuous p) (hR : 0 < R) {m : ℕ}
    (h0 : ∀ e : ConstCoh.H k (TopCat.toSSet.obj E) m, e = 0)
    (e : ConstCoh.H k (TopCat.toSSet.obj (TopCat.of {x : E | ‖p x‖ ≤ R})) m) : e = 0 := by
  obtain ⟨_, r, hr⟩ := hasRetract_disc hcov hp hR
  -- `E ≅ univ`, and the retraction factors the identity of `p⁻¹ D̄_R`
  let ι : TopCat.of {x : E | ‖p x‖ ≤ R} ⟶ E := inclU _
  let ρ : E ⟶ TopCat.of {x : E | ‖p x‖ ≤ R} := TopCat.ofHom ⟨fun x => r ⟨x, Set.mem_univ x⟩, by fun_prop⟩
  have hid : ι ≫ ρ = 𝟙 _ := by
    ext z
    exact congrArg Subtype.val (hr z)
  have : e = ConstCoh.Hmap k (TopCat.toSSet.map ι) m (ConstCoh.Hmap k (TopCat.toSSet.map ρ) m e) := by
    rw [← ConstCoh.Hmap_comp_apply, ← Functor.map_comp, hid, CategoryTheory.Functor.map_id, ConstCoh.Hmap_id]
    rfl
  rw [this, h0 (ConstCoh.Hmap k (TopCat.toSSet.map ρ) m e), map_zero]

end StableAdams.AlgebraicPermutativeCategories.HigherKilling
