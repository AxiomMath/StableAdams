module

public import StableAdams.AlgebraicTopology.AdamsConjecture.DiskModel.ConeProduct.SmashHomotopy
import all StableAdams.Topology.Category.CGWH.Smash.FiniteHomotopyInvariance
import all StableAdams.Topology.Category.CGWH.Smash.Finite
import all Mathlib.Analysis.Complex.Norm
import all Mathlib.Basic.Complex.Basic
import all Mathlib.Basic.Real.Basic
import all Mathlib.Topology.Compactness.CompactlyCoherentSpace
import all Mathlib.Topology.Defs.Filter
import all Mathlib.Util.Notation3
import all TauCeti.Topology.PathSpace.Moore
import all Mathlib.Lean.Elab.Term
import all Mathlib.Lean.PrettyPrinter.Delaborator
import Mathlib.Tactic.Basify
import Mathlib.Tactic.ENatToNat
import Mathlib.Tactic.TypeStar

@[expose] public section

/-!
# The realized literal `τ̃ : |E^{m+1}| → |D^{m+1}|` is a homotopy equivalence

* `radO`, `kap`, **`kapHomeo`**: `⋀_{j ≤ m} (ℂ)⁺ ≃ₜ (ℂ^{m+1})⁺` (the σ = 1 instance of `smashF` on spheres;
  a continuous bijection from a compact k-smash to a Hausdorff space);
* `sE`, `HE`: the section and based deformation of a factor `Cone (ℂ ∖ 0 ↪ ℂ)` (`sphSec`, `coneHtpy`);
  **`smashCE`**: `⋀ cE` is a homotopy equivalence (`finite_pointed_smash_homotopy_invariance`);
* **`tauHtpy_one`**: at `σ = 1` the homotopy `tauHtpy` is `κ ∘ ⋀ cE`; `eHE`: `|E^{m+1}| ≃ₕ (ℂ^{m+1})⁺` (`EReal`, `⋀ cE`, `κ`);
* **`tauDE`**: the homotopy `h_D ∘ τ̃ ≃ h_E`; `heOfHomotopic` (generic); **`tauXrHE`**: the realized literal
  `τ̃ = fXr sphereTauHom` on objects is a homotopy equivalence (`tauXrHE_toFun`).
-/

open Topology Filter unitInterval CompactCoherentification StableAdams.AlgebraicPermutativeCategories ContinuousMap
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite GradedPermCat StableAdams.ArithmeticFractureSquare.CompactTest
open StableAdams.SimplicialSpaceRealization (MCone mcBase mcA mcU mcMk)

noncomputable section

namespace StableAdams.ArithmeticFractureSquare.DiskSphere

/-- A radial coordinate on `W⁺`: `∞ ↦ 0`, `w ↦ 1 / (1 + ‖w‖)`. -/
def radO {W : Type*} [NormedAddCommGroup W] (q : OnePoint W) : I :=
  OnePoint.elim q 0 fun w => ⟨1 / (1 + ‖w‖), by positivity,
    (div_le_one (by positivity)).2 (by linarith [norm_nonneg w])⟩

lemma continuous_radO {W : Type*} [NormedAddCommGroup W] [ProperSpace W] : Continuous (radO (W := W)) := by
  rw [continuous_iff_continuousAt]
  intro q
  induction q using OnePoint.rec with
  | infty =>
    rw [OnePoint.continuousAt_infty]
    intro S hS
    obtain ⟨ε, hε, hεS⟩ := Metric.mem_nhds_iff.1 hS
    refine ⟨Metric.closedBall 0 (1 / ε), Metric.isClosed_closedBall, isCompact_closedBall _ _, fun w hw => ?_⟩
    apply hεS
    have hw' : 1 / ε < ‖w‖ := by simpa using hw
    show dist (radO (w : OnePoint W)) (0 : I) < ε
    rw [Subtype.dist_eq]
    show dist (1 / (1 + ‖w‖)) 0 < ε
    rw [Real.dist_eq, sub_zero, abs_of_pos (by have := norm_nonneg w; positivity)]
    rw [div_lt_iff₀ (by have := norm_nonneg w; positivity)]
    rw [div_lt_iff₀ hε] at hw'
    nlinarith
  | coe w =>
    rw [ContinuousAt, OnePoint.nhds_coe_eq, Filter.tendsto_map'_iff]
    have : Continuous fun w : W => (⟨1 / (1 + ‖w‖), by positivity,
        (div_le_one (by positivity)).2 (by linarith [norm_nonneg w])⟩ : I) :=
      Continuous.subtype_mk (continuous_const.div (continuous_const.add continuous_norm) fun w =>
        (show (0 : ℝ) < 1 + ‖w‖ by have := norm_nonneg w; positivity).ne') _
    exact this.continuousAt

lemma radO_eq_zero {W : Type*} [NormedAddCommGroup W] (q : OnePoint W) : (radO q : ℝ) = 0 ↔ q = OnePoint.infty := by
  induction q using OnePoint.rec with
  | infty => exact ⟨fun _ => rfl, fun _ => rfl⟩
  | coe w =>
    refine ⟨fun h => absurd h ?_, fun h => absurd h (OnePoint.coe_ne_infty w)⟩
    show (1 / (1 + ‖w‖) : ℝ) ≠ 0
    have := norm_nonneg w; positivity

variable (m : ℕ)

/-- The k-product smash of the spheres `(ℂ)⁺`. -/
abbrev SphSm : Type := KSmash (fun _ : Fin (m + 1) => OnePoint (Fin 1 → ℂ)) (fun _ => OnePoint.infty)

/-- **The smash `⋀_{j ≤ m} (ℂ)⁺ → (ℂ^{m+1})⁺`**: a tuple with an `∞` goes to `∞`, a finite tuple to itself. -/
def kap : C(SphSm m, OnePoint (Fin (m + 1) → ℂ)) :=
  (smashF (ContinuousMap.id _) ⟨radO, continuous_radO⟩ (fun q h => (radO_eq_zero q).1 h)
    (fun q h hq => h ((radO_eq_zero q).2 hq)) ((radO_eq_zero _).2 rfl)).comp
    ⟨fun q => (q, 1), continuous_id.prodMk continuous_const⟩

lemma kap_mk (a : Fin (m + 1) → OnePoint (Fin 1 → ℂ)) :
    kap m (KSmash.mk _ _ a) = htpyF (ContinuousMap.id _) ⟨radO, continuous_radO⟩ (a, 1) := (rfl)

lemma kap_mk_of_infty {a : Fin (m + 1) → OnePoint (Fin 1 → ℂ)} (h : ∃ j, a j = OnePoint.infty) :
    kap m (KSmash.mk _ _ a) = OnePoint.infty := by
  obtain ⟨j, hj⟩ := h
  exact htpyF_of_zero _ _ ⟨j, (radO_eq_zero _).2 hj⟩

lemma kap_mk_of_fin (w : Fin (m + 1) → Fin 1 → ℂ) :
    kap m (KSmash.mk _ _ fun k => (w k : OnePoint (Fin 1 → ℂ))) = ↑(fun k => w k 0) := by
  rw [kap_mk, htpyF_one _ _ fun j h => OnePoint.coe_ne_infty _ ((radO_eq_zero _).1 h)]
  rfl

lemma ksmash_mk_surj (q : SphSm m) : ∃ a, KSmash.mk _ _ a = q := by
  induction q using Quotient.ind with
  | _ z => exact ⟨(CompactCoherentification.mk _).symm z, by
      show Quotient.mk _ (CompactCoherentification.mk _ ((CompactCoherentification.mk _).symm z)) = _
      rw [Equiv.apply_symm_apply]⟩

lemma fin_cases_tuple (a : Fin (m + 1) → OnePoint (Fin 1 → ℂ)) :
    (∃ j, a j = OnePoint.infty) ∨ ∃ w : Fin (m + 1) → Fin 1 → ℂ, a = fun k => (w k : OnePoint _) := by
  by_cases h : ∃ j, a j = OnePoint.infty
  · exact Or.inl h
  · right
    push Not at h
    refine ⟨fun k => finPt (a k), funext fun k => ?_⟩
    show a k = ((finPt (a k) : Fin 1 → ℂ) : OnePoint _)
    induction hk : a k using OnePoint.rec with
    | infty => exact absurd hk (h k)
    | coe w => rfl

theorem kap_bijective : Function.Bijective (kap m) := by
  constructor
  · intro q q' hqq'
    obtain ⟨a, rfl⟩ := ksmash_mk_surj m q
    obtain ⟨b, rfl⟩ := ksmash_mk_surj m q'
    rcases fin_cases_tuple m a with ha | ⟨w, rfl⟩ <;> rcases fin_cases_tuple m b with hb | ⟨w', rfl⟩
    · obtain ⟨i, hi⟩ := ha
      obtain ⟨j, hj⟩ := hb
      exact Quotient.sound (Or.inr ⟨⟨i, by simpa using hi⟩, ⟨j, by simpa using hj⟩⟩)
    · rw [kap_mk_of_infty m ha, kap_mk_of_fin] at hqq'
      exact absurd hqq'.symm (OnePoint.coe_ne_infty _)
    · rw [kap_mk_of_infty m hb, kap_mk_of_fin] at hqq'
      exact absurd hqq' (OnePoint.coe_ne_infty _)
    · rw [kap_mk_of_fin, kap_mk_of_fin] at hqq'
      have h := OnePoint.coe_injective hqq'
      have : w = w' := funext fun k => funext fun i => by
        rw [Fin.fin_one_eq_zero i]; exact congrFun h k
      rw [this]
  · intro p
    induction p using OnePoint.rec with
    | infty => exact ⟨KSmash.mk _ _ fun _ => OnePoint.infty, kap_mk_of_infty m ⟨0, rfl⟩⟩
    | coe v => exact ⟨KSmash.mk _ _ fun k => ((fun _ => v k : Fin 1 → ℂ) : OnePoint _), kap_mk_of_fin m _⟩

instance : CompactSpace (SphSm m) := by
  have : CompactlyCoherentSpace (Fin (m + 1) → OnePoint (Fin 1 → ℂ)) := inferInstance
  exact (kSmashHomeomorph _ _).symm.compactSpace

/-- **`⋀_{j ≤ m} (ℂ)⁺ ≃ₜ (ℂ^{m+1})⁺`** (continuous bijection from a compact space to a Hausdorff space). -/
def kapHomeo : SphSm m ≃ₜ OnePoint (Fin (m + 1) → ℂ) :=
  (kap m).continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective _ (kap_bijective m))

theorem kapHomeo_apply (q : SphSm m) : kapHomeo m q = kap m q := rfl

/-! ### A map homotopic to a homotopy equivalence (generic) -/

/-- If `d ∘ f ≃ e` with `d`, `e` homotopy equivalences, then `f` is a homotopy equivalence (forward map `f`). -/
def heOfHomotopic {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    (f : C(X, Y)) (d : ContinuousMap.HomotopyEquiv Y Z) (e : ContinuousMap.HomotopyEquiv X Z)
    (h : (d.toFun.comp f).Homotopic e.toFun) : ContinuousMap.HomotopyEquiv X Y where
  toFun := f
  invFun := e.invFun.comp d.toFun
  left_inv := (Homotopic.comp (Homotopic.refl e.invFun) h).trans e.left_inv
  right_inv := by
    have h1 : (f.comp (e.invFun.comp d.toFun)).Homotopic
        ((d.invFun.comp d.toFun).comp (f.comp (e.invFun.comp d.toFun))) := by
      have := Homotopic.comp d.left_inv.symm (Homotopic.refl (f.comp (e.invFun.comp d.toFun)))
      rwa [ContinuousMap.id_comp] at this
    have h2 : ((d.invFun.comp d.toFun).comp (f.comp (e.invFun.comp d.toFun))).Homotopic
        (d.invFun.comp ((e.toFun.comp e.invFun).comp d.toFun)) :=
      Homotopic.comp (Homotopic.refl d.invFun) (Homotopic.comp h (Homotopic.refl (e.invFun.comp d.toFun)))
    have h3 : (d.invFun.comp ((e.toFun.comp e.invFun).comp d.toFun)).Homotopic (d.invFun.comp d.toFun) :=
      Homotopic.comp (Homotopic.refl d.invFun) (Homotopic.comp e.right_inv (Homotopic.refl d.toFun))
    exact ((h1.trans h2).trans h3).trans d.left_inv

theorem heOfHomotopic_toFun {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    (f : C(X, Y)) (d : ContinuousMap.HomotopyEquiv Y Z) (e : ContinuousMap.HomotopyEquiv X Z)
    (h : (d.toFun.comp f).Homotopic e.toFun) : (heOfHomotopic f d e h).toFun = f := rfl

/-! ### The smash of the factor maps `cE` is a homotopy equivalence -/

/-- The section of a factor: `(ℂ)⁺ → Cone (ℂ ∖ 0 ↪ ℂ)`. -/
def sE : C(OnePoint (Fin 1 → ℂ), Cone (punctIncl 1)) :=
  ⟨fun y => mconeHomeo (punctIncl 1) (sphSec (n := 1) y),
    (mconeHomeo (punctIncl 1)).continuous.comp (sphSec (n := 1)).continuous⟩

/-- The based deformation of a factor (`coneHtpy`, transported). -/
def HE : C(Cone (punctIncl 1) × I, Cone (punctIncl 1)) :=
  ⟨fun p => mconeHomeo (punctIncl 1) (coneHtpy (n := 1) (p.2, (mconeHomeo (punctIncl 1)).symm p.1)),
    (mconeHomeo (punctIncl 1)).continuous.comp ((coneHtpy (n := 1)).continuous.comp
      (continuous_snd.prodMk ((mconeHomeo (punctIncl 1)).symm.continuous.comp continuous_fst)))⟩

lemma cE_tip : cE (Cone.tip (punctIncl 1)) = OnePoint.infty := by
  show coneSph (n := 1) ((mconeHomeo (punctIncl 1)).symm (mconeHomeo (punctIncl 1) mcBase)) = _
  rw [Homeomorph.symm_apply_apply]; rfl

lemma sE_infty : sE OnePoint.infty = Cone.tip (punctIncl 1) := rfl

lemma HE_zero (x : Cone (punctIncl 1)) : HE (x, 0) = x := by
  have e := (coneHtpy (n := 1)).apply_zero ((mconeHomeo (punctIncl 1)).symm x)
  exact (congrArg (mconeHomeo (punctIncl 1)) e).trans ((mconeHomeo (punctIncl 1)).apply_symm_apply x)

lemma HE_one (x : Cone (punctIncl 1)) : HE (x, 1) = sE (cE x) := by
  have e := (coneHtpy (n := 1)).apply_one ((mconeHomeo (punctIncl 1)).symm x)
  exact congrArg (mconeHomeo (punctIncl 1)) e

lemma HE_tip (t : I) : HE (Cone.tip (punctIncl 1), t) = Cone.tip (punctIncl 1) := by
  show mconeHomeo (punctIncl 1) (coneHtpy (n := 1) (t, (mconeHomeo (punctIncl 1)).symm (mconeHomeo (punctIncl 1) mcBase))) = _
  rw [Homeomorph.symm_apply_apply]; rfl

lemma cE_sE (y : OnePoint (Fin 1 → ℂ)) : cE (sE y) = y := by
  exact (congrArg (coneSph (n := 1)) ((mconeHomeo (punctIncl 1)).symm_apply_apply (sphSec (n := 1) y))).trans
    (coneSph_sphSec y)

/-- **The smash `⋀ cE : ⋀ Cone (ℂ ∖ 0 ↪ ℂ) → ⋀ (ℂ)⁺` is a homotopy equivalence.** -/
def smashCE : ContinuousMap.HomotopyEquiv (KSmash (fun _ : Fin (m + 1) => Cone (punctIncl 1)) (fun _ => Cone.tip _))
    (SphSm m) := by
  have key := SmashHtpy.finite_pointed_smash_homotopy_invariance (fun _ : Fin (m + 1) => cE) (fun _ => cE_tip)
    (fun _ => sE) (fun _ => sE_infty) (fun _ => HE) (fun _ x => HE_zero x) (fun _ x => HE_one x) (fun _ t => HE_tip t)
    (fun _ => ⟨Prod.fst, continuous_fst⟩) (fun _ _ => rfl) (fun _ y => (cE_sE y).symm) (fun _ _ => rfl)
  refine ⟨SmashHtpy.smashMap _ _ (fun _ => cE) (fun _ => cE_tip), SmashHtpy.smashMap _ _ (fun _ => sE) (fun _ => sE_infty),
    ?_, ?_⟩
  · obtain ⟨Θ, h0, h1, -, -⟩ := key.2.2.1
    refine ⟨(⟨⟨fun p => Θ (p.2, p.1), Θ.continuous.comp (continuous_snd.prodMk continuous_fst)⟩,
      fun q => h0 q, fun q => h1 q⟩ : ContinuousMap.Homotopy (ContinuousMap.id _) _).symm⟩
  · obtain ⟨Θ, h0, h1, -, -⟩ := key.2.2.2
    refine ⟨(⟨⟨fun p => Θ (p.2, p.1), Θ.continuous.comp (continuous_snd.prodMk continuous_fst)⟩,
      fun q => h0 q, fun q => h1 q⟩ : ContinuousMap.Homotopy (ContinuousMap.id _) _).symm⟩

/-! ### The endpoint `σ = 1` and the homotopy equivalence `τ̃ : |E^{m+1}| ≃ₕ |D^{m+1}|` -/

lemma kmk_surj {ι : Type} {Y : ι → Type} [∀ i, TopologicalSpace (Y i)] {y₀ : ∀ i, Y i} (q : KSmash Y y₀) :
    ∃ a, KSmash.mk Y y₀ a = q := by
  induction q using Quotient.ind with
  | _ z => exact ⟨(CompactCoherentification.mk _).symm z, by
      show Quotient.mk _ (CompactCoherentification.mk _ ((CompactCoherentification.mk _).symm z)) = _
      rw [Equiv.apply_symm_apply]⟩

/-- **At `σ = 1` the homotopy is `κ ∘ ⋀ cE`.** -/
theorem tauHtpy_one (q : KSmash (fun _ : Fin (m + 1) => Cone (punctIncl 1)) (fun _ => Cone.tip _)) :
    tauHtpy m (q, 1) = kap m ((smashCE m).toFun q) := by
  obtain ⟨a, rfl⟩ := kmk_surj q
  show htpyF cE rE (a, 1) = htpyF (ContinuousMap.id _) ⟨radO, continuous_radO⟩ (fun j => cE (a j), 1)
  by_cases h : ∃ j, (rE (a j) : ℝ) = 0
  · obtain ⟨j, hj⟩ := h
    rw [htpyF_of_zero _ _ ⟨j, hj⟩, htpyF_of_zero _ _ ⟨j, (radO_eq_zero _).2 (coneSph_of_rad_zero _ hj)⟩]
  · push Not at h
    rw [htpyF_one _ _ h, htpyF_one _ _ fun j hj => coneSph_ne_of_rad _ (h j) ((radO_eq_zero _).1 hj)]
    rfl

/-- The E-side homotopy equivalence `|E^{m+1}(ℂ)^{an}| ≃ₕ (ℂ^{m+1})⁺`: `EReal`, `⋀ cE`, `κ`. -/
def eHE : ContinuousMap.HomotopyEquiv (enBlock.Xr (m + 1)) (OnePoint (Fin (m + 1) → ℂ)) :=
  (EReal m).toHomotopyEquiv.trans ((smashCE m).trans (kapHomeo m).toHomotopyEquiv)

/-- The realized literal `τ̃` on objects, as a continuous map. -/
def tauXr : C(enBlock.Xr (m + 1), dglBlock.Xr (m + 1)) :=
  ⟨BlockPres.fXr (sphereTauHom SpecC) enBlock dglBlock (m + 1), BlockPres.continuous_fXr _ _⟩

/-- **The homotopy `h_D ∘ τ̃ ≃ h_E`** (`h_E = κ ∘ ⋀ cE ∘ EReal`), given by `tauHtpy`. -/
def tauDE : ContinuousMap.Homotopy ((dXrHE m).toFun.comp (tauXr m)) (eHE m).toFun where
  toFun p := tauHtpy m (EReal m p.2, p.1)
  continuous_toFun := (tauHtpy m).continuous.comp
    (((EReal m).continuous.comp continuous_snd).prodMk continuous_fst)
  map_zero_left x := (dXr_tau_eq_htpy m x).symm
  map_one_left x := tauHtpy_one m (EReal m x)

/-- **The realized literal `τ̃ : |E^{m+1}(ℂ)^{an}| → |D^{m+1}(ℂ)^{an}|` is a homotopy equivalence** (forward map
exactly `fXr sphereTauHom`). -/
def tauXrHE : ContinuousMap.HomotopyEquiv (enBlock.Xr (m + 1)) (dglBlock.Xr (m + 1)) :=
  heOfHomotopic (tauXr m) (dXrHE m) (eHE m) ⟨tauDE m⟩

theorem tauXrHE_toFun : (tauXrHE m).toFun = tauXr m := rfl

end StableAdams.ArithmeticFractureSquare.DiskSphere
