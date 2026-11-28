module

public import StableAdams.AlgebraicTopology.EilenbergMacLane.MooreSpace.WedgeOfSpheres
import all Mathlib.Basic.Real.Basic
import all TauCeti.AlgebraicTopology.Sphere.CubeQuotient
import all TauCeti.Topology.Homotopy.GenLoop.Map
import all TauCeti.Topology.Homotopy.HomotopyGroup.HomotopyEquiv
import all TauCeti.Topology.PathSpace.Moore
public import StableAdams.Topology.Homotopy.HomotopyGroup.Sphere.NorthPoleCollapse
public import TauCeti.Topology.Homotopy.HomotopyGroup.Map
import Mathlib.RingTheory.WittVector.IsPoly
import Mathlib.Tactic.Polynomial.Basic
import Mathlib.Tactic.ReduceModChar
import StableAdams.Topology.Homotopy.HomotopyGroup.Sphere.IdentityGenerator
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The generator spheres of a wedge

* `genLoop A d a`: the generalized loop `I^d → ⋁ S^d`, `t ↦ [2t - 1]` in the disk labelled `a`,
  and `gen A d a` its class in `π_d(⋁ S^d, *)` (the class of the generator sphere labelled `a`);
* `bar γ`: every generalized loop `γ : I^d → Y` (based at `y₀`) factors through the one-sphere
  wedge `Wedge Pt d` as `γ = bar γ ∘ genLoop Pt d ⋆` (`bar_genLoop`); the wedge inclusions
  `wedgeIncl a = bar (genLoop A d a)` send the unique disk to the disk `a`;
* `wedgeOneHomeo`: `Wedge Pt (m + 2) ≃ₜ S^{m+2}` (Euclidean, north pole), sending `genLoop` to the
  north-pole cube collapse;
* `exists_addEquiv_int_gen`: `π_{m+2}(Wedge Pt (m + 2), *) ≃+ ℤ` sending the generator to `1`.
-/

open Topology Set Metric StableAdams.ArithmeticFractureSquare.CWHEP StableAdams.ArithmeticFractureSquare.CWCat
open scoped Topology.Homotopy unitInterval

noncomputable section

universe u v

namespace StableAdams.ArithmeticFractureSquare.AbelianPresentation

/-! ### Cube and ball coordinates -/

section Coordinates

variable {d : ℕ}

/-- `I^d → [-1, 1]^d`, `y ↦ 2y - 1`. -/
def toBall (y : I^(Fin d)) : closedBall (0 : Fin d → ℝ) 1 :=
  ⟨fun i => 2 * (y i : ℝ) - 1, by
    rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg zero_le_one]
    intro i
    have h0 := (y i).2.1
    have h1 := (y i).2.2
    rw [Real.norm_eq_abs, abs_le]
    constructor <;> linarith⟩

theorem continuous_toBall : Continuous (toBall (d := d)) :=
  Continuous.subtype_mk (continuous_pi fun i =>
    (continuous_const.mul (continuous_subtype_val.comp (continuous_apply i))).sub
      continuous_const) _

theorem abs_coord_le_one (b : closedBall (0 : Fin d → ℝ) 1) (i : Fin d) :
    |(b : Fin d → ℝ) i| ≤ 1 := by
  have := (norm_le_pi_norm (b : Fin d → ℝ) i).trans (mem_closedBall_zero_iff.1 b.2)
  rwa [Real.norm_eq_abs] at this

/-- `[-1, 1]^d → I^d`, `b ↦ (b + 1) / 2`. -/
def toCube (b : closedBall (0 : Fin d → ℝ) 1) : I^(Fin d) := fun i =>
  ⟨((b : Fin d → ℝ) i + 1) / 2, by
    have := abs_le.1 (abs_coord_le_one b i)
    constructor <;> linarith [this.1, this.2]⟩

theorem continuous_toCube : Continuous (toCube (d := d)) :=
  continuous_pi fun i => Continuous.subtype_mk
    (((continuous_apply i).comp continuous_subtype_val).add continuous_const |>.div_const _) _

@[simp] theorem toCube_toBall (y : I^(Fin d)) : toCube (toBall y) = y := by
  funext i
  apply Subtype.ext
  simp only [toCube, toBall]
  ring

@[simp] theorem toBall_toCube (b : closedBall (0 : Fin d → ℝ) 1) : toBall (toCube b) = b := by
  apply Subtype.ext
  funext i
  simp only [toCube, toBall]
  ring

theorem norm_toBall_of_mem_boundary {y : I^(Fin d)} (hy : y ∈ Cube.boundary (Fin d)) :
    ‖(toBall y : Fin d → ℝ)‖ = 1 := by
  obtain ⟨i, hi⟩ := hy
  refine le_antisymm (mem_closedBall_zero_iff.1 (toBall y).2) ?_
  have : |(toBall y : Fin d → ℝ) i| = 1 := by
    rcases hi with h | h <;> norm_num [toBall, h]
  calc (1 : ℝ) = ‖(toBall y : Fin d → ℝ) i‖ := by rw [Real.norm_eq_abs, this]
    _ ≤ ‖(toBall y : Fin d → ℝ)‖ := norm_le_pi_norm _ i

theorem toCube_mem_boundary_of_norm {b : closedBall (0 : Fin d → ℝ) 1}
    (hb : ‖(b : Fin d → ℝ)‖ = 1) : toCube b ∈ Cube.boundary (Fin d) := by
  by_contra h
  have hlt : ∀ i, |(b : Fin d → ℝ) i| < 1 := by
    intro i
    refine lt_of_le_of_ne (abs_coord_le_one b i) fun hi => h ⟨i, ?_⟩
    rcases abs_eq (zero_le_one) |>.1 hi with h1 | h1
    · right; apply Subtype.ext; simp [toCube, h1]
    · left; apply Subtype.ext; simp [toCube, h1]
  have : ‖(b : Fin d → ℝ)‖ < 1 := by
    rw [pi_norm_lt_iff zero_lt_one]
    intro i
    rw [Real.norm_eq_abs]
    exact hlt i
  exact absurd hb this.ne

theorem toCube_notMem_boundary_of_norm {b : closedBall (0 : Fin d → ℝ) 1}
    (hb : ‖(b : Fin d → ℝ)‖ < 1) : toCube b ∉ Cube.boundary (Fin d) := by
  rintro ⟨i, hi⟩
  have h := lt_of_le_of_lt (norm_le_pi_norm (b : Fin d → ℝ) i) hb
  rw [Real.norm_eq_abs, abs_lt] at h
  rcases hi with h' | h' <;>
  · have := congrArg Subtype.val h'
    simp only [toCube, Set.Icc.coe_zero, Set.Icc.coe_one] at this
    linarith [h.1, h.2]

end Coordinates

/-! ### The generator loops -/

variable (A : Type u) (d : ℕ)

/-- The generator loop of the disk `a`: `t ↦ [2t - 1] ∈ D^d_a ⊂ ⋁ S^d`. -/
def genLoop (a : A) : Ω^ (Fin d) (Wedge A d) (wedgePt A d) :=
  ⟨(wedgeCell A d a).comp ⟨toBall, continuous_toBall⟩, fun y hy => by
    change wedgeCell A d a (toBall y) = wedgePt A d
    exact wedgeCell_of_norm_eq_one A d a _ (norm_toBall_of_mem_boundary hy)⟩

theorem genLoop_apply (a : A) (t : I^(Fin d)) : genLoop A d a t = wedgeCell A d a (toBall t) :=
  rfl

/-- **The class of the generator sphere labelled `a`** in `π_d(⋁ S^d, *)`. -/
def gen (a : A) : HomotopyGroup (Fin d) (Wedge A d) (wedgePt A d) := ⟦genLoop A d a⟧

variable {A d}

/-! ### Factoring loops through the one-sphere wedge -/

section Bar

variable {Y : Type v} [TopologicalSpace Y] {y₀ : Y}

/-- Maps out of a wedge given by a family of generalized loops: the disk `a` is sent along
`γ a ∘ toCube`. -/
def wedgeDesc (γ : A → Ω^ (Fin d) Y y₀) : C(Wedge A d, Y) :=
  attachDesc (Z := fun _ : A => Fin d → ℝ) (Bs := fun _ => closedBall 0 1)
    (As := fun _ => sphere 0 1) (fun _ => sphere_subset_closedBall) (ptMaps A d)
    (ContinuousMap.const _ y₀) (fun a => (γ a : C(I^(Fin d), Y)).comp ⟨toCube, continuous_toCube⟩)
    (by
      intro a z
      change γ a (toCube ⟨z.1, sphere_subset_closedBall z.2⟩) = y₀
      exact (γ a).2 _ (toCube_mem_boundary_of_norm (mem_sphere_zero_iff_norm.1 z.2)))

theorem wedgeDesc_cell (γ : A → Ω^ (Fin d) Y y₀) (a : A) (b : closedBall (0 : Fin d → ℝ) 1) :
    wedgeDesc γ (wedgeCell A d a b) = γ a (toCube b) := rfl

theorem wedgeDesc_pt (γ : A → Ω^ (Fin d) Y y₀) : wedgeDesc γ (wedgePt A d) = y₀ := rfl

theorem wedgeDesc_genLoop (γ : A → Ω^ (Fin d) Y y₀) (a : A) (t : I^(Fin d)) :
    wedgeDesc γ (genLoop A d a t) = γ a t := by
  rw [genLoop_apply, wedgeDesc_cell, toCube_toBall]

/-- The map `S^d = Wedge pt d → Y` of a generalized loop `γ`. -/
def bar (γ : Ω^ (Fin d) Y y₀) : C(Wedge Pt.{u} d, Y) := wedgeDesc fun _ => γ

theorem bar_pt (γ : Ω^ (Fin d) Y y₀) : bar γ (wedgePt Pt.{u} d) = y₀ := rfl

/-- **Every generalized loop factors through the generator loop.** -/
theorem bar_genLoop (γ : Ω^ (Fin d) Y y₀) :
    GenLoop.map (bar γ) (bar_pt γ) (genLoop Pt.{u} d PUnit.unit) = γ := by
  refine GenLoop.ext _ _ fun t => ?_
  exact wedgeDesc_genLoop (fun _ : Pt.{u} => γ) PUnit.unit t

theorem map_bar_gen (γ : Ω^ (Fin d) Y y₀) :
    HomotopyGroup.map (bar γ) (bar_pt γ) (gen Pt.{u} d PUnit.unit) = ⟦γ⟧ := by
  rw [gen, HomotopyGroup.map_mk, bar_genLoop]

/-- The wedge inclusion of the summand `a`. -/
abbrev wedgeIncl (a : A) : C(Wedge Pt.{u} d, Wedge A d) := bar (genLoop A d a)

theorem wedgeIncl_cell (a : A) (b : closedBall (0 : Fin d → ℝ) 1) :
    wedgeIncl a (wedgeCell Pt.{u} d PUnit.unit b) = wedgeCell A d a b := by
  change genLoop A d a (toCube b) = _
  rw [genLoop_apply, toBall_toCube]

theorem map_wedgeIncl_gen (a : A) :
    HomotopyGroup.map (wedgeIncl a) (bar_pt _) (gen Pt.{u} d PUnit.unit) = gen A d a :=
  map_bar_gen _

end Bar

/-! ### The one-sphere wedge is the sphere -/

section Sphere

open StableAdams.SphereKTheory.EuclideanUnitSphere StableAdams.NorthPoleCubeCollapse StableAdams.SphereGenLoopComparison

instance compactSpace_wedge_pt (d : ℕ) : CompactSpace (Wedge Pt.{u} d) :=
  (isQuotientMap_attach (Z := fun _ : Pt.{u} => Fin d → ℝ) (Bs := fun _ => closedBall 0 1)
    (As := fun _ => sphere 0 1) (fun _ => sphere_subset_closedBall)
    (ptMaps Pt.{u} d)).surjective.compactSpace
    (isQuotientMap_attach (Z := fun _ : Pt.{u} => Fin d → ℝ) (Bs := fun _ => closedBall 0 1)
      (As := fun _ => sphere 0 1) (fun _ => sphere_subset_closedBall) (ptMaps Pt.{u} d)).continuous

variable (m : ℕ)

/-- The north-pole cube collapse `I^{m+2} → S^{m+2}`, as a generalized loop. -/
def collapseLoop : Ω^ (Fin (m + 2)) (Sphere (m + 2)) (sphereNorthPole (m + 2)) :=
  ⟨northCubeToSphere (m + 2), fun y hy => northCubeToSphere_boundary (m + 2) y hy⟩

/-- The map `Wedge pt (m + 2) → S^{m+2}` induced by the cube collapse. -/
def wedgeOneToSphere : C(Wedge Pt.{u} (m + 2), Sphere (m + 2)) := bar (collapseLoop m)

theorem wedgeOneToSphere_bijective : Function.Bijective (wedgeOneToSphere.{u} m) := by
  constructor
  · intro p q hpq
    rcases disk_cases (ptMaps Pt.{u} (m + 2)) p with ⟨x, rfl⟩ | ⟨i, b, hb, rfl⟩ <;>
    rcases disk_cases (ptMaps Pt.{u} (m + 2)) q with ⟨y, rfl⟩ | ⟨j, b', hb', rfl⟩
    · rfl
    · exfalso
      have h : northCubeToSphere (m + 2) (toCube b') = sphereNorthPole (m + 2) := hpq.symm
      exact toCube_notMem_boundary_of_norm hb' ((northCubeToSphere_eq_northPole_iff _ _).1 h)
    · exfalso
      have h : northCubeToSphere (m + 2) (toCube b) = sphereNorthPole (m + 2) := hpq
      exact toCube_notMem_boundary_of_norm hb ((northCubeToSphere_eq_northPole_iff _ _).1 h)
    · have h : northCubeToSphere (m + 2) (toCube b) = northCubeToSphere (m + 2) (toCube b') :=
        hpq
      rcases (northCubeToSphere_eq_iff _ _ _).1 h with h' | ⟨h', -⟩
      · have hbb : b = b' := by rw [← toBall_toCube b, h', toBall_toCube]
        subst hbb
        rfl
      · exact absurd h' (toCube_notMem_boundary_of_norm hb)
  · intro s
    obtain ⟨y, rfl⟩ := northCubeToSphere_surjective (m + 1) s
    refine ⟨wedgeCell Pt.{u} (m + 2) PUnit.unit (toBall y), ?_⟩
    change northCubeToSphere (m + 2) (toCube (toBall y)) = _
    rw [toCube_toBall]

/-- **`Wedge pt (m + 2)` is the Euclidean sphere `S^{m+2}`**, by the map induced by the
north-pole cube collapse. -/
def wedgeOneHomeo : Wedge Pt.{u} (m + 2) ≃ₜ Sphere (m + 2) :=
  (wedgeOneToSphere.{u} m).continuous.homeoOfEquivCompactToT2
    (f := Equiv.ofBijective _ (wedgeOneToSphere_bijective m))

theorem wedgeOneHomeo_apply (p : Wedge Pt.{u} (m + 2)) :
    wedgeOneHomeo m p = wedgeOneToSphere m p := rfl

/-- **The generator sphere generates `π_{m+2}(S^{m+2}) ≅ ℤ`**: there is an additive isomorphism
`π_{m+2}(Wedge pt (m + 2), *) ≃+ ℤ` sending the generator class to `1`. -/
theorem exists_addEquiv_int_gen :
    ∃ θ : Additive (HomotopyGroup (Fin (m + 2)) (Wedge Pt.{u} (m + 2)) (wedgePt Pt.{u} (m + 2)))
        ≃+ ℤ, θ (Additive.ofMul (gen Pt.{u} (m + 2) PUnit.unit)) = 1 := by
  obtain ⟨θ, hθ⟩ := StableAdams.ArithmeticFractureSquare.Serre.exists_addEquiv_int_identityClass_two_le m
  let E := HomotopyGroup.mulEquivOfHomotopyEquiv (N := Fin (m + 2))
    (wedgeOneHomeo.{u} m).toHomotopyEquiv (wedgePt Pt.{u} (m + 2))
  have hE : E (gen Pt.{u} (m + 2) PUnit.unit) = StableAdams.ArithmeticFractureSquare.Serre.identityClass (m + 1) := by
    rw [StableAdams.ArithmeticFractureSquare.Serre.identityClass_eq]
    change HomotopyGroup.map (bar (collapseLoop m)) (bar_pt _) (gen Pt.{u} (m + 2) PUnit.unit) = _
    rw [map_bar_gen]
    rfl
  refine ⟨(MulEquiv.toAdditive E).trans θ, ?_⟩
  change θ (Additive.ofMul (E (gen Pt.{u} (m + 2) PUnit.unit))) = 1
  rw [hE]
  exact hθ

end Sphere

end StableAdams.ArithmeticFractureSquare.AbelianPresentation
