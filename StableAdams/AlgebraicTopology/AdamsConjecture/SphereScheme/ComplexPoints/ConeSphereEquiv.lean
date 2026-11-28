module

public import StableAdams.Topology.Homotopy.MappingCone.IntervalConeCollapse
public import StableAdams.Topology.Category.CGWH.Smash.FiniteHomotopyInvariance
public import StableAdams.Topology.Homotopy.Suspension.Functoriality
import Mathlib.Analysis.LocallyConvex.AbsConvexOpen
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.Linter.Style
import Mathlib.Tactic.TypeStar
import Mathlib.Topology.Connected.Separation
import Mathlib.Topology.UniformSpace.Uniformizable
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The cone models of the analytic spheres

* The based cone `M(U_i ↪ A_i)` is pointed homotopy equivalent to `S^{2i}`: collapse the
  contractible end, transport `U_i` to `E_{2i} ∖ 0`, retract radially onto `S^{2i-1}`, suspend, and
  use `Σ^u S^{2i-1} ≃ S^{2i}`.
* The unreduced suspension `Σ^u ℂ^×` is pointed homotopy equivalent to `S²`.
* The collapse `M(ℂ^× ↪ ℂ) ⟶ Σ^u ℂ^×` of the affine-line end (the cone of the comparison `z`) is a
  pointed homotopy equivalence.
* Positive smash powers: `⋀^i M(ℂ^× ↪ ℂ)` and `⋀^i Σ^u ℂ^×` (k-product smashes) are pointed homotopy
  equivalent to `S^{2i}`, and the smash power of the collapse is a pointed homotopy equivalence.

The identification of the realizations `|𝒟^i(ℂ)|`, `|𝒮(ℂ)|` and their smash powers with these cones
is the interval-cone realization theorem; combined with it, these are the stated sphere-model equivalences.
-/

open Topology Set unitInterval ContinuousMap Metric

namespace StableAdams.AlgebraicPermutativeCategories

universe u v

/-! ### Pointed homotopy equivalences -/

/-- A homotopy rel `S` from explicit data. -/
def hrel {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] (f₀ f₁ : C(X, Y)) (S : Set X)
    (F : C(I × X, Y)) (h0 : ∀ x, F (0, x) = f₀ x) (h1 : ∀ x, F (1, x) = f₁ x)
    (hS : ∀ t, ∀ x ∈ S, F (t, x) = f₀ x) : HomotopyRel f₀ f₁ S where
  toContinuousMap := F
  map_zero_left := h0
  map_one_left := h1
  prop' t x hx := hS t x hx

namespace PointedHomotopyEquiv

variable {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z] {x₀ : X} {y₀ : Y}
  {z₀ : Z}

/-- A based homeomorphism is a pointed homotopy equivalence. -/
def ofHomeomorph (e : X ≃ₜ Y) (h : e x₀ = y₀) : PointedHomotopyEquiv X Y x₀ y₀ where
  toFun := e
  invFun := e.symm
  map_base := h
  inv_base := by show e.symm y₀ = x₀; rw [← h, Homeomorph.symm_apply_apply]
  left_inv := ⟨(HomotopyRel.refl _ _).cast rfl (by ext; simp)⟩
  right_inv := ⟨(HomotopyRel.refl _ _).cast rfl (by ext; simp)⟩

/-- Composition of pointed homotopy equivalences. -/
noncomputable def trans (e₁ : PointedHomotopyEquiv X Y x₀ y₀) (e₂ : PointedHomotopyEquiv Y Z y₀ z₀) :
    PointedHomotopyEquiv X Z x₀ z₀ where
  toFun := e₂.toFun.comp e₁.toFun
  invFun := e₁.invFun.comp e₂.invFun
  map_base := by simp [e₁.map_base, e₂.map_base]
  inv_base := by simp [e₁.inv_base, e₂.inv_base]
  left_inv := by
    obtain ⟨F₁⟩ := e₁.left_inv
    obtain ⟨F₂⟩ := e₂.left_inv
    refine ⟨HomotopyRel.trans (hrel _ (e₁.invFun.comp e₁.toFun) _
      ⟨fun p => e₁.invFun (F₂ (p.1, e₁.toFun p.2)), by fun_prop⟩ (fun x => by simp) (fun x => by simp) ?_) F₁⟩
    rintro t x rfl
    simp only [ContinuousMap.coe_mk, ContinuousMap.comp_apply]
    rw [e₁.map_base, F₂.eq_fst t rfl]; rfl
  right_inv := by
    obtain ⟨F₁⟩ := e₁.right_inv
    obtain ⟨F₂⟩ := e₂.right_inv
    refine ⟨HomotopyRel.trans (hrel _ (e₂.toFun.comp e₂.invFun) _
      ⟨fun p => e₂.toFun (F₁ (p.1, e₂.invFun p.2)), by fun_prop⟩ (fun x => by simp) (fun x => by simp) ?_) F₂⟩
    rintro t x rfl
    simp only [ContinuousMap.coe_mk, ContinuousMap.comp_apply]
    rw [e₂.inv_base, F₁.eq_fst t rfl]; rfl

end PointedHomotopyEquiv

namespace ConeTop

variable {U : Type u} {A : Type v} [TopologicalSpace U] [TopologicalSpace A]

/-- The collapse of a contractible end as a
pointed homotopy equivalence `M(f) ≃ Σ^u U`. -/
noncomputable def collapseEquiv (f : C(U, A)) (c : C(A × I, A)) (a₀ : A) (hc0 : ∀ a, c (a, 0) = a)
    (hc1 : ∀ a, c (a, 1) = a₀) : PointedHomotopyEquiv (Cone f) (Cone (toPt U)) (Cone.tip f) (Cone.tip _) := by
  have h := contractible_cone_end_collapse f c a₀ hc0 hc1
  let r := h.2.2.2.2.choose
  have hr := h.2.2.2.2.choose_spec
  let K := hr.2.1.choose
  have hK := hr.2.1.choose_spec
  let L := hr.2.2.choose
  have hL := hr.2.2.choose_spec
  exact
    { toFun := ⟨collapse f, h.1⟩
      invFun := r
      map_base := h.2.1
      inv_base := hr.1
      left_inv := ⟨hrel _ _ _ ⟨fun p => K (p.2, σ p.1), K.continuous.comp (continuous_snd.prodMk
          (continuous_symm.comp continuous_fst))⟩
        (fun x => by show K (x, σ 0) = r (collapse f x); rw [symm_zero]; exact hK.2.1 x)
        (fun x => by show K (x, σ 1) = x; rw [symm_one]; exact hK.1 x)
        (by rintro t x rfl; show K (Cone.tip f, σ t) = r (collapse f (Cone.tip f)); rw [hK.2.2, h.2.1, hr.1])⟩
      right_inv := ⟨hrel _ _ _ ⟨fun p => L (p.2, σ p.1), L.continuous.comp (continuous_snd.prodMk
          (continuous_symm.comp continuous_fst))⟩
        (fun x => by show L (x, σ 0) = collapse f (r x); rw [symm_zero]; exact hL.2.1 x)
        (fun x => by show L (x, σ 1) = x; rw [symm_one]; exact hL.1 x)
        (by rintro t x rfl; show L (Cone.tip _, σ t) = collapse f (r (Cone.tip _)); rw [hL.2.2, hr.1, h.2.1])⟩ }

end ConeTop

/-! ### Punctured complex space and spheres -/

/-- The radial retraction `E_m ∖ 0 ≃ₕ S^{m-1}` for `m > 0`. -/
noncomputable def puncturedSphereHEquiv {m : ℕ} (hm : 0 < m) : ({0}ᶜ : Set (E m)) ≃ₕ sphere (0 : E m) 1 where
  toFun := ⟨fun x => ⟨‖(x : E m)‖⁻¹ • (x : E m), (punctured_euclidean_radial_retraction hm).1 x⟩, by
    refine Continuous.subtype_mk ((continuous_subtype_val.norm.inv₀ fun x => norm_ne_zero_iff.2 x.2).smul
      continuous_subtype_val) _⟩
  invFun := ⟨fun y => ⟨y, fun h => by
      have := mem_sphere_zero_iff_norm.1 y.2
      rw [Set.mem_singleton_iff.1 h, norm_zero] at this
      exact zero_ne_one this⟩, continuous_subtype_val.subtype_mk _⟩
  left_inv := ⟨(⟨⟨fun p => radialHomotopy (σ p.1) p.2, (continuous_radialHomotopy (m := m)).comp
      (continuous_symm.prodMap continuous_id)⟩, fun x => by
        apply Subtype.ext
        simp only [ContinuousMap.coe_mk, symm_zero, ContinuousMap.comp_apply]
        exact (punctured_euclidean_radial_retraction hm).2.2.2.1 x, fun x => by
        simp only [ContinuousMap.coe_mk, symm_one, ContinuousMap.id_apply]
        exact (punctured_euclidean_radial_retraction hm).2.2.1 x⟩ : ContinuousMap.Homotopy _ _)⟩
  right_inv := ⟨(ContinuousMap.Homotopy.refl _).cast rfl (by
      ext y
      have hy := mem_sphere_zero_iff_norm.1 y.2
      simp [hy])⟩

section complex

variable (i : ℕ)

/-- `U_i = ℂ^i ∖ 0`. -/
abbrev Upunct : Type := ({0}ᶜ : Set (Fin i → ℂ))

/-- The inclusion `U_i ↪ ℂ^i`. -/
def punctIncl : C(Upunct i, Fin i → ℂ) := ⟨Subtype.val, continuous_subtype_val⟩

/-- The coordinate contraction `(a, s) ↦ (1 - s) a` of `ℂ^i`. -/
noncomputable def coordContraction : C((Fin i → ℂ) × I, Fin i → ℂ) := ⟨fun p => (1 - (p.2 : ℝ)) • p.1, by fun_prop⟩

lemma coordContraction_zero (a : Fin i → ℂ) : coordContraction i (a, 0) = a := by simp [coordContraction]

lemma coordContraction_one (a : Fin i → ℂ) : coordContraction i (a, 1) = 0 := by simp [coordContraction]

/-- `U_i ≃ₕ S^{2i-1}` for `i > 0`, through the real coordinates `ℂ^i ≃ E_{2i}`. -/
noncomputable def punctHEquiv {i : ℕ} (hi : 0 < i) : Upunct i ≃ₕ sphere (0 : E (2 * i)) 1 :=
  ((finite_complex_euclidean_coordinate_model i).2.1.choose.toHomotopyEquiv).trans
    (puncturedSphereHEquiv (by omega))

end complex

/-- `Σ^u S^{m-1} ≃ S^m` as a pointed homotopy equivalence. -/
noncomputable def suspSphereEquiv (m : ℕ) :
    PointedHomotopyEquiv (Susp (sphere (0 : E m) 1)) (Sph m) (Susp.vminus _) (spherePole m) :=
  PointedHomotopyEquiv.ofHomeomorph suspSphereHomeomorph
    (Subtype.ext (unreduced_euclidean_suspension_homeomorphism (m := m)).2.2.1)

/-- `Σ^u U_i ≃ S^{2i}` for `i > 0`. -/
noncomputable def suspPunctEquiv {i : ℕ} (hi : 0 < i) :
    PointedHomotopyEquiv (Susp (Upunct i)) (Sph (2 * i)) (Susp.vminus _) (spherePole (2 * i)) :=
  (Susp.homotopyEquiv (punctHEquiv hi)).trans (suspSphereEquiv (2 * i))

/-- The cone `M(U_i ↪ ℂ^i)` is pointed homotopy
equivalent to `S^{2i}` for `i > 0`. -/
noncomputable def conePunctEquiv {i : ℕ} (hi : 0 < i) :
    PointedHomotopyEquiv (Cone (punctIncl i)) (Sph (2 * i)) (Cone.tip _) (spherePole (2 * i)) :=
  (ConeTop.collapseEquiv (punctIncl i) (coordContraction i) 0 (coordContraction_zero i)
    (coordContraction_one i)).trans (suspPunctEquiv hi)

/-- The collapse of the affine-line end
`M(ℂ^× ↪ ℂ) ⟶ Σ^u ℂ^×` (the cone of `z`) is a pointed homotopy equivalence. -/
noncomputable def zConeEquiv :
    PointedHomotopyEquiv (Cone (punctIncl 1)) (Cone (ConeTop.toPt (Upunct 1))) (Cone.tip _) (Cone.tip _) :=
  ConeTop.collapseEquiv (punctIncl 1) (coordContraction 1) 0 (coordContraction_zero 1) (coordContraction_one 1)

lemma zConeEquiv_toFun : ⇑(zConeEquiv.toFun) = ConeTop.collapse (punctIncl 1) := rfl

/-! ### Smash powers -/

namespace SmashHtpy

variable {ι : Type} {X Y : ι → Type u} [∀ i, TopologicalSpace (X i)] [∀ i, TopologicalSpace (Y i)]
  [∀ i, T2Space (X i)] [∀ i, T2Space (Y i)] {x₀ : ∀ i, X i} {y₀ : ∀ i, Y i}

/-- The smash of pointed homotopy
equivalences of Hausdorff spaces is a pointed homotopy equivalence of k-product smashes. -/
noncomputable def smashEquiv (e : ∀ i, PointedHomotopyEquiv (X i) (Y i) (x₀ i) (y₀ i)) :
    PointedHomotopyEquiv (KSmash X x₀) (KSmash Y y₀) (KSmash.mk X x₀ x₀) (KSmash.mk Y y₀ y₀) := by
  let F := fun i => (e i).left_inv.some
  let G := fun i => (e i).right_inv.some
  have h := finite_pointed_smash_homotopy_invariance (X := X) (Y := Y) (x₀ := x₀) (y₀ := y₀) (fun i => (e i).toFun) (fun i => (e i).map_base)
    (fun i => (e i).invFun) (fun i => (e i).inv_base)
    (fun i => ⟨fun p => F i (σ p.2, p.1), by fun_prop⟩) (fun i x => by simp)
    (fun i x => by simp) (fun i s => by simp [(F i).eq_fst _ rfl, (e i).map_base, (e i).inv_base])
    (fun i => ⟨fun p => G i (σ p.2, p.1), by fun_prop⟩) (fun i y => by simp)
    (fun i y => by simp) (fun i s => by simp [(G i).eq_fst _ rfl, (e i).map_base, (e i).inv_base])
  have hb := h.1
  have hb' := h.2.1
  have hΘ := h.2.2.1
  have hΘ' := h.2.2.2
  let Θ := hΘ.choose
  have hΘs := hΘ.choose_spec
  let Θ' := hΘ'.choose
  have hΘs' := hΘ'.choose_spec
  exact
    { toFun := smashMap x₀ y₀ (fun i => (e i).toFun) (fun i => (e i).map_base)
      invFun := smashMap y₀ x₀ (fun i => (e i).invFun) (fun i => (e i).inv_base)
      map_base := hb
      inv_base := hb'
      left_inv := ⟨hrel _ _ _ ⟨fun p => Θ (p.2, σ p.1), Θ.continuous.comp (continuous_snd.prodMk
          (continuous_symm.comp continuous_fst))⟩
        (fun x => by show Θ (x, σ 0) = _; rw [symm_zero]; exact hΘs.2.1 x)
        (fun x => by show Θ (x, σ 1) = x; rw [symm_one]; exact hΘs.1 x)
        (by rintro t x rfl; show Θ (_, σ t) = _; rw [hΘs.2.2.1, ContinuousMap.comp_apply, hb, hb'])⟩
      right_inv := ⟨hrel _ _ _ ⟨fun p => Θ' (p.2, σ p.1), Θ'.continuous.comp (continuous_snd.prodMk
          (continuous_symm.comp continuous_fst))⟩
        (fun x => by show Θ' (x, σ 0) = _; rw [symm_zero]; exact hΘs'.2.1 x)
        (fun x => by show Θ' (x, σ 1) = x; rw [symm_one]; exact hΘs'.1 x)
        (by rintro t x rfl; show Θ' (_, σ t) = _; rw [hΘs'.2.2.1, ContinuousMap.comp_apply, hb', hb])⟩ }

end SmashHtpy

instance t2Space_cone_punct (i : ℕ) : T2Space (Cone (punctIncl i)) := ConeTop.t2Space_cone _

instance t2Space_cone_toPt_punct (i : ℕ) : T2Space (Cone (ConeTop.toPt (Upunct i))) := ConeTop.t2Space_cone _

instance t2Space_susp_punct (i : ℕ) : T2Space (Susp (Upunct i)) := ConeTop.t2Space_cone (ConeTop.toPt _)

/-- Smash powers of `z`: the smash power of the
collapse `M(ℂ^× ↪ ℂ) ⟶ Σ^u ℂ^×` is a pointed homotopy equivalence. -/
noncomputable def zSmashPowEquiv (i : ℕ) :
    PointedHomotopyEquiv (KSmash (fun _ : Fin i => Cone (punctIncl 1)) fun _ => Cone.tip _)
      (KSmash (fun _ : Fin i => Cone (ConeTop.toPt (Upunct 1))) fun _ => Cone.tip _)
      (KSmash.mk _ _ fun _ => Cone.tip _) (KSmash.mk _ _ fun _ => Cone.tip _) :=
  SmashHtpy.smashEquiv fun _ => zConeEquiv

end StableAdams.AlgebraicPermutativeCategories
