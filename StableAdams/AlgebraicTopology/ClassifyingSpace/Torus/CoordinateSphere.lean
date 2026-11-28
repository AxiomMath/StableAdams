module

public import StableAdams.AlgebraicTopology.BarConstruction.BorelConstruction.MayerVietoris
public import StableAdams.AlgebraicTopology.BarConstruction.Shapiro.TransitiveFibered
public import StableAdams.AlgebraicTopology.ClassifyingSpace.Torus.RationalHomology
import Mathlib.Analysis.Normed.Algebra.GelfandRadius
import Mathlib.Tactic.Basify
import Mathlib.Tactic.ENatToNat
import Mathlib.Tactic.Measurability.Init
import Mathlib.Tactic.Polynomial.Basic
import Mathlib.Tactic.ReduceModChar
import Mathlib.Tactic.TypeStar
import StableAdams.Analysis.Matrix.PolarDecomposition.CGWHTopology
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The torus acting on coordinate spheres

Let `D` be a finite type and `T_D = D → S¹` act on `ℂ^D` by `(x · t)ᵢ = xᵢ tᵢ⁻¹`.  For a finite set
`J ⊆ D` let `S_J` be the unit sphere of the coordinate subspace `ℂ^J`.  This file proves that the
rational homology of the action bar `B(T_D, S_J)` vanishes in odd degrees (`isZero_sph_odd`), by
induction on `|J|` with the Mayer–Vietoris criterion for the cover
`{x_j ≠ 0}, {x_{J∖j} ≠ 0}`: the first piece is the bar of the stabilizer of a coordinate circle,
the second is `B(T_D, S_{J∖j})`, and their intersection is `B(T_{D∖j}, S_{J∖j})`, whose map to
`B(T_D, S_{J∖j})` is split by the coordinate projection `T_D → T_{D∖j}`.
-/

noncomputable section

open CategoryTheory Limits Simplicial Opposite StableAdams.SectionedFibrationClassification ContinuousMap

namespace StableAdams.ConnectiveComplexKTheory

/-! ### Odd homology of circle tori -/

section CircleTorus

variable (E : Type) [Fintype E]

/-- `(E → S¹) ≃* (S¹)^{|E|}`. -/
def circlePiEquiv : (E → Circle) ≃* TorusN (Fintype.card E) where
  toFun t i := t ((Fintype.equivFin E).symm i)
  invFun s e := s (Fintype.equivFin E e)
  left_inv t := funext fun e => by simp
  right_inv s := funext fun i => by simp
  map_mul' _ _ := rfl

theorem continuous_circlePiEquiv : Continuous (circlePiEquiv E) :=
  continuous_pi fun _ => continuous_apply _

theorem continuous_circlePiEquiv_symm : Continuous (circlePiEquiv E).symm :=
  continuous_pi fun _ => continuous_apply _

/-- Odd rational homology of the bar of a circle torus vanishes. -/
theorem isZero_circleTorus_odd (m : ℕ) :
    IsZero ((singBar (E → Circle)).homology ratCoeff (2 * m + 1)) := by
  have e := ratHMapIso (singBarIsoOfMulEquiv (circlePiEquiv E) (continuous_circlePiEquiv E)
    (continuous_circlePiEquiv_symm E)) (2 * m + 1)
  have h := finrank_ratH_torusBar (Fintype.card E) (2 * m + 1)
  rw [ite_eq_right (by rw [Nat.not_even_iff_odd]; exact odd_two_mul_add_one m)] at h
  have : Module.finrank ℚ (ratH (singBar (TorusN (Fintype.card E))) (2 * m + 1)) = 0 := h
  rw [Module.finrank_zero_iff] at this
  exact (ModuleCat.isZero_of_subsingleton _).of_iso e

end CircleTorus

/-! ### Normalization -/

section Normalize

variable {D : Type} [Fintype D]

/-- `‖v‖² = ∑ |vᵢ|²`. -/
def nsq (v : D → ℂ) : ℝ := ∑ i, ‖v i‖ ^ 2

theorem nsq_nonneg (v : D → ℂ) : 0 ≤ nsq v := Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem nsq_eq_zero_iff (v : D → ℂ) : nsq v = 0 ↔ v = 0 := by
  rw [nsq, Finset.sum_eq_zero_iff_of_nonneg fun _ _ => sq_nonneg _]
  simp [funext_iff]

theorem nsq_pos {v : D → ℂ} (hv : v ≠ 0) : 0 < nsq v :=
  lt_of_le_of_ne (nsq_nonneg v) fun h => hv ((nsq_eq_zero_iff v).1 h.symm)

theorem nsq_smul (c : ℝ) (v : D → ℂ) : nsq ((c : ℂ) • v) = c ^ 2 * nsq v := by
  simp only [nsq, Pi.smul_apply, smul_eq_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    mul_pow, sq_abs, Finset.mul_sum]

theorem continuous_nsq : Continuous (nsq : (D → ℂ) → ℝ) :=
  continuous_finsetSum _ fun i _ => ((continuous_apply i).norm).pow 2

/-- The normalization `v / ‖v‖`. -/
def nrm (v : D → ℂ) : D → ℂ := (((Real.sqrt (nsq v))⁻¹ : ℝ) : ℂ) • v

theorem nsq_nrm {v : D → ℂ} (hv : v ≠ 0) : nsq (nrm v) = 1 := by
  rw [nrm, nsq_smul, inv_pow, Real.sq_sqrt (nsq_nonneg v)]
  exact inv_mul_cancel₀ (nsq_pos hv).ne'

theorem nrm_of_nsq {v : D → ℂ} (hv : nsq v = 1) : nrm v = v := by
  rw [nrm, hv, Real.sqrt_one, inv_one, Complex.ofReal_one, one_smul]

theorem nrm_apply (v : D → ℂ) (i : D) : nrm v i = (((Real.sqrt (nsq v))⁻¹ : ℝ) : ℂ) * v i := rfl

theorem nrm_smul {c : ℝ} (hc : 0 < c) (v : D → ℂ) : nrm ((c : ℂ) • v) = nrm v := by
  funext i
  rw [nrm_apply, nrm_apply, nsq_smul, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hc.le,
    Pi.smul_apply, smul_eq_mul, ← mul_assoc]
  congr 1
  have hc' : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hc.ne'
  push_cast
  rw [mul_comm, ← div_eq_mul_inv, div_mul_eq_div_div, div_self hc', one_div]

theorem continuous_nrm_comp {Y : Type*} [TopologicalSpace Y] {f : Y → D → ℂ} (hf : Continuous f)
    (h0 : ∀ y, f y ≠ 0) : Continuous fun y => nrm (f y) := by
  have hs : Continuous fun y => (Real.sqrt (nsq (f y)))⁻¹ :=
    (Real.continuous_sqrt.comp (continuous_nsq.comp hf)).inv₀ fun y =>
      (Real.sqrt_pos.2 (nsq_pos (h0 y))).ne'
  exact (Complex.continuous_ofReal.comp hs).smul hf

end Normalize

/-! ### The torus action and coordinate spheres -/

section Sphere

variable {D : Type} [Fintype D] [DecidableEq D]

/-- `(x · t)ᵢ = xᵢ tᵢ⁻¹`. -/
def tact (x : D → ℂ) (t : D → Circle) : D → ℂ := fun i => x i * ((t i)⁻¹ : Circle)

theorem tact_one (x : D → ℂ) : tact x 1 = x := by
  funext i
  simp [tact]

theorem tact_mul (x : D → ℂ) (t t' : D → Circle) : tact x (t * t') = tact (tact x t) t' := by
  funext i
  simp only [tact, Pi.mul_apply, mul_inv, Circle.coe_mul, mul_assoc]

theorem continuous_tact :
    Continuous fun p : (D → ℂ) × (D → Circle) => tact p.1 p.2 :=
  continuous_pi fun i => ((continuous_apply i).comp continuous_fst).mul
    (continuous_subtype_val.comp ((continuous_inv (G := Circle)).comp
      ((continuous_apply i).comp continuous_snd)))

theorem norm_tact (x : D → ℂ) (t : D → Circle) (i : D) : ‖tact x t i‖ = ‖x i‖ := by
  simp [tact]

theorem nsq_tact (x : D → ℂ) (t : D → Circle) : nsq (tact x t) = nsq x := by
  simp only [nsq, norm_tact]

theorem tact_eq_zero_iff (x : D → ℂ) (t : D → Circle) (i : D) : tact x t i = 0 ↔ x i = 0 := by
  simp [tact]

theorem tact_smul (c : ℂ) (x : D → ℂ) (t : D → Circle) : tact (c • x) t = c • tact x t := by
  funext i
  simp [tact, mul_assoc]

theorem nrm_tact (x : D → ℂ) (t : D → Circle) : nrm (tact x t) = tact (nrm x) t := by
  rw [nrm, nsq_tact, ← tact_smul]
  rfl

theorem tact_update (x : D → ℂ) (t : D → Circle) (j : D) (z : ℂ) :
    tact (Function.update x j z) t = Function.update (tact x t) j (z * ((t j)⁻¹ : Circle)) := by
  funext i
  by_cases h : i = j
  · subst h; simp [tact]
  · simp [tact, Function.update_of_ne h]

/-- The unit sphere of the coordinate subspace `ℂ^J`. -/
abbrev Sph (J : Finset D) : Type := {x : D → ℂ // nsq x = 1 ∧ ∀ i ∉ J, x i = 0}

variable (J : Finset D)

/-- The torus action on `S_J`. -/
def sphTAct (x : Sph J) (t : D → Circle) : Sph J :=
  ⟨tact x.1 t, by rw [nsq_tact]; exact x.2.1, fun i hi => (tact_eq_zero_iff _ _ _).2 (x.2.2 i hi)⟩

theorem continuous_sphTAct : Continuous fun p : Sph J × (D → Circle) => sphTAct J p.1 p.2 :=
  (continuous_tact.comp ((continuous_subtype_val.comp continuous_fst).prodMk
    continuous_snd)).subtype_mk _

/-- The action of `T_D` on `S_J`, as CGWH action data. -/
def sphTAction : ContRightAction (Sph J) (D → Circle) where
  act := sphTAct J
  act_one x := Subtype.ext (tact_one _)
  act_mul x t t' := Subtype.ext (tact_mul _ _ _)
  cgX := (StableAdams.PolarDeformationRetraction.cgwhWitness_of_sequential_t2.{0, 0} (Sph J)).compactly_generated
  cgG := inferInstance
  whX := isWeakHausdorff_of_t2 _
  whG := isWeakHausdorff_of_t2 _
  continuous_mul := (pointAction (D → Circle)).continuous_mul
  continuous_act := (continuous_sphTAct J).comp continuous_kspace_val

end Sphere

/-! ### Homotopy equivalences from deformation retractions -/

/-- A homotopy equivalence from a retraction `f ∘ g = id` and a homotopy `id ≃ g ∘ f`. -/
def heOfRetraction {A B : Type*} [TopologicalSpace A] [TopologicalSpace B] (f : C(A, B))
    (g : C(B, A)) (hfg : ∀ b, f (g b) = b) (H : unitInterval × A → A) (hH : Continuous H)
    (h0 : ∀ a, H (0, a) = a) (h1 : ∀ a, H (1, a) = g (f a)) : A ≃ₕ B where
  toFun := f
  invFun := g
  left_inv :=
    let K : Homotopy (ContinuousMap.id A) (g.comp f) :=
      { toFun := H
        continuous_toFun := hH
        map_zero_left := h0
        map_one_left := h1 }
    Homotopic.symm ⟨K⟩
  right_inv := by
    have : f.comp g = ContinuousMap.id B := ContinuousMap.ext hfg
    rw [this]

/-! ### The coordinate stabilizer and the coordinate circle -/

section Coord

variable {D : Type} [Fintype D] [DecidableEq D] (j : D)

/-- The stabilizer `{t | t_j = 1}` of the `j`-th coordinate circle. -/
def coordStab : Subgroup (D → Circle) where
  carrier := {t | t j = 1}
  mul_mem' {a b} ha hb := show a j * b j = 1 by rw [show a j = 1 from ha, show b j = 1 from hb,
    one_mul]
  one_mem' := rfl
  inv_mem' {a} ha := show (a j)⁻¹ = 1 by rw [show a j = 1 from ha, inv_one]

theorem mem_coordStab (t : D → Circle) : t ∈ coordStab j ↔ t j = 1 := Iff.rfl

/-- `{t | t_j = 1} ≃* (D ∖ j → S¹)`. -/
def coordStabEquiv : coordStab j ≃* ({i // i ≠ j} → Circle) where
  toFun t i := t.1 i.1
  invFun s := ⟨fun i => if h : i = j then 1 else s ⟨i, h⟩, by
    change (if h : j = j then (1 : Circle) else s ⟨j, h⟩) = 1
    rw [dite_eq_left rfl]⟩
  left_inv t := by
    apply Subtype.ext
    funext i
    by_cases h : i = j
    · subst h
      change (if h : i = i then (1 : Circle) else _) = t.1 i
      rw [dite_eq_left rfl]
      exact t.2.symm
    · change (if h : i = j then (1 : Circle) else t.1 i) = t.1 i
      rw [dite_eq_right h]
  right_inv s := by
    funext i
    change (if h : i.1 = j then (1 : Circle) else s ⟨i.1, h⟩) = s i
    rw [dite_eq_right i.2]
  map_mul' _ _ := rfl

theorem continuous_coordStabEquiv : Continuous (coordStabEquiv j) :=
  continuous_pi fun i => (continuous_apply i.1).comp continuous_subtype_val

theorem continuous_coordStabEquiv_symm : Continuous (coordStabEquiv j).symm := by
  refine Continuous.subtype_mk (continuous_pi fun i => ?_) _
  by_cases h : i = j
  · subst h
    have : (fun s : {i' // i' ≠ i} → Circle =>
        (if h : i = i then (1 : Circle) else s ⟨i, h⟩)) = fun _ => 1 := by
      funext s; rw [dite_eq_left rfl]
    exact this ▸ continuous_const
  · have : (fun s : {i' // i' ≠ j} → Circle =>
        (if h : i = j then (1 : Circle) else s ⟨i, h⟩)) = fun s => s ⟨i, h⟩ := by
      funext s; rw [dite_eq_right h]
    exact this ▸ continuous_apply _

theorem isZero_coordStab_odd (m : ℕ) :
    IsZero ((singBar (coordStab j)).homology ratCoeff (2 * m + 1)) :=
  (isZero_circleTorus_odd {i // i ≠ j} m).of_iso (ratHMapIso (singBarIsoOfMulEquiv
    (coordStabEquiv j) (continuous_coordStabEquiv j) (continuous_coordStabEquiv_symm j))
      (2 * m + 1))

/-- `z · t = z t_j⁻¹` on the circle. -/
def circAct (z : Circle) (t : D → Circle) : Circle := z * (t j)⁻¹

theorem continuous_circAct : Continuous fun p : Circle × (D → Circle) => circAct j p.1 p.2 :=
  continuous_fst.mul ((continuous_inv (G := Circle)).comp ((continuous_apply j).comp continuous_snd))

/-- The action of `T_D` on the `j`-th coordinate circle. -/
def circAction : ContRightAction Circle (D → Circle) where
  act := circAct j
  act_one z := by simp [circAct]
  act_mul z t t' := by
    simp only [circAct, Pi.mul_apply, mul_inv]
    rw [mul_comm (t j)⁻¹, mul_assoc]
    exact congrArg _ (mul_comm _ _)
  cgX := (StableAdams.PolarDeformationRetraction.cgwhWitness_of_sequential_t2.{0, 0} Circle).compactly_generated
  cgG := inferInstance
  whX := isWeakHausdorff_of_t2 _
  whG := isWeakHausdorff_of_t2 _
  continuous_mul := (pointAction (D → Circle)).continuous_mul
  continuous_act := (continuous_circAct j).comp continuous_kspace_val

theorem circAction_stab (t : D → Circle) :
    (circAction j).act 1 t = 1 ↔ t ∈ coordStab j := by
  change 1 * (t j)⁻¹ = 1 ↔ t j = 1
  rw [one_mul, inv_eq_one]

theorem circAction_lift (q : ℕ) (τ : C(Simp q, Circle)) :
    ∃ γ : C(Simp q, D → Circle), ∀ s, (circAction j).act 1 (γ s) = τ s := by
  refine ⟨⟨fun s => Pi.mulSingle (M := fun _ : D => Circle) j (τ s)⁻¹,
    (continuous_mulSingle j).comp ((continuous_inv (G := Circle)).comp τ.continuous)⟩,
    fun s => ?_⟩
  change 1 * (Pi.mulSingle (M := fun _ : D => Circle) j (τ s)⁻¹ j)⁻¹ = τ s
  rw [Pi.mulSingle_eq_same, inv_inv, one_mul]

end Coord

/-! ### The piece `{x_j ≠ 0}` -/

section PieceU

variable {D : Type} [Fintype D] [DecidableEq D] (J : Finset D) (j : D)

/-- `U_j = {x ∈ S_J | x_j ≠ 0}`. -/
def UJ : Set (Sph J) := {x | x.1 j ≠ 0}

theorem isInvariant_UJ : IsInvariant (sphTAction J) (UJ J j) := fun x t hx =>
  (not_congr (tact_eq_zero_iff x.1 t j)).2 hx

theorem isOpen_UJ : IsOpen (UJ J j) :=
  isOpen_ne_fun ((continuous_apply j).comp continuous_subtype_val) continuous_const

/-- The bar action on `U_j`. -/
abbrev actU : ContRightAction (UJ J j) (D → Circle) :=
  restrAction (sphTAction J) (continuous_sphTAct J) (UJ J j) (isInvariant_UJ J j)

theorem continuous_actU :
    Continuous fun p : UJ J j × (D → Circle) => (actU J j).act p.1 p.2 :=
  continuous_restrAct (sphTAction J) (continuous_sphTAct J) (UJ J j) (isInvariant_UJ J j)

/-- The angular coordinate `x_j / |x_j|`. -/
def psiU (x : UJ J j) : Circle :=
  ⟨x.1.1 j / (‖x.1.1 j‖ : ℂ), mem_sphere_zero_iff_norm.2 (by
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_norm,
      div_self (norm_ne_zero_iff.2 x.2)])⟩

theorem continuous_psiU : Continuous (psiU J j) := by
  have h1 : Continuous fun x : UJ J j => x.1.1 j :=
    (continuous_apply j).comp (continuous_subtype_val.comp continuous_subtype_val)
  refine Continuous.subtype_mk (h1.div (Complex.continuous_ofReal.comp h1.norm) fun x => ?_) _
  exact Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 x.2)

theorem psiU_act (x : UJ J j) (t : D → Circle) :
    psiU J j ((actU J j).act x t) = (circAction j).act (psiU J j x) t := by
  apply Circle.ext
  change tact x.1.1 t j / (‖tact x.1.1 t j‖ : ℂ) = x.1.1 j / (‖x.1.1 j‖ : ℂ) * ((t j)⁻¹ : Circle)
  rw [norm_tact]
  simp only [tact]
  ring

theorem psiU_eq_one_iff (x : UJ J j) : psiU J j x = 1 ↔ x.1.1 j = (‖x.1.1 j‖ : ℂ) := by
  have hn : (‖x.1.1 j‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 x.2)
  rw [← Circle.coe_eq_one]
  change x.1.1 j / (‖x.1.1 j‖ : ℂ) = 1 ↔ _
  rw [div_eq_one_iff_eq hn]

end PieceU

/-! ### Homology isomorphisms from quasi-isomorphisms -/

theorem isZero_of_quasiIso {A B : SSet.{0}} (f : A ⟶ B)
    (hf : QuasiIso (SSet.chainComplexMap f ratCoeff)) (n : ℕ) :
    IsZero (A.homology ratCoeff n) ↔ IsZero (B.homology ratCoeff n) := by
  have : IsIso (SSet.homologyMap f ratCoeff n) :=
    (quasiIsoAt_iff_isIso_homologyMap _ n).mp inferInstance
  exact ⟨fun h => h.of_iso (asIso (SSet.homologyMap f ratCoeff n)).symm,
    fun h => h.of_iso (asIso (SSet.homologyMap f ratCoeff n))⟩

/-! ### Positive coordinates -/

section Positive

variable {D : Type} [Fintype D] [DecidableEq D]

/-- The `j`-th coordinate of `v` is a positive real. -/
def PosCoord (v : D → ℂ) (j : D) : Prop := ∃ c : ℝ, 0 < c ∧ v j = c

theorem PosCoord.ne_zero {v : D → ℂ} {j : D} (h : PosCoord v j) : v j ≠ 0 := by
  obtain ⟨c, hc, he⟩ := h
  rw [he]
  exact Complex.ofReal_ne_zero.2 hc.ne'

theorem PosCoord.vec_ne_zero {v : D → ℂ} {j : D} (h : PosCoord v j) : v ≠ 0 :=
  fun h0 => h.ne_zero (by rw [h0]; rfl)

theorem PosCoord.eq_norm {v : D → ℂ} {j : D} (h : PosCoord v j) : v j = (‖v j‖ : ℂ) := by
  obtain ⟨c, hc, he⟩ := h
  rw [he, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hc]

theorem posCoord_of_eq_norm {v : D → ℂ} {j : D} (h0 : v j ≠ 0) (h : v j = (‖v j‖ : ℂ)) :
    PosCoord v j :=
  ⟨‖v j‖, norm_pos_iff.2 h0, h⟩

theorem PosCoord.nrm {v : D → ℂ} {j : D} (h : PosCoord v j) : PosCoord (nrm v) j := by
  obtain ⟨c, hc, he⟩ := h
  refine ⟨(Real.sqrt (nsq v))⁻¹ * c, mul_pos (inv_pos.2 (Real.sqrt_pos.2
    (nsq_pos (PosCoord.vec_ne_zero ⟨c, hc, he⟩)))) hc, ?_⟩
  rw [nrm_apply, he]
  push_cast
  ring

theorem nrm_supp {v : D → ℂ} {J : Finset D} (h : ∀ i ∉ J, v i = 0) : ∀ i ∉ J, nrm v i = 0 :=
  fun i hi => by rw [nrm_apply, h i hi, mul_zero]

end Positive

/-! ### The fibre of the angular coordinate is contractible -/

section FibreU

variable {D : Type} [Fintype D] [DecidableEq D] (J : Finset D) (j : D)

/-- The fibre `{x ∈ U_j | x_j > 0}`. -/
abbrev FU : Type := FibreSet (psiU J j) 1

/-- The point of the fibre given by normalizing a vector supported on `J` with positive `j`-th
coordinate. -/
def mkFU (v : D → ℂ) (hsupp : ∀ i ∉ J, v i = 0) (hp : PosCoord v j) : FU J j :=
  ⟨⟨⟨nrm v, nsq_nrm hp.vec_ne_zero, nrm_supp hsupp⟩, hp.nrm.ne_zero⟩,
    (psiU_eq_one_iff J j _).2 hp.nrm.eq_norm⟩

theorem mkFU_val (v : D → ℂ) (hsupp : ∀ i ∉ J, v i = 0) (hp : PosCoord v j) :
    (mkFU J j v hsupp hp).1.1.1 = nrm v := rfl

theorem continuous_mkFU {Y : Type*} [TopologicalSpace Y] {f : Y → D → ℂ} (hf : Continuous f)
    (hsupp : ∀ y, ∀ i ∉ J, f y i = 0) (hp : ∀ y, PosCoord (f y) j) :
    Continuous fun y => mkFU J j (f y) (hsupp y) (hp y) :=
  (((continuous_nrm_comp hf fun y => (hp y).vec_ne_zero).subtype_mk _).subtype_mk _).subtype_mk _

theorem posCoord_FU (x : FU J j) : PosCoord x.1.1.1 j :=
  posCoord_of_eq_norm x.1.2 ((psiU_eq_one_iff J j _).1 x.2)

/-- The straight path towards `e_j`. -/
def towardsE (s : unitInterval) (x : D → ℂ) : D → ℂ :=
  ((1 - (s : ℝ) : ℝ) : ℂ) • x + ((s : ℝ) : ℂ) • Pi.single j 1

theorem towardsE_supp (hj : j ∈ J) (s : unitInterval) {x : D → ℂ} (hx : ∀ i ∉ J, x i = 0) :
    ∀ i ∉ J, towardsE j s x i = 0 := fun i hi => by
  have hij : i ≠ j := fun h => hi (h ▸ hj)
  simp [towardsE, hx i hi, Pi.single_apply, hij]

theorem towardsE_pos (s : unitInterval) {x : D → ℂ} (hx : PosCoord x j) :
    PosCoord (towardsE j s x) j := by
  obtain ⟨r, hr, he⟩ := hx
  refine ⟨(1 - (s : ℝ)) * r + s, ?_, ?_⟩
  · rcases eq_or_lt_of_le s.2.2 with h | h
    · rw [h]; norm_num
    · nlinarith [mul_pos (sub_pos.2 h) hr, s.2.1]
  · simp only [towardsE, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.single_eq_same, he]
    push_cast
    ring

theorem continuous_towardsE :
    Continuous fun p : unitInterval × (D → ℂ) => towardsE j p.1 p.2 :=
  ((Complex.continuous_ofReal.comp (continuous_const.sub
    (continuous_subtype_val.comp continuous_fst))).smul continuous_snd).add
    ((Complex.continuous_ofReal.comp (continuous_subtype_val.comp continuous_fst)).smul
      continuous_const)

/-- **The fibre is contractible.** -/
def heFU (hj : j ∈ J) : FU J j ≃ₕ PUnit.{1} :=
  heOfRetraction (ContinuousMap.const _ PUnit.unit)
    (ContinuousMap.const _ (mkFU J j (Pi.single j 1)
      (fun i hi => by simp [Pi.single_apply, show i ≠ j from fun h => hi (h ▸ hj)])
      ⟨1, one_pos, by simp⟩))
    (fun _ => rfl)
    (fun p => mkFU J j (towardsE j p.1 p.2.1.1.1) (towardsE_supp J j hj p.1 p.2.1.1.2.2)
      (towardsE_pos j p.1 (posCoord_FU J j p.2)))
    (continuous_mkFU J j ((continuous_towardsE j).comp (continuous_fst.prodMk
      (continuous_subtype_val.comp (continuous_subtype_val.comp (continuous_subtype_val.comp
        continuous_snd))))) _ _)
    (fun x => by
      apply Subtype.ext; apply Subtype.ext; apply Subtype.ext
      rw [mkFU_val]
      have : towardsE j 0 x.1.1.1 = x.1.1.1 := by simp [towardsE]
      rw [this, nrm_of_nsq x.1.1.2.1])
    (fun x => by
      apply Subtype.ext; apply Subtype.ext; apply Subtype.ext
      rw [mkFU_val]
      change nrm _ = nrm _
      congr 1
      simp [towardsE])

end FibreU

/-! ### Piece `U_j` has no odd homology -/

theorem isZero_UJ_odd {D : Type} [Fintype D] [DecidableEq D] (J : Finset D) (j : D) (hj : j ∈ J)
    (m : ℕ) : IsZero ((actU J j).actionCat.singNerve.homology ratCoeff (2 * m + 1)) := by
  have q1 := quasiIso_fibFunctor (actU J j) (continuous_actU J j) (circAction j)
    (continuous_circAct j) (psiU J j) (continuous_psiU J j) (psiU_act J j) 1 (coordStab j)
    (circAction_stab j) (circAction_lift j)
  have q2 := quasiIso_actMap_of_homotopyEquiv
    (fibreAction (actU J j) (continuous_actU J j) (circAction j) (psiU J j) (psiU_act J j) 1
      (coordStab j) (circAction_stab j))
    (pointAction (coordStab j)) (fun _ => PUnit.unit) continuous_const (fun _ _ => rfl)
    (heFU J j hj) (fun _ => rfl)
  rw [← isZero_of_quasiIso _ q1, isZero_of_quasiIso _ q2]
  exact isZero_coordStab_odd j m

/-! ### Restriction of an action to a subgroup -/

section SubAction

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [SequentialSpace G]
  [T2Space G] {X : Type} [TopologicalSpace X] (α : ContRightAction X G)
  (hact : Continuous fun p : X × G => α.act p.1 p.2) (H : Subgroup G) [SequentialSpace H]

/-- The action of a subgroup. -/
def subAction : ContRightAction X H where
  act x h := α.act x h
  act_one x := α.act_one x
  act_mul x h h' := α.act_mul x h h'
  cgX := α.cgX
  cgG := inferInstance
  whX := α.whX
  whG := isWeakHausdorff_of_t2 _
  continuous_mul := (pointAction H).continuous_mul
  continuous_act := (hact.comp (continuous_fst.prodMk
    (continuous_subtype_val.comp continuous_snd))).comp continuous_kspace_val

include hact in
theorem continuous_subAction :
    Continuous fun p : X × H => (subAction α hact H).act p.1 p.2 :=
  hact.comp (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))

end SubAction

/-! ### Zeroing a coordinate -/

section Zero

variable {D : Type} [Fintype D] [DecidableEq D] (j : D)

/-- `v` with its `j`-th coordinate set to `0`. -/
abbrev upd0 (v : D → ℂ) : D → ℂ := Function.update v j 0

theorem upd0_tact (v : D → ℂ) (t : D → Circle) : upd0 j (tact v t) = tact (upd0 j v) t := by
  rw [tact_update, zero_mul]

theorem tact_ne_zero {v : D → ℂ} (t : D → Circle) (hv : v ≠ 0) : tact v t ≠ 0 := by
  intro h
  apply hv
  funext i
  exact (tact_eq_zero_iff v t i).1 (congrFun h i)

theorem upd0_smul (c : ℂ) (v : D → ℂ) : upd0 j (c • v) = c • upd0 j v := by
  funext i
  by_cases h : i = j
  · subst h; simp
  · simp [Function.update_of_ne h]

theorem continuous_upd0 : Continuous (upd0 (D := D) j) :=
  continuous_id.update j continuous_const

theorem upd0_of_supp {J : Finset D} (hj : j ∈ J) {y : D → ℂ} (hy : ∀ i ∉ J.erase j, y i = 0) :
    upd0 j y = y := by
  funext i
  by_cases h : i = j
  · subst h
    simp only [upd0, Function.update_self]
    exact (hy i (Finset.notMem_erase i J)).symm
  · simp [Function.update_of_ne h]

end Zero

/-! ### The piece `{x_{J ∖ j} ≠ 0}` -/

section PieceV

variable {D : Type} [Fintype D] [DecidableEq D] (J : Finset D) (j : D)

/-- `V_j = {x ∈ S_J | x_{J ∖ j} ≠ 0}`. -/
def VJ : Set (Sph J) := {x | upd0 j x.1 ≠ 0}

theorem isInvariant_VJ : IsInvariant (sphTAction J) (VJ J j) := fun x t hx => by
  change upd0 j (tact x.1 t) ≠ 0
  rw [upd0_tact]
  exact tact_ne_zero t hx

theorem isOpen_VJ : IsOpen (VJ J j) :=
  isOpen_ne_fun ((continuous_upd0 j).comp continuous_subtype_val) continuous_const

theorem UJ_union_VJ : UJ J j ∪ VJ J j = Set.univ := by
  refine Set.eq_univ_of_forall fun x => ?_
  by_cases h : x.1 j = 0
  · right
    change upd0 j x.1 ≠ 0
    have : upd0 j x.1 = x.1 := by
      funext i
      by_cases hi : i = j
      · subst hi; simp [h]
      · simp [Function.update_of_ne hi]
    rw [this]
    intro h0
    have := x.2.1
    rw [h0, (nsq_eq_zero_iff _).2 rfl] at this
    exact zero_ne_one this
  · exact Or.inl h

/-- The bar action on `V_j`. -/
abbrev actV : ContRightAction (VJ J j) (D → Circle) :=
  restrAction (sphTAction J) (continuous_sphTAct J) (VJ J j) (isInvariant_VJ J j)

/-- The radial retraction `V_j → S_{J ∖ j}`. -/
def rV (x : VJ J j) : Sph (J.erase j) :=
  ⟨nrm (upd0 j x.1.1), nsq_nrm x.2, nrm_supp fun i hi => by
    by_cases h : i = j
    · subst h; simp
    · simp only [upd0, Function.update_of_ne h]
      exact x.1.2.2 i fun hJ => hi (Finset.mem_erase.2 ⟨h, hJ⟩)⟩

theorem continuous_rV : Continuous (rV J j) :=
  (continuous_nrm_comp ((continuous_upd0 j).comp (continuous_subtype_val.comp
    continuous_subtype_val)) fun x => x.2).subtype_mk _

theorem rV_act (x : VJ J j) (t : D → Circle) :
    rV J j ((actV J j).act x t) = (sphTAction (J.erase j)).act (rV J j x) t := by
  apply Subtype.ext
  change nrm (upd0 j (tact x.1.1 t)) = tact (nrm (upd0 j x.1.1)) t
  rw [upd0_tact, nrm_tact]

variable {J j} in
theorem supp_of_erase {y : D → ℂ} (hy : ∀ i ∉ J.erase j, y i = 0) (hj : j ∈ J) :
    ∀ i ∉ J, y i = 0 := fun i hi => hy i fun h => hi (Finset.mem_of_mem_erase h)

/-- The inclusion `S_{J ∖ j} ⊆ V_j`. -/
def iV (hj : j ∈ J) (y : Sph (J.erase j)) : VJ J j :=
  ⟨⟨y.1, y.2.1, supp_of_erase y.2.2 hj⟩, by
    change upd0 j y.1 ≠ 0
    rw [upd0_of_supp j hj y.2.2]
    intro h0
    have := y.2.1
    rw [h0, (nsq_eq_zero_iff _).2 rfl] at this
    exact zero_ne_one this⟩

/-- The straight path `x ↦ x` with its `j`-th coordinate scaled by `1 - s`. -/
def shrinkJ (s : unitInterval) (x : D → ℂ) : D → ℂ :=
  Function.update x j (((1 - (s : ℝ) : ℝ) : ℂ) * x j)

theorem upd0_shrinkJ (s : unitInterval) (x : D → ℂ) : upd0 j (shrinkJ j s x) = upd0 j x := by
  simp [shrinkJ]

theorem shrinkJ_ne_zero (s : unitInterval) (x : VJ J j) : shrinkJ j s x.1.1 ≠ 0 := fun h0 => by
  have := congrArg (upd0 j) h0
  rw [upd0_shrinkJ] at this
  exact x.2 (by simpa using this)

/-- The deformation of `V_j` onto `S_{J ∖ j}`. -/
def shrinkV (hj : j ∈ J) (p : unitInterval × VJ J j) : VJ J j :=
  ⟨⟨nrm (shrinkJ j p.1 p.2.1.1), nsq_nrm (shrinkJ_ne_zero J j p.1 p.2), nrm_supp fun i hi => by
      have hij : i ≠ j := fun h => hi (h ▸ hj)
      simp [shrinkJ, Function.update_of_ne hij, p.2.1.2.2 i hi]⟩, by
    change upd0 j (nrm _) ≠ 0
    rw [nrm, upd0_smul, upd0_shrinkJ]
    exact smul_ne_zero (Complex.ofReal_ne_zero.2 (inv_ne_zero (Real.sqrt_pos.2
      (nsq_pos (shrinkJ_ne_zero J j p.1 p.2))).ne')) p.2.2⟩

theorem continuous_shrinkJ :
    Continuous fun p : unitInterval × VJ J j => shrinkJ j p.1 p.2.1.1 := by
  refine continuous_pi fun i => ?_
  by_cases h : i = j
  · subst h
    simp only [shrinkJ, Function.update_self]
    exact (Complex.continuous_ofReal.comp (continuous_const.sub
      (continuous_subtype_val.comp continuous_fst))).mul ((continuous_apply i).comp
        (continuous_subtype_val.comp (continuous_subtype_val.comp continuous_snd)))
  · simp only [shrinkJ, Function.update_of_ne h]
    exact (continuous_apply i).comp (continuous_subtype_val.comp
      (continuous_subtype_val.comp continuous_snd))

theorem continuous_shrinkV (hj : j ∈ J) : Continuous (shrinkV J j hj) :=
  ((continuous_nrm_comp (continuous_shrinkJ J j) fun p =>
    shrinkJ_ne_zero J j p.1 p.2).subtype_mk _).subtype_mk _

/-- `V_j ≃ₕ S_{J ∖ j}`. -/
def heV (hj : j ∈ J) : VJ J j ≃ₕ Sph (J.erase j) :=
  heOfRetraction ⟨rV J j, continuous_rV J j⟩
    ⟨iV J j hj, (continuous_subtype_val.subtype_mk _).subtype_mk _⟩
    (fun y => by
      apply Subtype.ext
      change nrm (upd0 j y.1) = y.1
      rw [upd0_of_supp j hj y.2.2, nrm_of_nsq y.2.1])
    (shrinkV J j hj) (continuous_shrinkV J j hj)
    (fun x => by
      apply Subtype.ext; apply Subtype.ext
      change nrm (shrinkJ j 0 x.1.1) = x.1.1
      have : shrinkJ j 0 x.1.1 = x.1.1 := by simp [shrinkJ]
      rw [this, nrm_of_nsq x.1.2.1])
    (fun x => by
      apply Subtype.ext; apply Subtype.ext
      change nrm (shrinkJ j 1 x.1.1) = nrm (upd0 j x.1.1)
      congr 1
      simp [shrinkJ])

theorem quasiIso_rV (hj : j ∈ J) :
    QuasiIso (SSet.chainComplexMap (actMap (actV J j) (sphTAction (J.erase j)) (rV J j)
      (continuous_rV J j) (MonoidHom.id _) continuous_id (rV_act J j)) ratCoeff) :=
  quasiIso_actMap_of_homotopyEquiv (actV J j) (sphTAction (J.erase j)) (rV J j)
    (continuous_rV J j) (rV_act J j) (heV J j hj) (fun _ => rfl)

end PieceV

/-! ### The piece `U_j ∩ V_j` -/

section PieceUV

variable {D : Type} [Fintype D] [DecidableEq D] (J : Finset D) (j : D)

theorem isInvariant_UVJ : IsInvariant (sphTAction J) (UJ J j ∩ VJ J j) :=
  isInvariant_inter (sphTAction J) (isInvariant_UJ J j) (isInvariant_VJ J j)

/-- The bar action on `U_j ∩ V_j`. -/
abbrev actUV : ContRightAction ↥(UJ J j ∩ VJ J j) (D → Circle) :=
  restrAction (sphTAction J) (continuous_sphTAct J) (UJ J j ∩ VJ J j) (isInvariant_UVJ J j)

theorem continuous_actUV :
    Continuous fun p : ↥(UJ J j ∩ VJ J j) × (D → Circle) => (actUV J j).act p.1 p.2 :=
  continuous_restrAct (sphTAction J) (continuous_sphTAct J) _ (isInvariant_UVJ J j)

/-- The angular coordinate on `U_j ∩ V_j`. -/
def psiUV (x : ↥(UJ J j ∩ VJ J j)) : Circle := psiU J j ⟨x.1, x.2.1⟩

theorem continuous_psiUV : Continuous (psiUV J j) :=
  (continuous_psiU J j).comp ((continuous_subtype_val).subtype_mk _)

theorem psiUV_act (x : ↥(UJ J j ∩ VJ J j)) (t : D → Circle) :
    psiUV J j ((actUV J j).act x t) = (circAction j).act (psiUV J j x) t :=
  psiU_act J j ⟨x.1, x.2.1⟩ t

/-- The fibre of the angular coordinate on `U_j ∩ V_j`. -/
abbrev FUV : Type := FibreSet (psiUV J j) 1

/-- The action of the coordinate stabilizer on `S_{J ∖ j}`. -/
abbrev stabSphAction : ContRightAction (Sph (J.erase j)) (coordStab j) :=
  subAction (sphTAction (J.erase j)) (continuous_sphTAct (J.erase j)) (coordStab j)

/-- The retraction `F → S_{J ∖ j}`. -/
def r3 (x : FUV J j) : Sph (J.erase j) := rV J j ⟨x.1.1, x.1.2.2⟩

theorem continuous_r3 : Continuous (r3 J j) :=
  (continuous_rV J j).comp ((continuous_subtype_val.comp continuous_subtype_val).subtype_mk _)

/-- The vector `(1 - s) x + s (y + e_j)`. -/
def v3 (s : unitInterval) (x y : D → ℂ) : D → ℂ := towardsE j s x + ((s : ℝ) : ℂ) • y

theorem v3_pos (s : unitInterval) {x y : D → ℂ} (hx : PosCoord x j) (hy : y j = 0) :
    PosCoord (v3 j s x y) j := by
  obtain ⟨c, hc, he⟩ := towardsE_pos j s hx
  exact ⟨c, hc, by simp [v3, he, hy]⟩

theorem v3_supp (hj : j ∈ J) (s : unitInterval) {x y : D → ℂ} (hx : ∀ i ∉ J, x i = 0)
    (hy : ∀ i ∉ J, y i = 0) : ∀ i ∉ J, v3 j s x y i = 0 := fun i hi => by
  simp [v3, towardsE_supp J j hj s hx i hi, hy i hi]

theorem upd0_v3_of (s : unitInterval) (x : D → ℂ) {c : ℝ} :
    upd0 j (v3 j s x ((c : ℂ) • upd0 j x)) = (((1 - (s : ℝ)) + s * c : ℝ) : ℂ) • upd0 j x := by
  funext i
  by_cases h : i = j
  · subst h; simp
  · simp only [upd0, v3, towardsE, Function.update_of_ne h, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul, Pi.single_apply, h, ite_false]
    push_cast
    ring

theorem upd0_ne_zero_FUV (x : FUV J j) : upd0 j x.1.1.1 ≠ 0 := x.1.2.2

/-- `r3 x = c • x_{J ∖ j}` with `c > 0`. -/
theorem r3_val (x : FUV J j) :
    (r3 J j x).1 = (((Real.sqrt (nsq (upd0 j x.1.1.1)))⁻¹ : ℝ) : ℂ) • upd0 j x.1.1.1 := rfl

theorem r3_coeff_pos (x : FUV J j) : 0 < (Real.sqrt (nsq (upd0 j x.1.1.1)))⁻¹ :=
  inv_pos.2 (Real.sqrt_pos.2 (nsq_pos (upd0_ne_zero_FUV J j x)))

theorem posCoord_FUV (x : FUV J j) : PosCoord x.1.1.1 j :=
  posCoord_FU J j ⟨⟨x.1.1, x.1.2.1⟩, x.2⟩

theorem r3_j (x : FUV J j) : (r3 J j x).1 j = 0 := (r3 J j x).2.2 j (Finset.notMem_erase j J)

/-- The homotopy on the fibre. -/
def hUV (hj : j ∈ J) (p : unitInterval × FUV J j) : FUV J j :=
  ⟨⟨⟨nrm (v3 j p.1 p.2.1.1.1 (r3 J j p.2).1),
      nsq_nrm (v3_pos j p.1 (posCoord_FUV J j p.2) (r3_j J j p.2)).vec_ne_zero,
      nrm_supp (v3_supp J j hj p.1 p.2.1.1.2.2 (supp_of_erase (r3 J j p.2).2.2 hj))⟩,
    (v3_pos j p.1 (posCoord_FUV J j p.2) (r3_j J j p.2)).nrm.ne_zero, by
      change upd0 j (nrm _) ≠ 0
      rw [nrm, upd0_smul, r3_val, upd0_v3_of]
      refine smul_ne_zero (Complex.ofReal_ne_zero.2 (inv_ne_zero (Real.sqrt_pos.2 (nsq_pos
        (v3_pos j p.1 (posCoord_FUV J j p.2) (r3_j J j p.2)).vec_ne_zero)).ne'))
        (smul_ne_zero (Complex.ofReal_ne_zero.2 ?_) (upd0_ne_zero_FUV J j p.2))
      have h1 := r3_coeff_pos J j p.2
      have hs0 := p.1.2.1
      have hs1' := p.1.2.2
      intro h0
      have hs1 : (p.1 : ℝ) = 1 := by nlinarith [mul_nonneg hs0 h1.le]
      rw [hs1, one_mul, sub_self, zero_add] at h0
      linarith⟩,
    (psiU_eq_one_iff J j _).2
      (v3_pos j p.1 (posCoord_FUV J j p.2) (r3_j J j p.2)).nrm.eq_norm⟩

theorem continuous_hUV (hj : j ∈ J) : Continuous (hUV J j hj) := by
  have hx : Continuous fun p : unitInterval × FUV J j => p.2.1.1.1 :=
    continuous_subtype_val.comp (continuous_subtype_val.comp (continuous_subtype_val.comp
      continuous_snd))
  have hv : Continuous fun p : unitInterval × FUV J j => v3 j p.1 p.2.1.1.1 (r3 J j p.2).1 :=
    ((continuous_towardsE j).comp (continuous_fst.prodMk hx)).add
      ((Complex.continuous_ofReal.comp (continuous_subtype_val.comp continuous_fst)).smul
        (continuous_subtype_val.comp ((continuous_r3 J j).comp continuous_snd)))
  exact (((continuous_nrm_comp hv fun p =>
    (v3_pos j p.1 (posCoord_FUV J j p.2) (r3_j J j p.2)).vec_ne_zero).subtype_mk _).subtype_mk
      _).subtype_mk _

/-- The section `S_{J ∖ j} → F`, `y ↦ (y + e_j)/‖y + e_j‖`. -/
def i3 (hj : j ∈ J) (y : Sph (J.erase j)) : FUV J j :=
  ⟨⟨⟨nrm (y.1 + Pi.single j 1), nsq_nrm (PosCoord.vec_ne_zero (j := j) ⟨1, one_pos, by
        simp [y.2.2 j (Finset.notMem_erase j J)]⟩),
      nrm_supp fun i hi => by
        have hij : i ≠ j := fun h => hi (h ▸ hj)
        simp [Pi.single_apply, hij, supp_of_erase y.2.2 hj i hi]⟩,
    (PosCoord.nrm (j := j) ⟨1, one_pos, by simp [y.2.2 j (Finset.notMem_erase j J)]⟩).ne_zero, by
      change upd0 j (nrm _) ≠ 0
      rw [nrm, upd0_smul]
      have : upd0 j (y.1 + Pi.single j 1) = y.1 := by
        funext i
        by_cases h : i = j
        · subst h; simp [y.2.2 i (Finset.notMem_erase i J)]
        · simp [Function.update_of_ne h, Pi.single_apply, h]
      rw [this]
      refine smul_ne_zero (Complex.ofReal_ne_zero.2 (inv_ne_zero (Real.sqrt_pos.2 (nsq_pos
        (PosCoord.vec_ne_zero (j := j) ⟨1, one_pos, by
          simp [y.2.2 j (Finset.notMem_erase j J)]⟩))).ne')) ?_
      intro h0
      have := y.2.1
      rw [h0, (nsq_eq_zero_iff _).2 rfl] at this
      exact zero_ne_one this⟩,
    (psiU_eq_one_iff J j _).2 (PosCoord.nrm (j := j) ⟨1, one_pos, by
      simp [y.2.2 j (Finset.notMem_erase j J)]⟩).eq_norm⟩

theorem continuous_i3 (hj : j ∈ J) : Continuous (i3 J j hj) :=
  (((continuous_nrm_comp (continuous_subtype_val.add continuous_const) fun y =>
    PosCoord.vec_ne_zero (j := j) ⟨1, one_pos, by
      simp [y.2.2 j (Finset.notMem_erase j J)]⟩).subtype_mk _).subtype_mk _).subtype_mk _

theorem upd0_nrm_eq (v : D → ℂ) :
    upd0 j (nrm v) = (((Real.sqrt (nsq v))⁻¹ : ℝ) : ℂ) • upd0 j v := by
  rw [nrm, upd0_smul]

theorem r3_i3 (hj : j ∈ J) (y : Sph (J.erase j)) : r3 J j (i3 J j hj y) = y := by
  apply Subtype.ext
  change nrm (upd0 j (nrm (y.1 + Pi.single j 1))) = y.1
  have : upd0 j (y.1 + Pi.single j 1) = y.1 := by
    funext i
    by_cases h : i = j
    · subst h; simp [y.2.2 i (Finset.notMem_erase i J)]
    · simp [Function.update_of_ne h, Pi.single_apply, h]
  rw [upd0_nrm_eq, this, nrm_smul (inv_pos.2 (Real.sqrt_pos.2 (nsq_pos
    (PosCoord.vec_ne_zero (j := j) ⟨1, one_pos, by
      simp [y.2.2 j (Finset.notMem_erase j J)]⟩)))), nrm_of_nsq y.2.1]

/-- `F ≃ₕ S_{J ∖ j}`. -/
def he3 (hj : j ∈ J) : FUV J j ≃ₕ Sph (J.erase j) :=
  heOfRetraction ⟨r3 J j, continuous_r3 J j⟩ ⟨i3 J j hj, continuous_i3 J j hj⟩ (r3_i3 J j hj)
    (hUV J j hj) (continuous_hUV J j hj)
    (fun x => by
      apply Subtype.ext; apply Subtype.ext; apply Subtype.ext
      change nrm (v3 j 0 x.1.1.1 (r3 J j x).1) = x.1.1.1
      have : v3 j 0 x.1.1.1 (r3 J j x).1 = x.1.1.1 := by simp [v3, towardsE]
      rw [this, nrm_of_nsq x.1.1.2.1])
    (fun x => by
      apply Subtype.ext; apply Subtype.ext; apply Subtype.ext
      change nrm (v3 j 1 x.1.1.1 (r3 J j x).1) = nrm ((r3 J j x).1 + Pi.single j 1)
      congr 1
      simp [v3, towardsE, add_comm])

/-- The projection `T_D → {t | t_j = 1}`, `t ↦ t` with `t_j` replaced by `1`. -/
def projStab : (D → Circle) →* coordStab j where
  toFun t := ⟨Function.update t j 1, by simp [mem_coordStab]⟩
  map_one' := by
    apply Subtype.ext
    funext i
    by_cases h : i = j
    · subst h; simp
    · simp [Function.update_of_ne h]
  map_mul' a b := by
    apply Subtype.ext
    funext i
    by_cases h : i = j
    · subst h; simp
    · simp [Function.update_of_ne h]

theorem continuous_projStab : Continuous (projStab j) :=
  (continuous_id.update j continuous_const).subtype_mk _

theorem projStab_subtype : (projStab j).comp (coordStab j).subtype = MonoidHom.id _ := by
  ext k : 1
  apply Subtype.ext
  funext i
  by_cases h : i = j
  · subst h
    change Function.update k.1 i 1 i = k.1 i
    rw [Function.update_self]
    exact k.2.symm
  · change Function.update k.1 j 1 i = k.1 i
    rw [Function.update_of_ne h]

theorem sph_act_projStab (x : Sph (J.erase j)) (t : D → Circle) :
    (sphTAction (J.erase j)).act x t = (stabSphAction J j).act x (projStab j t) := by
  apply Subtype.ext
  change tact x.1 t = tact x.1 (Function.update t j 1)
  funext i
  by_cases h : i = j
  · subst h
    simp [tact, x.2.2 i (Finset.notMem_erase i J)]
  · simp [tact, Function.update_of_ne h]

/-- The map `B(T_{D∖j}, S_{J∖j}) ⟶ B(T_D, S_{J∖j})` induced by the inclusion. -/
abbrev stabIncl : (stabSphAction J j).actionCat.singNerve ⟶
    (sphTAction (J.erase j)).actionCat.singNerve :=
  actMap (stabSphAction J j) (sphTAction (J.erase j)) id continuous_id (coordStab j).subtype
    continuous_subtype_val (fun _ _ => rfl)

/-- Its retraction, induced by `projStab`. -/
abbrev stabRetr : (sphTAction (J.erase j)).actionCat.singNerve ⟶
    (stabSphAction J j).actionCat.singNerve :=
  actMap (sphTAction (J.erase j)) (stabSphAction J j) id continuous_id (projStab j)
    (continuous_projStab j) (sph_act_projStab J j)

theorem actMap_hom_congr {G H : Type} [Group G] [TopologicalSpace G] [Group H] [TopologicalSpace H]
    {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (α : ContRightAction X G) (β : ContRightAction Y H) (f : X → Y) (hf : Continuous f)
    {φ φ' : G →* H} (h : φ = φ') (hφ : Continuous φ) (hφ' : Continuous φ')
    (hfφ : ∀ x g, f (α.act x g) = β.act (f x) (φ g))
    (hfφ' : ∀ x g, f (α.act x g) = β.act (f x) (φ' g)) :
    actMap α β f hf φ hφ hfφ = actMap α β f hf φ' hφ' hfφ' := by
  subst h; rfl

theorem stabIncl_stabRetr : stabIncl J j ≫ stabRetr J j = 𝟙 _ := by
  have h1 : stabIncl J j ≫ stabRetr J j = actMap (stabSphAction J j) (stabSphAction J j) id
      continuous_id ((projStab j).comp (coordStab j).subtype)
      ((continuous_projStab j).comp continuous_subtype_val)
      (fun x k => (sph_act_projStab J j x k)) := rfl
  rw [h1]
  exact (actMap_hom_congr (stabSphAction J j) (stabSphAction J j) id continuous_id
    (projStab_subtype j) _ continuous_id _ (fun _ _ => rfl)).trans rfl

theorem mono_homologyMap_stabIncl (k : ℕ) : Mono (SSet.homologyMap (stabIncl J j) ratCoeff k) := by
  have h : SSet.homologyMap (stabIncl J j) ratCoeff k ≫ SSet.homologyMap (stabRetr J j) ratCoeff k =
      𝟙 _ := by
    rw [← SSet.homologyMap_comp, stabIncl_stabRetr, SSet.homologyMap_id]
  exact mono_of_mono_fac h

theorem r3_act (x : FUV J j) (k : coordStab j) :
    r3 J j ((fibreAction (actUV J j) (continuous_actUV J j) (circAction j) (psiUV J j)
      (psiUV_act J j) 1 (coordStab j) (circAction_stab j)).act x k) =
        (stabSphAction J j).act (r3 J j x) k :=
  rV_act J j ⟨x.1.1, x.1.2.2⟩ k

/-- **The intersection map is injective in homology.** -/
theorem mono_interInclMap (hj : j ∈ J) (k : ℕ) :
    Mono (SSet.homologyMap (interInclMap (sphTAction J) (continuous_sphTAct J)
      (isInvariant_UJ J j) (isInvariant_VJ J j)) ratCoeff k) := by
  let fa := (fibFunctor (actUV J j) (continuous_actUV J j) (circAction j) (psiUV J j)
    (psiUV_act J j) 1 (coordStab j) (circAction_stab j)).singNerveMap
  have qa := quasiIso_fibFunctor (actUV J j) (continuous_actUV J j) (circAction j)
    (continuous_circAct j) (psiUV J j) (continuous_psiUV J j) (psiUV_act J j) 1 (coordStab j)
    (circAction_stab j) (circAction_lift j)
  let fb := actMap (fibreAction (actUV J j) (continuous_actUV J j) (circAction j) (psiUV J j)
      (psiUV_act J j) 1 (coordStab j) (circAction_stab j)) (stabSphAction J j) (r3 J j)
    (continuous_r3 J j) (MonoidHom.id _) continuous_id (r3_act J j)
  have qb : QuasiIso (SSet.chainComplexMap fb ratCoeff) :=
    quasiIso_actMap_of_homotopyEquiv _ (stabSphAction J j) (r3 J j) (continuous_r3 J j)
      (r3_act J j) (he3 J j hj) (fun _ => rfl)
  have qc := quasiIso_rV J j hj
  let fc := actMap (actV J j) (sphTAction (J.erase j)) (rV J j) (continuous_rV J j)
    (MonoidHom.id _) continuous_id (rV_act J j)
  have hsq : fa ≫ interInclMap (sphTAction J) (continuous_sphTAct J) (isInvariant_UJ J j)
      (isInvariant_VJ J j) ≫ fc = fb ≫ stabIncl J j := rfl
  have ha : IsIso (SSet.homologyMap fa ratCoeff k) :=
    (quasiIsoAt_iff_isIso_homologyMap _ k).mp inferInstance
  have hb : IsIso (SSet.homologyMap fb ratCoeff k) :=
    (quasiIsoAt_iff_isIso_homologyMap _ k).mp inferInstance
  have hc : IsIso (SSet.homologyMap fc ratCoeff k) :=
    (quasiIsoAt_iff_isIso_homologyMap _ k).mp inferInstance
  have hd := mono_homologyMap_stabIncl J j k
  have e := congrArg (fun f => SSet.homologyMap f ratCoeff k) hsq
  simp only [SSet.homologyMap_comp] at e
  have : SSet.homologyMap (interInclMap (sphTAction J) (continuous_sphTAct J)
      (isInvariant_UJ J j) (isInvariant_VJ J j)) ratCoeff k =
      inv (SSet.homologyMap fa ratCoeff k) ≫ (SSet.homologyMap fb ratCoeff k ≫
        SSet.homologyMap (stabIncl J j) ratCoeff k) ≫ inv (SSet.homologyMap fc ratCoeff k) := by
    rw [← e]
    simp
  rw [this]
  infer_instance

end PieceUV

/-! ### Odd vanishing by induction -/

section Induction

variable {D : Type} [Fintype D] [DecidableEq D]

theorem UJ_eq_univ_of_singleton (j : D) : UJ ({j} : Finset D) j = Set.univ := by
  refine Set.eq_univ_of_forall fun x => ?_
  change x.1 j ≠ 0
  intro h
  have h0 : x.1 = 0 := by
    funext i
    by_cases hi : i = j
    · subst hi; exact h
    · exact x.2.2 i (by simpa using hi)
  have := x.2.1
  rw [h0, (nsq_eq_zero_iff _).2 rfl] at this
  exact zero_ne_one this

/-- **Odd rational homology of `B(T_D, S_J)` vanishes** for every nonempty `J`. -/
theorem isZero_sph_odd : ∀ (n : ℕ) (J : Finset D), J.card = n + 1 → ∀ m : ℕ,
    IsZero ((sphTAction J).actionCat.singNerve.homology ratCoeff (2 * m + 1)) := by
  intro n
  induction n with
  | zero =>
    intro J hJ m
    obtain ⟨j, rfl⟩ := Finset.card_eq_one.1 hJ
    have hU := UJ_eq_univ_of_singleton j
    let e : UJ ({j} : Finset D) j ≃ₕ Sph ({j} : Finset D) :=
      ((Homeomorph.setCongr hU).trans (Homeomorph.Set.univ _)).toHomotopyEquiv
    have q := quasiIso_actMap_of_homotopyEquiv (actU {j} j) (sphTAction {j}) Subtype.val
      continuous_subtype_val (fun _ _ => rfl) e (fun _ => rfl)
    rw [← isZero_of_quasiIso _ q]
    exact isZero_UJ_odd {j} j (Finset.mem_singleton_self j) m
  | succ n ih =>
    intro J hJ m
    obtain ⟨j, hj⟩ : J.Nonempty := Finset.card_pos.1 (by omega)
    have hJ' : (J.erase j).card = n + 1 := by rw [Finset.card_erase_of_mem hj]; omega
    refine isZero_homology_of_cover (sphTAction J) (continuous_sphTAct J) (isInvariant_UJ J j)
      (isInvariant_VJ J j) (isOpen_UJ J j) (isOpen_VJ J j) (UJ_union_VJ J j) (2 * m)
      (isZero_UJ_odd J j hj m) ?_ (mono_interInclMap J j hj (2 * m))
    rw [isZero_of_quasiIso _ (quasiIso_rV J j hj)]
    exact ih (J.erase j) hJ' m

end Induction

end StableAdams.ConnectiveComplexKTheory
