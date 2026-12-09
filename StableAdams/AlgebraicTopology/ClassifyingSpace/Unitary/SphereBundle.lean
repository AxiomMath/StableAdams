module

public import StableAdams.Topology.Algebra.UnitaryGroup.CoordinateStabilizer
public import StableAdams.AlgebraicTopology.ClassifyingSpace.Torus.MatrixTorusHomology
public import StableAdams.AlgebraicTopology.BarConstruction.BorelConstruction.HomologySphereFiber
public import StableAdams.AlgebraicTopology.ClassifyingSpace.Torus.CoordinateSphere
import Mathlib.Analysis.Normed.Algebra.GelfandRadius
import Mathlib.Tactic.Measurability.Init
import StableAdams.AlgebraicTopology.BarConstruction.BorelConstruction.EulerClass
import StableAdams.AlgebraicTopology.ClassifyingSpace.Unitary.UnitSphereHomology
import StableAdams.Topology.Algebra.UnitaryGroup.PathConnected
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The sphere bundle `B(U(ι), S(ℂ^ι)) ⟶ B_sing U(ι)`

For `i₀ ∈ ι` with complement `κ`, the bar `B(U(ι), S(ℂ^ι))` has the rational homology of
`B_sing U(κ)` (stabilizer of `e_{i₀}`), and its fibre is a rational homology sphere of dimension
`2|ι| - 1`.  The torus `T_ι` acting on the sphere has no odd rational homology in its bar.  This
gives, for the inclusion-induced map `j : B_sing U(κ) ⟶ B_sing U(ι)`:

* odd vanishing transfers from `U(κ)` to `U(ι)` (`isZero_BU_odd_of`);
* `j_*` is injective (`mono_j`);
* the dimension bound (`finrank_BU_le`);
* an Euler class: some class of `H_{2|ι|}(B_sing T_ι)` has image outside the image of `j_*`
  (`exists_euler`).
-/

noncomputable section

open CategoryTheory Limits Simplicial Opposite StableAdams.SectionedFibrationClassification Matrix

namespace StableAdams.ConnectiveComplexKTheory

/-! ### Isomorphisms of action bars -/

section ActIso

variable {G H : Type} [Group G] [TopologicalSpace G] [Group H] [TopologicalSpace H]
  [IsTopologicalGroup G] [SequentialSpace G] [T2Space G] [IsTopologicalGroup H] [SequentialSpace H]
  [T2Space H] {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
  (α : ContRightAction X G) (β : ContRightAction Y H)

theorem x0_actMap (f : X → Y) (hf : Continuous f) (φ : G →* H) (hφ : Continuous φ)
    (hfφ : ∀ x g, f (α.act x g) = β.act (f x) (φ g)) {m : ℕ} (e : α.actionCat.singNerve _⦋m⦌)
    (t : Simp m) : x0 ((actMap α β f hf φ hφ hfφ).app _ e) t = f (x0 e t) := rfl

theorem labs_actMap (f : X → Y) (hf : Continuous f) (φ : G →* H) (hφ : Continuous φ)
    (hfφ : ∀ x g, f (α.act x g) = β.act (f x) (φ g)) {m : ℕ} (e : α.actionCat.singNerve _⦋m⦌)
    (t : Simp m) :
    labs H ((bundleProj β).app _ ((actMap α β f hf φ hφ hfφ).app _ e)) t =
      fun i => φ (labs G ((bundleProj α).app _ e) t i) := rfl

/-- An isomorphism of actions induces an isomorphism of action bars. -/
theorem isIso_actMap (e : X ≃ₜ Y) (φ : G ≃* H) (hφ : Continuous φ) (hφ' : Continuous φ.symm)
    (hfφ : ∀ x g, e (α.act x g) = β.act (e x) (φ g)) :
    IsIso (actMap α β e e.continuous φ.toMonoidHom hφ hfφ) := by
  have hinv : ∀ y h, e.symm (β.act y h) = α.act (e.symm y) (φ.symm.toMonoidHom h) := fun y h => by
    apply e.injective
    rw [Homeomorph.apply_symm_apply, hfφ, Homeomorph.apply_symm_apply]
    change _ = β.act y (φ (φ.symm h))
    rw [MulEquiv.apply_symm_apply]
  refine ⟨actMap β α e.symm e.symm.continuous φ.symm.toMonoidHom hφ' hinv, ?_, ?_⟩
  · refine NatTrans.ext (funext fun n => ConcreteCategory.hom_ext _ _ fun z => ?_)
    induction n using Opposite.rec with | op n =>
    obtain ⟨m⟩ := n
    refine action_ext (ContinuousMap.ext fun t => ?_) (bar_ext fun t => funext fun i => ?_)
    · exact e.symm_apply_apply _
    · exact φ.symm_apply_apply _
  · refine NatTrans.ext (funext fun n => ConcreteCategory.hom_ext _ _ fun z => ?_)
    induction n using Opposite.rec with | op n =>
    obtain ⟨m⟩ := n
    refine action_ext (ContinuousMap.ext fun t => ?_) (bar_ext fun t => funext fun i => ?_)
    · exact e.apply_symm_apply _
    · exact φ.apply_symm_apply _

end ActIso

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-! ### The torus acting on the sphere -/

/-- `T_ι ≃* (ι → S¹)`, `t ↦ (t_{ii})`. -/
def torusCircle (ι : Type) [Fintype ι] [DecidableEq ι] : torusU ι ≃* (ι → Circle) :=
  (torusUContinuousMulEquiv (ι := ι)).toMulEquiv.trans (unitaryCirclePi ι)

theorem continuous_torusCircle : Continuous (torusCircle ι) :=
  (continuous_unitaryCirclePi ι).comp (torusUContinuousMulEquiv (ι := ι)).continuous_toFun

theorem continuous_torusCircle_symm : Continuous (torusCircle ι).symm :=
  (torusUContinuousMulEquiv (ι := ι)).continuous_invFun.comp (continuous_unitaryCirclePi_symm ι)

theorem torusCircle_apply (t : torusU ι) (i : ι) :
    ((torusCircle ι t i : Circle) : ℂ) = ((t : UG ι) : Matrix ι ι ℂ) i i := rfl

/-- `S(ℂ^ι) ≃ₜ S_ι` (the coordinate sphere of all coordinates). -/
def sphCoordHomeo (ι : Type) [Fintype ι] [DecidableEq ι] :
    USphere ι ≃ₜ Sph (Finset.univ : Finset ι) where
  toFun x := ⟨x.1, by
    have h := x.2
    rw [hip_self_eq_sum] at h
    exact_mod_cast h, fun i hi => absurd (Finset.mem_univ i) hi⟩
  invFun y := ⟨y.1, by
    rw [hip_self_eq_sum]
    have := y.2.1
    rw [nsq] at this
    rw [this]; simp⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := continuous_subtype_val.subtype_mk _
  continuous_invFun := continuous_subtype_val.subtype_mk _

theorem star_torus_mulVec (t : torusU ι) (x : ι → ℂ) :
    star ((t : UG ι) : Matrix ι ι ℂ) *ᵥ x = tact x (torusCircle ι t) := by
  have hd : ((t : UG ι) : Matrix ι ι ℂ).IsDiag := (mem_torusU_iff _).1 t.2
  funext i
  change (star ((t : UG ι) : Matrix ι ι ℂ) *ᵥ x) i = x i * (((torusCircle ι t i)⁻¹ : Circle) : ℂ)
  rw [Circle.coe_inv, torusCircle_apply, mulVec, dotProduct,
    Finset.sum_eq_single i (fun j _ hj => by rw [star_apply, hd hj, star_zero, zero_mul])
      (fun h => absurd (Finset.mem_univ i) h), star_apply]
  have hn := norm_torusU_entry t i
  have h1 : star (((t : UG ι) : Matrix ι ι ℂ) i i) * ((t : UG ι) : Matrix ι ι ℂ) i i = 1 := by
    rw [Complex.star_def, Complex.conj_mul', hn]; simp
  rw [eq_inv_of_mul_eq_one_left h1, mul_comm]

theorem sphCoord_act (x : USphere ι) (t : torusU ι) :
    sphCoordHomeo ι ((subAction sphereAction continuous_sphereAct (torusU ι)).act x t) =
      (sphTAction (Finset.univ : Finset ι)).act (sphCoordHomeo ι x) (torusCircle ι t) :=
  Subtype.ext (star_torus_mulVec t x.1)

/-- The action of `T_ι` on `S(ℂ^ι)`. -/
abbrev torusSphAction (ι : Type) [Fintype ι] [DecidableEq ι] :
    ContRightAction (USphere ι) (torusU ι) :=
  subAction sphereAction continuous_sphereAct (torusU ι)

/-- **Odd rational homology of `B(T_ι, S(ℂ^ι))` vanishes** (`ι` nonempty). -/
theorem isZero_torusSph_odd [Nonempty ι] (k : ℕ) :
    IsZero ((torusSphAction ι).actionCat.singNerve.homology ratCoeff (2 * k + 1)) := by
  have hiso := isIso_actMap (torusSphAction ι) (sphTAction (Finset.univ : Finset ι))
    (sphCoordHomeo ι) (torusCircle ι) continuous_torusCircle continuous_torusCircle_symm
    sphCoord_act
  have h := isZero_sph_odd (Fintype.card ι - 1) (Finset.univ : Finset ι)
    (by rw [Finset.card_univ]; have := Fintype.card_pos (α := ι); omega) k
  exact h.of_iso (asIso (SSet.homologyMap (actMap (torusSphAction ι) (sphTAction Finset.univ)
    (sphCoordHomeo ι) (sphCoordHomeo ι).continuous (torusCircle ι).toMonoidHom
      continuous_torusCircle sphCoord_act) ratCoeff (2 * k + 1)))

/-! ### The stabilizer and the bundle -/

/-- `B_sing U(ι)`. -/
abbrev BU (ι : Type) [Fintype ι] [DecidableEq ι] : SSet.{0} := singBar (UG ι)

section Bundle

variable (i₀ : ι)

/-- The map `j : B_sing U(κ) ⟶ B_sing U(ι)` induced by the block embedding. -/
abbrev jMap : BU (Kap i₀) ⟶ BU ι := singBarMap (extU i₀) (continuous_extU i₀)

/-- `B_sing U(κ) ≅ B_sing Stab(e_{i₀})`. -/
abbrev stabBarIso : BU (Kap i₀) ≅ singBar (sphereStab i₀) :=
  singBarIsoOfMulEquiv (stabEquiv i₀) (continuous_stabEquiv i₀) (continuous_stabEquiv_symm i₀)

/-- The inclusion of the stabilizer bar into the bundle. -/
abbrev stabIncl' : singBar (sphereStab i₀) ⟶ (sphereAction (ι := ι)).actionCat.singNerve :=
  (stabFunctor sphereAction (basePt i₀) (sphereStab i₀) (sphereAction_stab i₀)).singNerveMap

/-- The map `B_sing U(κ) ⟶ B(U(ι), S(ℂ^ι))`. -/
abbrev kMap : BU (Kap i₀) ⟶ (sphereAction (ι := ι)).actionCat.singNerve :=
  (stabBarIso i₀).hom ≫ stabIncl' i₀

theorem kMap_bundleProj : kMap i₀ ≫ bundleProj sphereAction = jMap i₀ := by
  ext n e
  induction n using Opposite.rec with | op n =>
  obtain ⟨m⟩ := n
  exact bar_ext fun t => rfl

theorem isIso_homologyMap_kMap (p : ℕ) : IsIso (SSet.homologyMap (kMap i₀) ratCoeff p) := by
  have hq := quasiIso_sphereStabIncl i₀
  have h1 : IsIso (SSet.homologyMap (stabIncl' i₀) ratCoeff p) := by
    have : QuasiIsoAt (SSet.chainComplexMap (stabIncl' i₀) ratCoeff) p := (quasiIso_iff _).1 hq p
    exact (quasiIsoAt_iff_isIso_homologyMap _ p).mp this
  exact isIso_homologyMap_comp _ _ p (isIso_homologyMap_iso _ p) h1

/-- `H_p(B_sing U(κ)) ≅ H_p(B(U(ι), S(ℂ^ι)))`. -/
def kIso (p : ℕ) : ratH (BU (Kap i₀)) p ≅ ratH (sphereAction (ι := ι)).actionCat.singNerve p :=
  @asIso _ _ _ _ (SSet.homologyMap (kMap i₀) ratCoeff p) (isIso_homologyMap_kMap i₀ p)

variable (c : ℕ) (hc : Fintype.card ι = c + 1)

include hc in
theorem fibre_hz : ∀ q, q ≠ 0 → q ≠ 2 * c + 1 →
    IsZero ((fibreSSet (USphere ι)).homology ratCoeff q) :=
  fun q h0 hq => isZero_uSphere c hc q h0 hq

include hc in
/-- **Odd vanishing transfers.** -/
theorem isZero_BU_odd_of
 (hκ : ∀ k, IsZero (ratH (BU (Kap i₀)) (2 * k + 1))) :
    ∀ k, IsZero (ratH (BU ι) (2 * k + 1)) := by
  have := isIso_uSphere_zero c hc
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    refine isZero_base_of sphereAction continuous_sphereAct (2 * c + 1) (fibre_hz c hc)
      (uSphereTopIso c hc) (by omega) (2 * k + 1) ((hκ k).of_iso (kIso i₀ (2 * k + 1)).symm)
      fun a ha => ?_
    obtain ⟨b, rfl⟩ : ∃ b, a = 2 * b + 1 := ⟨(a - 1) / 2, by omega⟩
    exact ih b (by omega)

include hc in
/-- **`j_*` is injective.** -/
theorem mono_j (hG : ∀ k, IsZero (ratH (BU ι) (2 * k + 1)))
    (hκ : ∀ k, IsZero (ratH (BU (Kap i₀)) (2 * k + 1))) (p : ℕ) :
    Mono (SSet.homologyMap (jMap i₀) ratCoeff p) := by
  have := isIso_uSphere_zero c hc
  rw [← kMap_bundleProj, SSet.homologyMap_comp]
  have hπ : Mono (SSet.homologyMap (bundleProj (sphereAction (ι := ι))) ratCoeff p) := by
    rcases Nat.even_or_odd p with ⟨r, hr⟩ | ⟨r, hr⟩
    · refine mono_bundleProj sphereAction continuous_sphereAct (2 * c + 1) (fibre_hz c hc)
        (uSphereTopIso c hc) (by omega) p fun a ha => ?_
      obtain ⟨b, rfl⟩ : ∃ b, a = 2 * b + 1 := ⟨(a - 1) / 2, by omega⟩
      exact hG b
    · subst hr
      have hz := (hκ r).of_iso (kIso i₀ (2 * r + 1)).symm
      exact ⟨fun g h _ => hz.eq_of_tgt g h⟩
  have := isIso_homologyMap_kMap i₀ p
  infer_instance

include hc in
/-- **The dimension bound.** -/
theorem finrank_BU_le (p : ℕ) [FiniteDimensional ℚ (ratH (BU (Kap i₀)) p)]
    (hfin : ∀ a, a + (2 * c + 1) + 1 ≤ p → FiniteDimensional ℚ (ratH (BU ι) a)) :
    FiniteDimensional ℚ (ratH (BU ι) p) ∧
      Module.finrank ℚ (ratH (BU ι) p) ≤ Module.finrank ℚ (ratH (BU (Kap i₀)) p) +
        if 2 * c + 1 + 1 ≤ p then Module.finrank ℚ (ratH (BU ι) (p - (2 * c + 1 + 1))) else 0 := by
  have := isIso_uSphere_zero c hc
  have e := (kIso i₀ p).toLinearEquiv
  have : FiniteDimensional ℚ (ratH (sphereAction (ι := ι)).actionCat.singNerve p) :=
    Module.Finite.equiv e
  have h := finrank_base_le sphereAction continuous_sphereAct (2 * c + 1) (fibre_hz c hc)
    (uSphereTopIso c hc) (by omega) p hfin
  rw [← e.finrank_eq] at h
  exact h

include hc in
/-- **The Euler class.** -/
theorem exists_euler [SequentialSpace (torusU ι)] :
    ∃ x : ratH (singBar (torusU ι)) (2 * c + 1 + 1),
      ∀ z : ratH (BU (Kap i₀)) (2 * c + 1 + 1),
        SSet.homologyMap (jMap i₀) ratCoeff _ z ≠
          SSet.homologyMap (singBarMap (torusU ι).subtype continuous_subtype_val) ratCoeff _ x := by
  have := isIso_uSphere_zero c hc
  have : Nonempty ι := ⟨i₀⟩
  obtain ⟨x, hx⟩ := exists_not_mem_range_bundleProj sphereAction continuous_sphereAct (torusU ι)
    (2 * c) (fibre_hz c hc) (uSphereTopIso c hc) (isZero_torusSph_odd c)
  refine ⟨x, fun z hz => hx (SSet.homologyMap (kMap i₀) ratCoeff _ z) ?_⟩
  rw [← hz]
  have e : SSet.homologyMap (jMap i₀) ratCoeff (2 * c + 1 + 1) =
      SSet.homologyMap (kMap i₀) ratCoeff (2 * c + 1 + 1) ≫
        SSet.homologyMap (bundleProj (sphereAction (ι := ι))) ratCoeff (2 * c + 1 + 1) := by
    rw [← kMap_bundleProj]
    exact SSet.homologyMap_comp (f := kMap i₀) (g := bundleProj (sphereAction (ι := ι))) (R := ratCoeff) (n := 2 * c + 1 + 1)
  rw [e]
  rfl

end Bundle

end StableAdams.ConnectiveComplexKTheory
