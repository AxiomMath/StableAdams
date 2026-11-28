module

public import StableAdams.Topology.FiberBundle.Join.CircleBundle
public import StableAdams.Topology.FiberBundle.Join.PrincipalBundle
public import StableAdams.Topology.FiberBundle.Join.MilnorComparison
public import StableAdams.AlgebraicTopology.BarConstruction.Principal.Naturality
import Mathlib.Tactic.Linter.Style
import Mathlib.Topology.Connected.Separation
import Mathlib.Topology.Separation.CompletelyRegular
import StableAdams.Topology.Compactness.CompactlyGenerated.IsGeneratedBy
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The Milnor and analytic circle bundles as principal bundles, and the map `Φ`

* `PrincipalBundle.transport`: a locally trivial principal bundle transported along
  homeomorphisms of total spaces and bases commuting with projections and actions.
* `bundleEM D : E^M D → B^M D` for a discrete group `D` (local coordinate Milnor model
  `StableAdams.ArithmeticFractureSquare.CircleJoin.EM D`, converted right action `x · d = op d • x = d⁻¹ • x`): the
  principal charts are those of the join bundle `bundleJ D`, transported along the
  homeomorphism `ejEquivEM D : E^J D ≃ₜ E^M D` and the induced base homeomorphism
  `bjEquivBM D : B^J D ≃ₜ B^M D`.
* `bundleET : E_T → B_T` (converted right action `z · u = op u • z = u⁻¹ z`): the principal
  charts are the actual local trivializations `CircleJoin.chart i` over `U_i = {z_i ≠ 0}`.
* `homPhi θ`: the bundle map `Φ_θ : E^M G → E_T` over `B^M θ`, along `θ : G →* T`.
-/

open Set Topology StableAdams.SectionedFibrationClassification StableAdams.ArithmeticFractureSquare.CompactTest MulOpposite StableAdams.ArithmeticFractureSquare.TopJoin
  StableAdams.ArithmeticFractureSquare.Bar StableAdams.ArithmeticFractureSquare.BarBorel

set_option linter.unusedSectionVars false

noncomputable section

universe u

namespace StableAdams.ArithmeticFractureSquare.TeichBar

/-! ### Transport of principal bundles -/

section Transport

variable {E B H E' B' : Type u} [TopologicalSpace E] [TopologicalSpace B] [TopologicalSpace H]
  [Group H] [TopologicalSpace E'] [TopologicalSpace B']
  {π : C(E, B)} {α : ContRightAction E H} {π' : C(E', B')} {α' : ContRightAction E' H}
  (eE : E ≃ₜ E') (eB : B ≃ₜ B') (hπ : ∀ e, π' (eE e) = eB (π e))
  (hα : ∀ e h, eE (α.act e h) = α'.act (eE e) h)

include hπ in
theorem π_symm (e' : E') : π (eE.symm e') = eB.symm (π' e') := by
  rw [eq_comm, Homeomorph.symm_apply_eq, ← hπ, Homeomorph.apply_symm_apply]

/-- A principal chart transported along homeomorphisms. -/
def chartTransport (c : PrincipalChart π α) : PrincipalChart π' α' where
  U := eB.symm ⁻¹' c.U
  isOpen_U := c.isOpen_U.preimage eB.symm.continuous
  sec b := eE (c.sec ⟨eB.symm b, b.2⟩)
  continuous_sec := eE.continuous.comp (c.continuous_sec.comp
    ((eB.symm.continuous.comp continuous_subtype_val).subtype_mk _))
  π_sec b := by rw [hπ, c.π_sec, Homeomorph.apply_symm_apply]
  coord e' := c.coord (eE.symm e')
  continuousOn_coord := c.continuousOn_coord.comp eE.symm.continuous.continuousOn
    fun e' he' => by
      show π (eE.symm e') ∈ c.U
      rw [π_symm eE eB hπ]; exact he'
  sec_act_coord e' he' := by
    have hm : π (eE.symm e') ∈ c.U := by rw [π_symm eE eB hπ]; exact he'
    have hs : (⟨eB.symm (π' e'), he'⟩ : c.U) = ⟨π (eE.symm e'), hm⟩ :=
      Subtype.ext (π_symm eE eB hπ e').symm
    rw [← hα, hs, c.sec_act_coord _ hm, Homeomorph.apply_symm_apply]
  coord_sec_act b h := by
    rw [← hα, Homeomorph.symm_apply_apply, c.coord_sec_act]

/-- **A principal bundle transported along homeomorphisms** of total spaces and bases. -/
def PrincipalBundle.transport (P : PrincipalBundle E B H) (eE : E ≃ₜ E') (eB : B ≃ₜ B')
    (π' : C(E', B')) (α' : ContRightAction E' H) (hπ : ∀ e, π' (eE e) = eB (P.π e))
    (hα : ∀ e h, eE (P.α.act e h) = α'.act (eE e) h) : PrincipalBundle E' B' H where
  π := π'
  α := α'
  π_act e' h := by
    obtain ⟨e, rfl⟩ := eE.surjective e'
    rw [← hα, hπ, hπ, P.π_act]
  exists_chart b' := by
    obtain ⟨c, hc⟩ := P.exists_chart (eB.symm b')
    exact ⟨chartTransport eE eB hπ hα c, hc⟩

end Transport

/-! ### `E^M D → B^M D` for a discrete group -/

section Milnor

open StableAdams.ArithmeticFractureSquare.CircleJoin

variable (D : Type u) [Group D] [TopologicalSpace D] [DiscreteTopology D]

instance : IsGeneratedBy tests.{u} (EM D) :=
  (ejEquivEM D).isQuotientMap.isGeneratedBy

instance : IsGeneratedBy tests.{u} (BM D) := (isQuotientMap_πM (D := D)).isGeneratedBy

instance : UCompactlyGeneratedSpace.{u} (BM D) :=
  (isGeneratedBy_iff_uCompactlyGeneratedSpace _).1 inferInstance

theorem ejEquivEM_rightAct (z : EJ D) (h : D) :
    ejEquivEM D (rightAct z h) = op h • ejEquivEM D z := toEM_rightAct z h

/-- The base comparison `B^J D → B^M D`. -/
def bjToBM : C(BJ D, BM D) where
  toFun := Quotient.lift (fun z => πM (ejEquivEM D z)) fun a b hab => by
    obtain ⟨h, rfl⟩ := projBJ_eq_projBJ_iff.1 (Quotient.sound hab : projBJ a = projBJ b)
    show πM (ejEquivEM D (rightAct b h)) = πM (ejEquivEM D b)
    rw [ejEquivEM_rightAct, πM_op_smul]
  continuous_toFun := Continuous.quotient_lift (continuous_πM.comp (ejEquivEM D).continuous) _

/-- The base comparison `B^M D → B^J D`. -/
def bmToBJ : C(BM D, BJ D) where
  toFun := Quotient.lift (fun t => projBJ ((ejEquivEM D).symm t)) fun a b hab => by
    obtain ⟨g, rfl⟩ := πM_eq_iff.1 (Quotient.sound hab : πM a = πM b)
    show projBJ ((ejEquivEM D).symm (g • b)) = projBJ ((ejEquivEM D).symm b)
    have : g • b = ejEquivEM D (rightAct ((ejEquivEM D).symm b) g⁻¹) := by
      rw [ejEquivEM_rightAct, Homeomorph.apply_symm_apply, op_smul_eq, inv_inv]
    rw [this, Homeomorph.symm_apply_apply, projBJ_rightAct]
  continuous_toFun :=
    Continuous.quotient_lift (continuous_projBJ.comp (ejEquivEM D).symm.continuous) _

theorem bjToBM_projBJ (z : EJ D) : bjToBM D (projBJ z) = πM (ejEquivEM D z) := rfl

theorem bmToBJ_πM (t : EM D) : bmToBJ D (πM t) = projBJ ((ejEquivEM D).symm t) := rfl

/-- **`B^J D ≃ₜ B^M D`**, induced by `ejEquivEM D`. -/
def bjEquivBM : BJ D ≃ₜ BM D where
  toFun := bjToBM D
  invFun := bmToBJ D
  left_inv b := by
    obtain ⟨z, rfl⟩ := projBJ_surjective b
    rw [bjToBM_projBJ, bmToBJ_πM, Homeomorph.symm_apply_apply]
  right_inv b := by
    obtain ⟨t, rfl⟩ := (isQuotientMap_πM (D := D)).surjective b
    rw [bmToBJ_πM, bjToBM_projBJ, Homeomorph.apply_symm_apply]
  continuous_toFun := (bjToBM D).continuous
  continuous_invFun := (bmToBJ D).continuous

/-- The converted right action `x · d = op d • x` on `E^M D` as CGWH action data. -/
def actEM : ContRightAction (EM D) D :=
  haveI := continuousSMul_of_discrete (D := D)
  contRightActionOf (fun x d => op d • x) (fun x => one_smul _ x)
    (fun x g h => by rw [op_mul, mul_smul])
    (show Continuous fun p : EM D × D => p.2⁻¹ • p.1 from continuous_snd.inv.smul continuous_fst)

/-- The projection `E^M D → B^M D`. -/
def projEM : C(EM D, BM D) := ⟨πM, continuous_πM⟩

/-- **`E^M D → B^M D` is a locally trivial principal right `D`-bundle** (converted action). -/
def bundleEM : PrincipalBundle (EM D) (BM D) D :=
  PrincipalBundle.transport (bundleJ D) (ejEquivEM D) (bjEquivBM D) (projEM D) (actEM D)
    (fun e => (bjToBM_projBJ D e).symm) (fun e h => ejEquivEM_rightAct D e h)

@[simp] theorem bundleEM_π (t : EM D) : (bundleEM D).π t = πM t := rfl
@[simp] theorem bundleEM_act (t : EM D) (d : D) : (bundleEM D).α.act t d = op d • t := rfl

end Milnor

/-! ### `E_T → B_T` -/

section Analytic

open StableAdams.ArithmeticFractureSquare.CircleJoin

instance : IsGeneratedBy tests.{0} ET := (isGeneratedBy_iff_uCompactlyGeneratedSpace _).2 inferInstance

/-- The converted right action `z · u = op u • z` on `E_T` as CGWH action data. -/
def actET : ContRightAction ET Circle :=
  contRightActionOf (fun z u => op u • z) (fun z => one_smul _ z)
    (fun z g h => by rw [op_mul, mul_smul])
    ((continuous_op.comp continuous_snd).smul continuous_fst)

theorem circleOf_mul (c : Circle) {a : ℂ} (ha : a ≠ 0) :
    circleOf ((c : ℂ) * a) = c * circleOf a := by
  have hca : (c : ℂ) * a ≠ 0 := mul_ne_zero (Circle.coe_ne_zero c) ha
  apply Circle.ext
  rw [coe_circleOf hca, Circle.coe_mul, coe_circleOf ha, norm_mul, Circle.norm_coe, one_mul,
    mul_div_assoc]

theorem chart_op_smul (i : ℕ) (z : ET) (hz : z ∈ (chart i).source) (h : Circle) :
    chart i (op h • z) = (πC z, (chart i z).2 * h) := by
  have hz' : z.1 i ≠ 0 := mem_U_π.1 hz
  rw [chart_apply, chart_apply]
  refine Prod.ext (π_smul _ _) ?_
  show (circleOf ((op h • z).1 i))⁻¹ = (circleOf (z.1 i))⁻¹ * h
  rw [smul_val, Finsupp.smul_apply, smul_eq_mul,
    show cfac (op h) = ((h⁻¹ : Circle) : ℂ) from rfl, circleOf_mul _ hz', mul_inv_rev, inv_inv]

/-- The principal chart of `E_T → B_T` over `U_i`: the actual local trivialization `chart i`. -/
def chartET (i : ℕ) : PrincipalChart πC actET :=
  PrincipalChart.ofTrivialization (chart i) (fun z hz h => chart_op_smul i z hz h)
    (fun _ _ => π_smul _ _)

theorem chartET_U (i : ℕ) : (chartET i).U = U i := rfl

theorem chartET_coord (i : ℕ) (z : ET) : (chartET i).coord z = (circleOf (z.1 i))⁻¹ := rfl

/-- **`E_T → B_T` is a locally trivial principal right `T`-bundle** (converted action), with
principal charts the actual local trivializations over `U_i`. -/
def bundleET : PrincipalBundle ET BT Circle where
  π := πC
  α := actET
  π_act z u := π_smul _ _
  exists_chart b := by
    obtain ⟨i, hi⟩ := exists_mem_U b
    exact ⟨chartET i, hi⟩

@[simp] theorem bundleET_π (z : ET) : bundleET.π z = π z := rfl
@[simp] theorem bundleET_act (z : ET) (u : Circle) : bundleET.α.act z u = op u • z := rfl

end Analytic

/-! ### The bundle map `Φ_θ` -/

section Phi

open StableAdams.ArithmeticFractureSquare.CircleJoin

variable {G : Type} [Group G] [TopologicalSpace G] [DiscreteTopology G] (θ : G →* Circle)

/-- **`Φ_θ : E^M G → E_T` as a bundle map** along `θ`, over `f = B^M θ`. -/
def homPhi : PrincipalBundle.Hom (bundleEM G) bundleET where
  φ := θ
  continuous_φ := continuous_of_discreteTopology
  Φ := ⟨Phi θ, continuous_Phi θ⟩
  f := ⟨BMtheta θ, continuous_BMtheta θ⟩
  Φ_act e g := Phi_op_smul θ g e
  π_Φ e := (BMtheta_πM θ e).symm

@[simp] theorem homPhi_φ (g : G) : (homPhi θ).φ g = θ g := rfl
@[simp] theorem homPhi_Φ (t : EM G) : (homPhi θ).Φ t = Phi θ t := rfl
@[simp] theorem homPhi_f (b : BM G) : (homPhi θ).f b = BMtheta θ b := rfl

end Phi

end StableAdams.ArithmeticFractureSquare.TeichBar
