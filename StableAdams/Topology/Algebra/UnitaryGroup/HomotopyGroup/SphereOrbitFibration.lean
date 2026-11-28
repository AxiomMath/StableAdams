module

public import StableAdams.Topology.Algebra.UnitaryGroup.SphereAction
public import Mathlib.Topology.FiberBundle.Trivialization
public import StableAdams.Topology.Homotopy.SerreFibration.CubeLifting
import Mathlib.Analysis.Normed.Algebra.GelfandRadius
import Mathlib.Tactic.Measurability.Init
import StableAdams.Topology.Homotopy.SerreFibration.LocallyTrivial
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The orbit map `U(ι) → S(ℂ^ι)` is a locally trivial Serre fibration with fibre the stabilizer

For `i₀ : ι`, the orbit map `orbP i₀ : g ↦ g⋆ e_{i₀}` of the unit-sphere action (`sphereAct`) is
locally trivial with fibre the stabilizer `sphereStab i₀`. Over the chart `{y | ⟪y₀, y⟫ ≠ 0}` the section is
`y ↦ transport y₀ y · sphM₀`, the continuous local transport (`transport`, `transport_mulVec`,
`transport_mem_unitary`) composed with a fixed unitary `sphM₀` sending `e_{i₀}` to `y₀`
(`exists_unitary_mulVec_eq`). The trivialization is `g ↦ (g⋆ e, g · S(g⋆ e))` with inverse `(y, h) ↦ h · S(y)⋆`.

* **`sphereTriv i₀ y₀ : Bundle.Trivialization (sphereStab i₀) (orbP i₀)`**, with base set the chart;
* **`isSerreFibration_orbP`**: `orbP i₀` is a Serre fibration (`isSerreFibration_of_locallyTrivial`).

For `ι = Fin (n+1)` this is the fibration `U(n) → U(n+1) → S^{2n+1}` underlying unitary stability.
-/

noncomputable section

open Matrix Set Topology StableAdams.ConnectiveComplexKTheory

attribute [local instance] Classical.propDecidable

namespace StableAdams.ConnectiveComplexKTheory.KGeom

variable {ι : Type} [Fintype ι] [DecidableEq ι] (i₀ : ι)

/-- The orbit map `g ↦ g⋆ e_{i₀}`. -/
def orbP : C(UG ι, USphere ι) :=
  ⟨fun g => sphereAct (basePt i₀) g,
    ((continuous_star.comp (continuous_subtype_val (p := fun g : Matrix ι ι ℂ => g ∈ unitary (Matrix ι ι ℂ)))).matrix_mulVec
      continuous_const).subtype_mk _⟩

theorem orbP_val (g : UG ι) : (orbP i₀ g).1 = star (g : Matrix ι ι ℂ) *ᵥ (basePt i₀).1 := rfl

variable (y₀ : USphere ι)

/-- A unitary sending `e_{i₀}` to `y₀`. -/
def sphM₀ : Matrix ι ι ℂ := (exists_unitary_mulVec_eq i₀ y₀).choose

variable {i₀} in
theorem sphM₀_mem : sphM₀ i₀ y₀ ∈ unitary (Matrix ι ι ℂ) := (exists_unitary_mulVec_eq i₀ y₀).choose_spec.1

variable {i₀} in
theorem sphM₀_e : sphM₀ i₀ y₀ *ᵥ (basePt i₀).1 = y₀.1 := (exists_unitary_mulVec_eq i₀ y₀).choose_spec.2

/-- The chart `{y | ⟪y₀, y⟫ ≠ 0}`. -/
def sChart : Set (USphere ι) := {y | hip y₀.1 y.1 ≠ 0}

variable {i₀} in
theorem isOpen_sChart : IsOpen (sChart y₀) :=
  isOpen_ne_fun (continuous_hip.comp (continuous_const.prodMk continuous_subtype_val)) continuous_const

variable {i₀} in
theorem mem_sChart_self : y₀ ∈ sChart y₀ := by
  change hip y₀.1 y₀.1 ≠ 0
  rw [y₀.2]; exact one_ne_zero

/-- The section matrix `transport y₀ y · sphM₀`. -/
def sphSecM (y : USphere ι) : Matrix ι ι ℂ := transport y₀.1 y.1 * sphM₀ i₀ y₀

variable {i₀} in
theorem sphSecM_mem {y : USphere ι} (hy : y ∈ sChart y₀) : sphSecM i₀ y₀ y ∈ unitary (Matrix ι ι ℂ) :=
  Submonoid.mul_mem _ (transport_mem_unitary y₀.2 y.2 hy) (sphM₀_mem y₀)

variable {i₀} in
theorem sphSecM_e {y : USphere ι} (hy : y ∈ sChart y₀) : sphSecM i₀ y₀ y *ᵥ (basePt i₀).1 = y.1 := by
  rw [sphSecM, ← mulVec_mulVec, sphM₀_e, transport_mulVec y₀.2 y.2 hy]

/-- The section, totally defined. -/
def sphSecU (y : USphere ι) : UG ι := if h : y ∈ sChart y₀ then ⟨sphSecM i₀ y₀ y, sphSecM_mem y₀ h⟩ else 1

variable {i₀} in
theorem sphSecU_of {y : USphere ι} (h : y ∈ sChart y₀) : (sphSecU i₀ y₀ y : Matrix ι ι ℂ) = sphSecM i₀ y₀ y := by
  simp only [sphSecU, h, ↓reduceDIte]

variable {i₀} in
theorem star_sphSecU_y {y : USphere ι} (h : y ∈ sChart y₀) :
    star (sphSecU i₀ y₀ y : Matrix ι ι ℂ) *ᵥ y.1 = (basePt i₀).1 := by
  rw [← sphSecM_e y₀ h, ← sphSecU_of y₀ h, mulVec_mulVec, Unitary.star_mul_self_of_mem (sphSecU i₀ y₀ y).2, one_mulVec]

variable {i₀} in
theorem sph_stab_mem {g : UG ι} (h : orbP i₀ g ∈ sChart y₀) : g * sphSecU i₀ y₀ (orbP i₀ g) ∈ sphereStab i₀ := by
  change star ((g : Matrix ι ι ℂ) * (sphSecU i₀ y₀ (orbP i₀ g) : Matrix ι ι ℂ)) *ᵥ _ = _
  rw [star_mul, ← mulVec_mulVec]
  have := star_sphSecU_y (i₀ := i₀) y₀ h
  rw [orbP_val] at this
  exact this

/-- The fibre coordinate. -/
def sphFibC (g : UG ι) : sphereStab i₀ :=
  if h : orbP i₀ g ∈ sChart y₀ then ⟨g * sphSecU i₀ y₀ (orbP i₀ g), sph_stab_mem y₀ h⟩ else 1

variable {i₀} in
theorem sphFibC_of {g : UG ι} (h : orbP i₀ g ∈ sChart y₀) :
    ((sphFibC i₀ y₀ g : UG ι) : Matrix ι ι ℂ) = (g : Matrix ι ι ℂ) * sphSecM i₀ y₀ (orbP i₀ g) := by
  simp only [sphFibC, h, ↓reduceDIte]
  change (g : Matrix ι ι ℂ) * (sphSecU i₀ y₀ (orbP i₀ g) : Matrix ι ι ℂ) = _
  rw [sphSecU_of y₀ h]

/-- The inverse of the trivialization. -/
def sphInvT (q : USphere ι × sphereStab i₀) : UG ι := (q.2 : UG ι) * star (sphSecU i₀ y₀ q.1)

variable {i₀} in
theorem orbP_sphInvT (q : USphere ι × sphereStab i₀) (h : q.1 ∈ sChart y₀) : orbP i₀ (sphInvT i₀ y₀ q) = q.1 := by
  apply Subtype.ext
  rw [orbP_val]
  change star ((q.2 : Matrix ι ι ℂ) * star (sphSecU i₀ y₀ q.1 : Matrix ι ι ℂ)) *ᵥ _ = _
  rw [star_mul, star_star, ← mulVec_mulVec]
  have hs : star ((q.2 : UG ι) : Matrix ι ι ℂ) *ᵥ (basePt i₀).1 = (basePt i₀).1 := q.2.2
  rw [hs, sphSecU_of y₀ h, sphSecM_e y₀ h]

variable {i₀} in
theorem continuous_sphSecM_on : ContinuousOn (sphSecM i₀ y₀) (sChart y₀) := by
  rw [continuousOn_iff_continuous_domRestrict]
  exact (continuous_transport_comp continuous_const (continuous_subtype_val.comp continuous_subtype_val)
    fun y => y.2).mul continuous_const

variable {i₀} in
theorem continuousOn_sphFibC : ContinuousOn (sphFibC i₀ y₀) (orbP i₀ ⁻¹' sChart y₀) := by
  rw [(Topology.IsInducing.subtypeVal.comp Topology.IsInducing.subtypeVal).continuousOn_iff]
  have hm : ContinuousOn (fun g : UG ι => (g : Matrix ι ι ℂ) * sphSecM i₀ y₀ (orbP i₀ g)) (orbP i₀ ⁻¹' sChart y₀) :=
    continuous_subtype_val.continuousOn.mul
      ((continuous_sphSecM_on y₀).comp (orbP i₀).continuous.continuousOn fun _ hg => hg)
  exact hm.congr fun g hg => sphFibC_of y₀ hg

variable {i₀} in
theorem continuousOn_sphInvT : ContinuousOn (sphInvT i₀ y₀) (sChart y₀ ×ˢ (univ : Set (sphereStab i₀))) := by
  rw [Topology.IsInducing.subtypeVal.continuousOn_iff]
  have hm : ContinuousOn (fun q : USphere ι × sphereStab i₀ =>
      ((q.2 : UG ι) : Matrix ι ι ℂ) * star (sphSecM i₀ y₀ q.1)) (sChart y₀ ×ˢ (univ : Set (sphereStab i₀))) :=
    (continuous_subtype_val.comp (continuous_subtype_val.comp continuous_snd)).continuousOn.mul
      (continuous_star.comp_continuousOn ((continuous_sphSecM_on y₀).comp continuous_fst.continuousOn
        fun _ hq => hq.1))
  refine hm.congr fun q hq => ?_
  change ((q.2 : UG ι) : Matrix ι ι ℂ) * star (sphSecU i₀ y₀ q.1 : Matrix ι ι ℂ) = _
  rw [sphSecU_of y₀ hq.1]

/-- **The local trivialization of the orbit map over a chart.** -/
def sphereTriv : Bundle.Trivialization (sphereStab i₀) (orbP i₀) where
  toFun g := (orbP i₀ g, sphFibC i₀ y₀ g)
  invFun := sphInvT i₀ y₀
  source := orbP i₀ ⁻¹' sChart y₀
  target := sChart y₀ ×ˢ univ
  map_source' _ h := ⟨h, mem_univ _⟩
  map_target' q hq := by
    change orbP i₀ (sphInvT i₀ y₀ q) ∈ sChart y₀
    rw [orbP_sphInvT y₀ q hq.1]; exact hq.1
  left_inv' g h := by
    apply Subtype.ext
    change ((sphFibC i₀ y₀ g : UG ι) : Matrix ι ι ℂ) * star (sphSecU i₀ y₀ (orbP i₀ g) : Matrix ι ι ℂ) = g
    rw [sphFibC_of y₀ h, ← sphSecU_of y₀ h, Matrix.mul_assoc, Unitary.mul_star_self_of_mem (sphSecU i₀ y₀ _).2,
      Matrix.mul_one]
  right_inv' q hq := by
    have h1 := orbP_sphInvT y₀ q hq.1
    refine Prod.ext h1 ?_
    have h2 : orbP i₀ (sphInvT i₀ y₀ q) ∈ sChart y₀ := by rw [h1]; exact hq.1
    apply Subtype.ext; apply Subtype.ext
    change ((sphFibC i₀ y₀ (sphInvT i₀ y₀ q) : UG ι) : Matrix ι ι ℂ) = ((q.2 : UG ι) : Matrix ι ι ℂ)
    rw [sphFibC_of y₀ h2, h1, ← sphSecU_of y₀ hq.1]
    change (q.2 : Matrix ι ι ℂ) * star (sphSecU i₀ y₀ q.1 : Matrix ι ι ℂ) * (sphSecU i₀ y₀ q.1 : Matrix ι ι ℂ) = _
    rw [Matrix.mul_assoc, Unitary.star_mul_self_of_mem (sphSecU i₀ y₀ _).2, Matrix.mul_one]
  open_source := (isOpen_sChart y₀).preimage (orbP i₀).continuous
  open_target := (isOpen_sChart y₀).prod isOpen_univ
  continuousOn_toFun := (orbP i₀).continuous.continuousOn.prodMk (continuousOn_sphFibC y₀)
  continuousOn_invFun := continuousOn_sphInvT y₀
  baseSet := sChart y₀
  open_baseSet := isOpen_sChart y₀
  source_eq := rfl
  target_eq := rfl
  proj_toFun _ _ := rfl

/-- **The orbit map `U(ι) → S(ℂ^ι)` is a Serre fibration.** -/
theorem isSerreFibration_orbP : StableAdams.ArithmeticFractureSquare.Serre.IsSerreFibration (orbP i₀) :=
  StableAdams.ArithmeticFractureSquare.Serre.isSerreFibration_of_locallyTrivial (F := sphereStab i₀) fun y =>
    ⟨sphereTriv i₀ y, mem_sChart_self y⟩

end StableAdams.ConnectiveComplexKTheory.KGeom
