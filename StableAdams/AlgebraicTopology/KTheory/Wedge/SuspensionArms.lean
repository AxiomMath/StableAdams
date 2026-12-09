module

public import StableAdams.AlgebraicTopology.KTheory.Wedge.Gluing
public import StableAdams.AlgebraicTopology.HopfInvariant.CharacteristicMap.SuspensionTime
import Mathlib.Tactic.Basify
import Mathlib.Tactic.Measurability.Init
import Mathlib.Topology.GDelta.MetrizableSpace
import StableAdams.Tactic.Extensions

@[expose] public section

set_option backward.privateInPublic true

/-! The closed suspended arms of a literal fat wedge. -/

noncomputable section

namespace StableAdams.SphereKTheory.ComplexTopologicalKTheory.KTheory.FatWedge

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

/-- The two suspended axis inclusions and their coordinate projections. -/
def suspensionFirstAxis (x₀ : X) (y₀ : Y) :
    C(Suspension X, Suspension (Space x₀ y₀)) :=
  Suspension.map (firstAxis x₀ y₀)

def suspensionSecondAxis (x₀ : X) (y₀ : Y) :
    C(Suspension Y, Suspension (Space x₀ y₀)) :=
  Suspension.map (secondAxis x₀ y₀)

def suspensionWedgeFirst (x₀ : X) (y₀ : Y) :
    C(Suspension (Space x₀ y₀), Suspension X) :=
  Suspension.map (wedgeFirst x₀ y₀)

def suspensionWedgeSecond (x₀ : X) (y₀ : Y) :
    C(Suspension (Space x₀ y₀), Suspension Y) :=
  Suspension.map (wedgeSecond x₀ y₀)

/-- The common meridian in the suspended wedge. -/
def suspensionWedgeMeridian (x₀ : X) (y₀ : Y) :
    C(unitInterval, Suspension (Space x₀ y₀)) :=
  ⟨fun t => Suspension.mk t (wedgePoint x₀ y₀),
    Suspension.continuous_mk.comp (continuous_id.prodMk continuous_const)⟩


private def firstArmRaw (x₀ : X) (y₀ : Y) (p : unitInterval × Space x₀ y₀) : Prop :=
  p.1 = 0 ∨ p.1 = 1 ∨ p.2 ∈ FirstArm x₀ y₀

private theorem firstArmRaw_respects (x₀ : X) (y₀ : Y)
    (p q : unitInterval × Space x₀ y₀) (h : Suspension.Rel (Space x₀ y₀) p q) :
    firstArmRaw x₀ y₀ p = firstArmRaw x₀ y₀ q := by
  apply propext
  rcases h with ⟨ht, hz | ho | hw⟩
  · simp [firstArmRaw, hz, ← ht]
  · simp [firstArmRaw, ho, ← ht]
  · cases Prod.ext ht hw
    rfl

def FirstSuspendedArm (x₀ : X) (y₀ : Y) : Set (Suspension (Space x₀ y₀)) :=
  {z | Suspension.lift (firstArmRaw x₀ y₀) (firstArmRaw_respects x₀ y₀) z}

@[simp] theorem mk_mem_firstSuspendedArm (x₀ : X) (y₀ : Y)
    (t : unitInterval) (w : Space x₀ y₀) :
    Suspension.mk t w ∈ FirstSuspendedArm x₀ y₀ ↔
      t = 0 ∨ t = 1 ∨ w ∈ FirstArm x₀ y₀ := by
  rfl

private def secondArmRaw (x₀ : X) (y₀ : Y) (p : unitInterval × Space x₀ y₀) : Prop :=
  p.1 = 0 ∨ p.1 = 1 ∨ p.2 ∈ SecondArm x₀ y₀

private theorem secondArmRaw_respects (x₀ : X) (y₀ : Y)
    (p q : unitInterval × Space x₀ y₀) (h : Suspension.Rel (Space x₀ y₀) p q) :
    secondArmRaw x₀ y₀ p = secondArmRaw x₀ y₀ q := by
  apply propext
  rcases h with ⟨ht, hz | ho | hw⟩
  · simp [secondArmRaw, hz, ← ht]
  · simp [secondArmRaw, ho, ← ht]
  · cases Prod.ext ht hw
    rfl

def SecondSuspendedArm (x₀ : X) (y₀ : Y) : Set (Suspension (Space x₀ y₀)) :=
  {z | Suspension.lift (secondArmRaw x₀ y₀) (secondArmRaw_respects x₀ y₀) z}

@[simp] theorem mk_mem_secondSuspendedArm (x₀ : X) (y₀ : Y)
    (t : unitInterval) (w : Space x₀ y₀) :
    Suspension.mk t w ∈ SecondSuspendedArm x₀ y₀ ↔
      t = 0 ∨ t = 1 ∨ w ∈ SecondArm x₀ y₀ := by
  rfl

theorem isClosed_firstSuspendedArm [T2Space Y] (x₀ : X) (y₀ : Y) :
    IsClosed (FirstSuspendedArm x₀ y₀) := by
  let q : unitInterval × Space x₀ y₀ → Suspension (Space x₀ y₀) :=
    fun p => Suspension.mk p.1 p.2
  have hq : Topology.IsQuotientMap q := isQuotientMap_quot_mk
  apply (hq.isClosed_preimage (s := FirstSuspendedArm x₀ y₀)).mp
  change IsClosed {p : unitInterval × Space x₀ y₀ |
    p.1 = 0 ∨ p.1 = 1 ∨ p.2 ∈ FirstArm x₀ y₀}
  have h : {p : unitInterval × Space x₀ y₀ |
      p.1 = 0 ∨ p.1 = 1 ∨ p.2 ∈ FirstArm x₀ y₀} =
      (Prod.fst ⁻¹' ({0} : Set unitInterval)) ∪
      (Prod.fst ⁻¹' ({1} : Set unitInterval)) ∪
      (Prod.snd ⁻¹' FirstArm x₀ y₀) := by
    ext p
    simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_preimage, Set.mem_singleton_iff]
    tauto
  rw [h]
  exact ((isClosed_singleton.preimage continuous_fst).union
    (isClosed_singleton.preimage continuous_fst)).union
      ((isClosed_firstArm x₀ y₀).preimage continuous_snd)

theorem isClosed_secondSuspendedArm [T2Space X] (x₀ : X) (y₀ : Y) :
    IsClosed (SecondSuspendedArm x₀ y₀) := by
  let q : unitInterval × Space x₀ y₀ → Suspension (Space x₀ y₀) :=
    fun p => Suspension.mk p.1 p.2
  have hq : Topology.IsQuotientMap q := isQuotientMap_quot_mk
  apply (hq.isClosed_preimage (s := SecondSuspendedArm x₀ y₀)).mp
  change IsClosed {p : unitInterval × Space x₀ y₀ |
    p.1 = 0 ∨ p.1 = 1 ∨ p.2 ∈ SecondArm x₀ y₀}
  have h : {p : unitInterval × Space x₀ y₀ |
      p.1 = 0 ∨ p.1 = 1 ∨ p.2 ∈ SecondArm x₀ y₀} =
      (Prod.fst ⁻¹' ({0} : Set unitInterval)) ∪
      (Prod.fst ⁻¹' ({1} : Set unitInterval)) ∪
      (Prod.snd ⁻¹' SecondArm x₀ y₀) := by
    ext p
    simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_preimage, Set.mem_singleton_iff]
    tauto
  rw [h]
  exact ((isClosed_singleton.preimage continuous_fst).union
    (isClosed_singleton.preimage continuous_fst)).union
      ((isClosed_secondArm x₀ y₀).preimage continuous_snd)

theorem suspendedArms_cover (x₀ : X) (y₀ : Y) :
    FirstSuspendedArm x₀ y₀ ∪ SecondSuspendedArm x₀ y₀ = Set.univ := by
  apply Set.eq_univ_iff_forall.mpr
  intro z
  obtain ⟨t, w, rfl⟩ := Suspension.exists_rep z
  rcases w.2 with hx | hy
  · exact Or.inr ((mk_mem_secondSuspendedArm x₀ y₀ t w).mpr (Or.inr (Or.inr hx)))
  · exact Or.inl ((mk_mem_firstSuspendedArm x₀ y₀ t w).mpr (Or.inr (Or.inr hy)))

theorem suspendedFirstAxis_retract (x₀ : X) (y₀ : Y)
    (z : Suspension (Space x₀ y₀)) (hz : z ∈ FirstSuspendedArm x₀ y₀) :
    Suspension.map (firstAxis x₀ y₀)
      (Suspension.map (wedgeFirst x₀ y₀) z) = z := by
  obtain ⟨t, w, rfl⟩ := Suspension.exists_rep z
  rcases (mk_mem_firstSuspendedArm x₀ y₀ t w).mp hz with h0 | h1 | hw
  · subst t
    exact Suspension.mk_zero _ _
  · subst t
    exact Suspension.mk_one _ _
  · simp only [Suspension.map_mk]
    congr 1
    apply Subtype.ext
    exact Prod.ext rfl hw.symm

theorem suspendedSecondAxis_retract (x₀ : X) (y₀ : Y)
    (z : Suspension (Space x₀ y₀)) (hz : z ∈ SecondSuspendedArm x₀ y₀) :
    Suspension.map (secondAxis x₀ y₀)
      (Suspension.map (wedgeSecond x₀ y₀) z) = z := by
  obtain ⟨t, w, rfl⟩ := Suspension.exists_rep z
  rcases (mk_mem_secondSuspendedArm x₀ y₀ t w).mp hz with h0 | h1 | hw
  · subst t
    exact Suspension.mk_zero _ _
  · subst t
    exact Suspension.mk_one _ _
  · simp only [Suspension.map_mk]
    congr 1
    apply Subtype.ext
    exact Prod.ext hw.symm rfl

theorem suspendedArms_intersection_meridians (x₀ : X) (y₀ : Y)
    (z : Suspension (Space x₀ y₀))
    (hX : z ∈ FirstSuspendedArm x₀ y₀)
    (hY : z ∈ SecondSuspendedArm x₀ y₀) :
    Suspension.map (wedgeFirst x₀ y₀) z =
        Suspension.mk (StableAdams.SphereKTheory.HopfSuspensionHemisphere.suspensionTime z) x₀ ∧
      Suspension.map (wedgeSecond x₀ y₀) z =
        Suspension.mk (StableAdams.SphereKTheory.HopfSuspensionHemisphere.suspensionTime z) y₀ := by
  obtain ⟨t, w, rfl⟩ := Suspension.exists_rep z
  rcases (mk_mem_firstSuspendedArm x₀ y₀ t w).mp hX with h0 | h1 | hx
  · subst t
    exact ⟨Suspension.mk_zero _ _, Suspension.mk_zero _ _⟩
  · subst t
    exact ⟨Suspension.mk_one _ _, Suspension.mk_one _ _⟩
  rcases (mk_mem_secondSuspendedArm x₀ y₀ t w).mp hY with h0 | h1 | hy
  · subst t
    exact ⟨Suspension.mk_zero _ _, Suspension.mk_zero _ _⟩
  · subst t
    exact ⟨Suspension.mk_one _ _, Suspension.mk_one _ _⟩
  have hw := arms_intersection_point x₀ y₀ w hx hy
  subst w
  exact ⟨rfl, rfl⟩

end StableAdams.SphereKTheory.ComplexTopologicalKTheory.KTheory.FatWedge
