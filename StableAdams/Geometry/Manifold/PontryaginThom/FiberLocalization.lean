module

public import StableAdams.Geometry.Manifold.PontryaginThom.ThomCollapse
import Mathlib.RingTheory.WittVector.IsPoly
import Mathlib.Tactic.Basify
import Mathlib.Tactic.ENatToNat
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.Linter.Style
import Mathlib.Tactic.ReduceModChar
import Mathlib.Tactic.TypeStar
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Localizing a sphere-valued loop away from its antipode fiber

A normalized straight chord from a sphere-valued loop to its basepoint can vanish
only when it starts at the antipode. Given a cutoff `SphereLocalizationData p A`, zero on the
antipode fiber `loopAntipodeFiber p` and one on a set `A`, the chord deformation gives a loop
`SphereLocalizationData.loop` homotopic to `p` rel the cube boundary
(`SphereLocalizationData.homotopic`) and equal to the basepoint on `A`
(`SphereLocalizationData.loop_eq_base_of_mem`).

`ptNorthPole_eq_neg_southPole`: the northern target pole is the antipode of the south pole.
-/

noncomputable section

open scoped Topology unitInterval RealInnerProductSpace
open Metric Set Topology.Homotopy

namespace StableAdams.ArithmeticFractureSquare.PontryaginThomDegree.SpherePi

section SphereLocalization

variable {N E : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {x : UnitSphere E}

/-- The points at which a sphere-valued loop is antipodal to its basepoint. -/
def loopAntipodeFiber (p : Ω^ N (UnitSphere E) x) : Set (I^N) :=
  {t | p t = -x}

/-- A cutoff which is zero on the antipode fiber and one on the set to be
collapsed to the basepoint. -/
structure SphereLocalizationData (p : Ω^ N (UnitSphere E) x) (A : Set (I^N)) where
  cutoff : C(I^N, ℝ)
  cutoff_zero : Set.EqOn cutoff 0 (loopAntipodeFiber p)
  cutoff_one : Set.EqOn cutoff 1 A
  cutoff_mem_Icc : ∀ t, cutoff t ∈ Set.Icc (0 : ℝ) 1

namespace SphereLocalizationData

variable {p : Ω^ N (UnitSphere E) x} {A : Set (I^N)}
  (L : SphereLocalizationData p A)

/-- A chord from `p t` to the basepoint cannot vanish when its parameter is zero
at antipodal starting points. -/
private lemma chordToBase_ne_zero (t : I^N) (s : ℝ)
    (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (hzero : p t = -x → s = 0) :
    (1 - s) • (p t : E) + s • (x : E) ≠ 0 := by
  by_cases hanti : p t = -x
  · have hp0 : (p t : E) ≠ 0 := by
      intro hp
      have hnorm := UnitSphere.norm_coe (p t)
      rw [hp, norm_zero] at hnorm
      norm_num at hnorm
    simpa [hzero hanti] using hp0
  · exact chord_ne_zero (UnitSphere.norm_coe (p t)) (UnitSphere.norm_coe x)
      (UnitSphere.coe_ne_neg_coe hanti) hs0 hs1

/-- The unnormalized endpoint of the localization chord. -/
def raw : C(I^N, E) where
  toFun t := (1 - L.cutoff t) • (p t : E) + L.cutoff t • (x : E)
  continuous_toFun := by
    have hp : Continuous fun t : I^N => (p t : E) :=
      continuous_subtype_val.comp (map_continuous p.1)
    exact ((continuous_const.sub (map_continuous L.cutoff)).smul hp).add
      ((map_continuous L.cutoff).smul continuous_const)

@[simp] lemma raw_apply (t : I^N) :
    L.raw t = (1 - L.cutoff t) • (p t : E) + L.cutoff t • (x : E) := rfl

lemma raw_ne_zero (t : I^N) : L.raw t ≠ 0 := by
  exact chordToBase_ne_zero t (L.cutoff t)
    (L.cutoff_mem_Icc t).1 (L.cutoff_mem_Icc t).2 fun ht => L.cutoff_zero ht

/-- The localized sphere map, obtained by normalizing the chord endpoint. -/
def map : C(I^N, UnitSphere E) :=
  normalizeMap L.raw L.raw_ne_zero

@[simp] lemma map_coe (t : I^N) :
    (L.map t : E) = ‖L.raw t‖⁻¹ • L.raw t := rfl

lemma raw_eq_base_of_map_eq_base {t : I^N} (ht : p t = x) :
    L.raw t = (x : E) := by
  rw [L.raw_apply, ht, ← add_smul]
  simp

lemma map_eq_base_of_map_eq_base {t : I^N} (ht : p t = x) :
    L.map t = x := by
  apply Subtype.ext
  rw [L.map_coe, L.raw_eq_base_of_map_eq_base ht, UnitSphere.norm_coe]
  simp

lemma raw_eq_base_of_mem {t : I^N} (ht : t ∈ A) : L.raw t = (x : E) := by
  rw [L.raw_apply, L.cutoff_one ht]
  simp

lemma map_eq_base_of_mem {t : I^N} (ht : t ∈ A) : L.map t = x := by
  apply Subtype.ext
  rw [L.map_coe, L.raw_eq_base_of_mem ht, UnitSphere.norm_coe]
  simp

/-- The localized map packaged as a generalized loop. -/
def loop : Ω^ N (UnitSphere E) x :=
  ⟨L.map, fun t ht => L.map_eq_base_of_map_eq_base (p.2 t ht)⟩

@[simp] lemma loop_apply (t : I^N) : L.loop t = L.map t := rfl

lemma loop_eq_base_of_mem {t : I^N} (ht : t ∈ A) : L.loop t = x :=
  L.map_eq_base_of_mem ht

/-- The unnormalized localization chord at every homotopy time. -/
def homotopyRaw : C(I × I^N, E) where
  toFun st :=
    let s := (st.1 : ℝ) * L.cutoff st.2
    (1 - s) • (p st.2 : E) + s • (x : E)
  continuous_toFun := by
    have hs : Continuous fun st : I × I^N => (st.1 : ℝ) * L.cutoff st.2 :=
      (continuous_subtype_val.comp continuous_fst).mul
        ((map_continuous L.cutoff).comp continuous_snd)
    have hp : Continuous fun st : I × I^N => (p st.2 : E) :=
      continuous_subtype_val.comp ((map_continuous p.1).comp continuous_snd)
    exact ((continuous_const.sub hs).smul hp).add (hs.smul continuous_const)

@[simp] lemma homotopyRaw_apply (st : I × I^N) :
    L.homotopyRaw st =
      (1 - (st.1 : ℝ) * L.cutoff st.2) • (p st.2 : E) +
        ((st.1 : ℝ) * L.cutoff st.2) • (x : E) := rfl

lemma homotopyRaw_ne_zero (st : I × I^N) : L.homotopyRaw st ≠ 0 := by
  have hs0 : 0 ≤ (st.1 : ℝ) * L.cutoff st.2 :=
    mul_nonneg st.1.2.1 (L.cutoff_mem_Icc st.2).1
  have hs1 : (st.1 : ℝ) * L.cutoff st.2 ≤ 1 :=
    (mul_le_one₀ st.1.2.2 (L.cutoff_mem_Icc st.2).1
      (L.cutoff_mem_Icc st.2).2)
  exact chordToBase_ne_zero st.2 ((st.1 : ℝ) * L.cutoff st.2) hs0 hs1
    fun ht => by
      have hcut : L.cutoff st.2 = 0 := by simpa using L.cutoff_zero ht
      rw [hcut, mul_zero]

/-- The normalized chord through which the localization is performed. -/
def homotopyMap : C(I × I^N, UnitSphere E) :=
  normalizeMap L.homotopyRaw L.homotopyRaw_ne_zero

/-- Localization is a homotopy relative to the cube boundary. -/
def homotopy : ContinuousMap.HomotopyRel p.1 L.loop.1 (Cube.boundary N) where
  toFun := L.homotopyMap
  continuous_toFun := map_continuous L.homotopyMap
  map_zero_left t := by
    apply Subtype.ext
    show ‖L.homotopyRaw (0, t)‖⁻¹ • L.homotopyRaw (0, t) = (p t : E)
    rw [L.homotopyRaw_apply, Set.Icc.coe_zero, zero_mul]
    simp
  map_one_left t := by
    apply Subtype.ext
    show ‖L.homotopyRaw (1, t)‖⁻¹ • L.homotopyRaw (1, t) = (L.loop t : E)
    rw [L.homotopyRaw_apply, Set.Icc.coe_one, one_mul]
    rfl
  prop' s t ht := by
    apply Subtype.ext
    show ‖L.homotopyRaw (s, t)‖⁻¹ • L.homotopyRaw (s, t) = (p t : E)
    rw [L.homotopyRaw_apply]
    change ‖(1 - (s : ℝ) * L.cutoff t) • (p t : E) +
        ((s : ℝ) * L.cutoff t) • (x : E)‖⁻¹ •
      ((1 - (s : ℝ) * L.cutoff t) • (p t : E) +
        ((s : ℝ) * L.cutoff t) • (x : E)) = (p t : E)
    have hpt : (p t : E) = (x : E) := congrArg Subtype.val (p.2 t ht)
    rw [hpt, ← add_smul]
    simp

theorem homotopic : GenLoop.Homotopic p L.loop :=
  ⟨L.homotopy⟩

end SphereLocalizationData

end SphereLocalization

/-! ## The poles of the diagonal Thom collapse -/

namespace DiagonalRegularValueData

variable {d : ℕ} {z : DiagonalSpherePi d} (B : DiagonalRegularValueData d z)

local notation "D" => EuclideanSpace ℝ (Fin d)
local notation "E" => EuclideanSpace ℝ (Fin (d + 1))

/-- The northern target pole is the antipode of the southern basepoint. -/
lemma ptNorthPole_eq_neg_southPole :
    ptNorthPole (d := d) = -southPole d := by
  apply Subtype.ext
  rw [ptNorthPole_coe, coe_neg_sphere, southPole_coe]
  simp

end DiagonalRegularValueData

end StableAdams.ArithmeticFractureSquare.PontryaginThomDegree.SpherePi
