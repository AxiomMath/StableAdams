module

public import StableAdams.Topology.Homotopy.Suspension.PoleNeighborhoods
public import Mathlib.Topology.Homotopy.Contractible
import Mathlib.Geometry.Convex.ConvexSpace.Defs

@[expose] public section

open Set Topology StableAdams.ArithmeticFractureSquare.SuspensionSmash

noncomputable section

namespace StableAdams.SuspendedPowerMapDegree

universe u

variable {G : Type u} [TopologicalSpace G]

def lowerQuotient :
    (Susp.mk G ⁻¹' lowerPoleNeighborhood) → (lowerPoleNeighborhood (G := G)) :=
  lowerPoleNeighborhood.restrictPreimage (Susp.mk G)

theorem isQuotientMap_lowerQuotient : IsQuotientMap (lowerQuotient (G := G)) :=
  (Susp.isQuotientMap_mk G).restrictPreimage_isOpen isOpen_lowerPoleNeighborhood

def lowerTime (s t : unitInterval) : unitInterval :=
  ⟨(1 - (s : ℝ)) * (t : ℝ), by
    constructor
    · exact mul_nonneg (sub_nonneg.mpr s.property.2) t.property.1
    · have h := mul_nonneg s.property.1 t.property.1
      have ht := t.property.2
      nlinarith⟩

theorem lowerTime_le (s t : unitInterval) : (lowerTime s t : ℝ) ≤ (t : ℝ) := by
  change (1 - (s : ℝ)) * (t : ℝ) ≤ (t : ℝ)
  have := mul_nonneg s.property.1 t.property.1
  nlinarith

def lowerRaw (s : unitInterval) (x : Susp.mk G ⁻¹' lowerPoleNeighborhood) :
    lowerPoleNeighborhood (G := G) :=
  ⟨Susp.mk G (x.val.1, lowerTime s x.val.2),
    lt_of_le_of_lt (lowerTime_le s x.val.2) x.property⟩

theorem lowerRaw_eq (s : unitInterval) (x y : Susp.mk G ⁻¹' lowerPoleNeighborhood)
    (h : lowerQuotient x = lowerQuotient y) : lowerRaw s x = lowerRaw s y := by
  have hxy : Susp.mk G x.val = Susp.mk G y.val := congrArg Subtype.val h
  apply Subtype.ext
  rcases Susp.mk_eq_mk_iff.mp hxy with h | h | h
  · exact congrArg (fun p : G × unitInterval ↦ Susp.mk G (p.1, lowerTime s p.2)) h
  · apply Susp.mk_eq_mk_iff.mpr
    right
    left
    constructor <;> apply Subtype.ext <;> simp [lowerTime, h.1, h.2]
  · have hx : (x.val.2 : ℝ) < 1 := x.property
    rw [h.1] at hx
    exact (lt_irrefl (1 : ℝ) hx).elim

def lowerRepresentative (x : lowerPoleNeighborhood (G := G)) :
    Susp.mk G ⁻¹' lowerPoleNeighborhood :=
  (isQuotientMap_lowerQuotient.surjective x).choose

theorem lowerRepresentative_spec (x : lowerPoleNeighborhood (G := G)) :
    lowerQuotient (lowerRepresentative x) = x :=
  (isQuotientMap_lowerQuotient.surjective x).choose_spec

def lowerContractionMap (x : unitInterval × lowerPoleNeighborhood (G := G)) :
    lowerPoleNeighborhood (G := G) := lowerRaw x.1 (lowerRepresentative x.2)

theorem lowerContractionMap_quotient (s : unitInterval)
    (x : Susp.mk G ⁻¹' lowerPoleNeighborhood) :
    lowerContractionMap (s, lowerQuotient x) = lowerRaw s x :=
  lowerRaw_eq s _ _ (lowerRepresentative_spec _)

theorem continuous_lowerRaw : Continuous (fun x : unitInterval ×
    (Susp.mk G ⁻¹' lowerPoleNeighborhood) ↦ lowerRaw x.1 x.2) := by
  refine Continuous.subtype_mk ((Susp.continuous_mk G).comp ?_) _
  refine (continuous_snd.subtype_val.fst).prodMk ?_
  refine Continuous.subtype_mk ?_ _
  change Continuous (fun x : unitInterval × (Susp.mk G ⁻¹' lowerPoleNeighborhood) ↦
    (1 - (x.1 : ℝ)) * (x.2.val.2 : ℝ))
  fun_prop

theorem continuous_lowerContractionMap : Continuous (lowerContractionMap (G := G)) := by
  apply isQuotientMap_lowerQuotient.continuous_lift_prod_right
  simpa only [lowerContractionMap_quotient] using (continuous_lowerRaw (G := G))

variable [One G]

def lowerPole : lowerPoleNeighborhood (G := G) := ⟨vMinus G, by change (0 : ℝ) < 1; norm_num⟩

def lowerPoleContraction : ContinuousMap.Homotopy
    (ContinuousMap.id (lowerPoleNeighborhood (G := G)))
    (ContinuousMap.const _ (lowerPole (G := G))) where
  toFun := lowerContractionMap
  continuous_toFun := continuous_lowerContractionMap
  map_zero_left x := by
    obtain ⟨y, rfl⟩ := isQuotientMap_lowerQuotient.surjective x
    rw [lowerContractionMap_quotient]
    apply Subtype.ext
    change Susp.mk G (y.val.1, lowerTime 0 y.val.2) = Susp.mk G y.val
    have h : lowerTime 0 y.val.2 = y.val.2 := by apply Subtype.ext; simp [lowerTime]
    rw [h]
  map_one_left x := by
    obtain ⟨y, rfl⟩ := isQuotientMap_lowerQuotient.surjective x
    rw [lowerContractionMap_quotient]
    apply Subtype.ext
    change Susp.mk G (y.val.1, lowerTime 1 y.val.2) = vMinus G
    have h : lowerTime 1 y.val.2 = 0 := by apply Subtype.ext; simp [lowerTime]
    rw [h]
    exact Susp.mk_zero _

theorem contractible_lowerPoleNeighborhood : ContractibleSpace (lowerPoleNeighborhood (G := G)) :=
  (contractible_iff_id_nullhomotopic _).mpr ⟨lowerPole, ⟨lowerPoleContraction⟩⟩

end StableAdams.SuspendedPowerMapDegree
