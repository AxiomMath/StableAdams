module

public import StableAdams.Topology.Homotopy.Suspension.OpenEquator
public import Mathlib.Topology.Homotopy.Equiv
import Mathlib.Algebra.Order.Algebra
import Mathlib.Geometry.Convex.ConvexSpace.Defs

@[expose] public section

open Set Topology StableAdams.ArithmeticFractureSquare.SuspensionSmash

noncomputable section

namespace StableAdams.SuspendedPowerMapDegree

universe u

variable {G G' : Type u} [TopologicalSpace G] [TopologicalSpace G']

def midpoint : InteriorTime := ⟨⟨1 / 2, by constructor <;> norm_num⟩, by constructor <;> norm_num⟩

def interiorInterpolate (s : unitInterval) (t : InteriorTime) : InteriorTime := by
  let a : ℝ := (1 - (s : ℝ)) / 2 + (s : ℝ) * (t.val : ℝ)
  have h0 : 0 < a := by
    dsimp [a]
    by_cases hs : (s : ℝ) = 0
    · simp [hs]
    · have hp := mul_pos (lt_of_le_of_ne s.property.1 (Ne.symm hs)) t.property.1
      have := s.property.2
      nlinarith
  have h1 : a < 1 := by
    dsimp [a]
    by_cases hs : (s : ℝ) = 0
    · norm_num [hs]
    · have hp := mul_pos (lt_of_le_of_ne s.property.1 (Ne.symm hs))
        (sub_pos.mpr t.property.2)
      have := s.property.2
      nlinarith
  exact ⟨⟨a, h0.le, h1.le⟩, h0, h1⟩

theorem continuous_interiorInterpolate :
    Continuous (fun x : unitInterval × InteriorTime ↦ interiorInterpolate x.1 x.2) := by
  refine Continuous.subtype_mk (Continuous.subtype_mk ?_ _) _
  change Continuous (fun x : unitInterval × InteriorTime ↦
    (1 - (x.1 : ℝ)) / 2 + (x.1 : ℝ) * (x.2.val : ℝ))
  fun_prop

def equatorProductProjection : C(G × InteriorTime, G) := ⟨Prod.fst, continuous_fst⟩

def equatorProductSection : C(G, G × InteriorTime) := ⟨fun g ↦ (g, midpoint), by fun_prop⟩

def equatorProductHomotopy : ContinuousMap.Homotopy
    ((equatorProductSection (G := G)).comp equatorProductProjection)
    (ContinuousMap.id (G × InteriorTime)) where
  toFun x := (x.2.1, interiorInterpolate x.1 x.2.2)
  continuous_toFun := by
    exact continuous_snd.fst.prodMk (continuous_interiorInterpolate.comp
      (continuous_fst.prodMk continuous_snd.snd))
  map_zero_left x := by
    change (x.1, interiorInterpolate 0 x.2) = (x.1, midpoint)
    refine Prod.ext rfl ?_
    apply Subtype.ext
    apply Subtype.ext
    simp [interiorInterpolate, midpoint]
  map_one_left x := by
    change (x.1, interiorInterpolate 1 x.2) = (x.1, x.2)
    refine Prod.ext rfl ?_
    apply Subtype.ext
    apply Subtype.ext
    simp [interiorInterpolate]

def equatorProductHomotopyEquiv : ContinuousMap.HomotopyEquiv (G × InteriorTime) G where
  toFun := equatorProductProjection
  invFun := equatorProductSection
  left_inv := ⟨equatorProductHomotopy⟩
  right_inv := by
    change (ContinuousMap.id G).Homotopic (ContinuousMap.id G)
    rfl

def openEquatorHomotopyEquiv : ContinuousMap.HomotopyEquiv (openEquator (G := G)) G :=
  openEquatorHomeomorph.symm.toHomotopyEquiv.trans equatorProductHomotopyEquiv

theorem openEquatorHomotopyEquiv_label_natural (f : G → G') (x : openEquator (G := G)) :
    openEquatorHomotopyEquiv (openEquatorLabelMap f x) = f (openEquatorHomotopyEquiv x) := by
  obtain ⟨y, rfl⟩ := openEquatorHomeomorph.surjective x
  rw [openEquatorHomeomorph_natural]
  change (openEquatorHomeomorph.symm (openEquatorHomeomorph (f y.1, y.2))).1 =
    f (openEquatorHomeomorph.symm (openEquatorHomeomorph y)).1
  simp only [Homeomorph.symm_apply_apply]

theorem continuous_openEquatorLabelMap {f : G → G'} (hf : Continuous f) :
    Continuous (openEquatorLabelMap f) :=
  ((continuous_suspLabelMap hf).comp continuous_subtype_val).subtype_mk _

theorem equatorProductSection_natural (f : G → G') (g : G) :
    Prod.map f id (equatorProductSection g) = equatorProductSection (f g) := rfl

theorem equatorProductHomotopy_natural (f : G → G')
    (x : unitInterval × (G × InteriorTime)) :
    Prod.map f id (equatorProductHomotopy x) =
      equatorProductHomotopy (x.1, (f x.2.1, x.2.2)) := rfl

end StableAdams.SuspendedPowerMapDegree
