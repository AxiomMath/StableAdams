module

public import StableAdams.Topology.Homotopy.Suspension.PoleNeighborhoods
import Mathlib.Algebra.Order.Algebra
import Mathlib.Geometry.Convex.ConvexSpace.Defs

@[expose] public section

open Set Topology StableAdams.ArithmeticFractureSquare.SuspensionSmash

noncomputable section

namespace StableAdams.SuspendedPowerMapDegree

universe u

variable {G G' : Type u} [TopologicalSpace G] [TopologicalSpace G']

abbrev InteriorTime := {t : unitInterval // 0 < (t : ℝ) ∧ (t : ℝ) < 1}

def openEquator : Set (Susp G) := upperPoleNeighborhood ∩ lowerPoleNeighborhood

theorem isOpen_openEquator : IsOpen (openEquator (G := G)) :=
  isOpen_upperPoleNeighborhood.inter isOpen_lowerPoleNeighborhood

def equatorQuotient :
    (Susp.mk G ⁻¹' openEquator) → (openEquator (G := G)) :=
  openEquator.restrictPreimage (Susp.mk G)

theorem equatorQuotient_injective : Function.Injective (equatorQuotient (G := G)) := by
  intro x y h
  have hxy : Susp.mk G x.val = Susp.mk G y.val := congrArg Subtype.val h
  rcases Susp.mk_eq_mk_iff.mp hxy with h | h | h
  · exact Subtype.ext h
  · have hx : 0 < (x.val.2 : ℝ) := x.property.1
    rw [h.1] at hx
    exact (lt_irrefl (0 : ℝ) hx).elim
  · have hx : (x.val.2 : ℝ) < 1 := x.property.2
    rw [h.1] at hx
    exact (lt_irrefl (1 : ℝ) hx).elim

def equatorQuotientHomeomorph :
    (Susp.mk G ⁻¹' openEquator) ≃ₜ (openEquator (G := G)) :=
  (isHomeomorph_iff_isQuotientMap_injective.mpr
    ⟨(Susp.isQuotientMap_mk G).restrictPreimage_isOpen isOpen_openEquator,
      equatorQuotient_injective⟩).homeomorph equatorQuotient

def equatorProductHomeomorph :
    G × InteriorTime ≃ₜ (Susp.mk G ⁻¹' openEquator) where
  toFun x := ⟨(x.1, x.2.val), x.2.property⟩
  invFun x := (x.val.1, ⟨x.val.2, x.property⟩)
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

def openEquatorHomeomorph : G × InteriorTime ≃ₜ (openEquator (G := G)) :=
  equatorProductHomeomorph.trans equatorQuotientHomeomorph

theorem openEquatorHomeomorph_apply (x : G × InteriorTime) :
    (openEquatorHomeomorph x).val = Susp.mk G (x.1, x.2.val) := rfl

def openEquatorLabelMap (f : G → G') :
    (openEquator (G := G)) → (openEquator (G := G')) :=
  fun x ↦ ⟨suspLabelMap f x.val, by
    change 0 < (suspHeight (suspLabelMap f x.val) : ℝ) ∧
      (suspHeight (suspLabelMap f x.val) : ℝ) < 1
    rw [suspHeight_suspLabelMap]
    exact x.property⟩

theorem openEquatorHomeomorph_natural (f : G → G') (x : G × InteriorTime) :
    openEquatorLabelMap f (openEquatorHomeomorph x) =
      openEquatorHomeomorph (f x.1, x.2) := rfl

end StableAdams.SuspendedPowerMapDegree
