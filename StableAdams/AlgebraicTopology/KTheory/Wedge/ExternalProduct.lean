module

public import StableAdams.AlgebraicTopology.KTheory.CofiberSequence.ReducedComplex
public import StableAdams.AlgebraicTopology.KTheory.K0.Product.InternalProduct
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import Mathlib.Tactic.Measurability.Init
import StableAdams.AlgebraicTopology.KTheory.CofiberSequence.ExactAtBase
import StableAdams.AlgebraicTopology.KTheory.K0.Product.PointEvaluation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The reduced external projection-cycle K₀ product on a literal fat wedge

The two axis restrictions vanish by actual pullback naturality and point
reduction. The full-wedge restriction requires a separate K₀ gluing theorem.
-/

noncomputable section

namespace StableAdams.SphereKTheory.ComplexTopologicalKTheory.KTheory.FatWedge

open StableAdams.SphereKTheory.ComplexTopologicalKTheory.KTheory
open StableAdams.SphereKTheory.ComplexTopologicalKTheory.Cofiber
open StableAdams.SphereKTheory.TopologicalMappingCone

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

/-- The literal fat wedge inside the Cartesian product of two pointed spaces. -/
def Space (x₀ : X) (y₀ : Y) : Set (X × Y) :=
  {p | p.1 = x₀ ∨ p.2 = y₀}

/-- The intersection of the two axes. -/
def wedgePoint (x₀ : X) (y₀ : Y) : Space x₀ y₀ :=
  ⟨(x₀, y₀), Or.inl rfl⟩

/-- The actual inclusion of the fat wedge into the Cartesian product. -/
def inclusion (x₀ : X) (y₀ : Y) : C(Space x₀ y₀, X × Y) :=
  ⟨Subtype.val, continuous_subtype_val⟩

/-- The first axis of the fat wedge. -/
def firstAxis (x₀ : X) (y₀ : Y) : C(X, Space x₀ y₀) := by
  refine ⟨fun x => ⟨(x, y₀), Or.inr rfl⟩, ?_⟩
  apply Continuous.subtype_mk
  exact continuous_id.prodMk continuous_const

/-- The second axis of the fat wedge. -/
def secondAxis (x₀ : X) (y₀ : Y) : C(Y, Space x₀ y₀) := by
  refine ⟨fun y => ⟨(x₀, y), Or.inl rfl⟩, ?_⟩
  apply Continuous.subtype_mk
  exact continuous_const.prodMk continuous_id

/-- First projection from the Cartesian product. -/
def productFirst (X Y : Type) [TopologicalSpace X] [TopologicalSpace Y] :
    C(X × Y, X) := ⟨Prod.fst, continuous_fst⟩

/-- Second projection from the Cartesian product. -/
def productSecond (X Y : Type) [TopologicalSpace X] [TopologicalSpace Y] :
    C(X × Y, Y) := ⟨Prod.snd, continuous_snd⟩

/-- First coordinate on the fat wedge. -/
def wedgeFirst (x₀ : X) (y₀ : Y) : C(Space x₀ y₀, X) :=
  ⟨fun p => p.1.1, continuous_fst.comp continuous_subtype_val⟩

/-- Second coordinate on the fat wedge. -/
def wedgeSecond (x₀ : X) (y₀ : Y) : C(Space x₀ y₀, Y) :=
  ⟨fun p => p.1.2, continuous_snd.comp continuous_subtype_val⟩

@[simp] theorem wedgeSecond_firstAxis (x₀ : X) (y₀ : Y) :
    (wedgeSecond x₀ y₀).comp (firstAxis x₀ y₀) =
      ContinuousMap.const X y₀ := by
  ext x
  rfl

@[simp] theorem wedgeFirst_secondAxis (x₀ : X) (y₀ : Y) :
    (wedgeFirst x₀ y₀).comp (secondAxis x₀ y₀) =
      ContinuousMap.const Y x₀ := by
  ext y
  rfl

/-- The genuine external projection-cycle K₀ product on the product space. -/
def externalProduct (x₀ : X) (y₀ : Y)
    (a : ReducedKZeroSpace X x₀) (b : ReducedKZeroSpace Y y₀) :
    KZeroSpace (X × Y) :=
  KZeroSpace.product (X × Y)
    (KZeroSpace.map (productFirst X Y) a.1)
    (KZeroSpace.map (productSecond X Y) b.1)

/-- The reduced external product vanishes under evaluation at the chosen
Cartesian basepoint. -/
def externalReduced (x₀ : X) (y₀ : Y)
    (a : ReducedKZeroSpace X x₀) (b : ReducedKZeroSpace Y y₀) :
    ReducedKZeroSpace (X × Y) (x₀, y₀) :=
  ⟨externalProduct x₀ y₀ a b, by
    change KZeroSpace.pointEval (x₀, y₀) (externalProduct x₀ y₀ a b) = 0
    unfold externalProduct
    rw [KZeroSpace.pointEval_product, KZeroSpace.pointEval_map]
    change KZero.scalarProduct (KZeroSpace.pointEval x₀ a.1)
      (KZeroSpace.pointEval (x₀, y₀)
        (KZeroSpace.map (productSecond X Y) b.1)) = 0
    rw [a.2]
    simp
  ⟩

/-- Actual restriction of the external product to the fat wedge. -/
def wedgeExternalProduct (x₀ : X) (y₀ : Y)
    (a : ReducedKZeroSpace X x₀) (b : ReducedKZeroSpace Y y₀) :
    KZeroSpace (Space x₀ y₀) :=
  KZeroSpace.map (inclusion x₀ y₀) (externalProduct x₀ y₀ a b)

/-- Product naturality describes the restriction using the two coordinate
maps of the fat wedge. -/
theorem wedgeExternalProduct_eq_product (x₀ : X) (y₀ : Y)
    (a : ReducedKZeroSpace X x₀) (b : ReducedKZeroSpace Y y₀) :
    wedgeExternalProduct x₀ y₀ a b =
      KZeroSpace.product (Space x₀ y₀)
        (KZeroSpace.map (wedgeFirst x₀ y₀) a.1)
        (KZeroSpace.map (wedgeSecond x₀ y₀) b.1) := by
  unfold wedgeExternalProduct externalProduct
  rw [KZeroSpace.map_product]
  have hfirst : KZeroSpace.map (inclusion x₀ y₀)
      (KZeroSpace.map (productFirst X Y) a.1) =
      KZeroSpace.map (wedgeFirst x₀ y₀) a.1 := by
    calc
      _ = KZeroSpace.map ((productFirst X Y).comp (inclusion x₀ y₀)) a.1 :=
        (DFunLike.congr_fun
          (KZeroSpace.map_comp (inclusion x₀ y₀) (productFirst X Y)) a.1).symm
      _ = _ := by rfl
  have hsecond : KZeroSpace.map (inclusion x₀ y₀)
      (KZeroSpace.map (productSecond X Y) b.1) =
      KZeroSpace.map (wedgeSecond x₀ y₀) b.1 := by
    calc
      _ = KZeroSpace.map ((productSecond X Y).comp (inclusion x₀ y₀)) b.1 :=
        (DFunLike.congr_fun
          (KZeroSpace.map_comp (inclusion x₀ y₀) (productSecond X Y)) b.1).symm
      _ = _ := by rfl
  rw [hfirst, hsecond]

/-- The genuine K₀ external product vanishes on the first axis. -/
theorem wedgeExternalProduct_firstAxis_zero (x₀ : X) (y₀ : Y)
    (a : ReducedKZeroSpace X x₀) (b : ReducedKZeroSpace Y y₀) :
    KZeroSpace.map (firstAxis x₀ y₀) (wedgeExternalProduct x₀ y₀ a b) = 0 := by
  rw [wedgeExternalProduct_eq_product, KZeroSpace.map_product]
  have hsecond : KZeroSpace.map (firstAxis x₀ y₀)
      (KZeroSpace.map (wedgeSecond x₀ y₀) b.1) = 0 := by
    calc
      _ = KZeroSpace.map ((wedgeSecond x₀ y₀).comp (firstAxis x₀ y₀)) b.1 :=
        (DFunLike.congr_fun
          (KZeroSpace.map_comp (firstAxis x₀ y₀) (wedgeSecond x₀ y₀)) b.1).symm
      _ = KZeroSpace.map (ContinuousMap.const X y₀) b.1 := by rw [wedgeSecond_firstAxis]
      _ = KZeroSpace.constant X (KZeroSpace.pointEval y₀ b.1) :=
        KZeroSpace.map_const y₀ b.1
      _ = 0 := by rw [b.2, map_zero]
  rw [hsecond]
  exact map_zero (KZeroSpace.product X _)

/-- The genuine K₀ external product vanishes on the second axis. -/
theorem wedgeExternalProduct_secondAxis_zero (x₀ : X) (y₀ : Y)
    (a : ReducedKZeroSpace X x₀) (b : ReducedKZeroSpace Y y₀) :
    KZeroSpace.map (secondAxis x₀ y₀) (wedgeExternalProduct x₀ y₀ a b) = 0 := by
  rw [wedgeExternalProduct_eq_product, KZeroSpace.map_product]
  have hfirst : KZeroSpace.map (secondAxis x₀ y₀)
      (KZeroSpace.map (wedgeFirst x₀ y₀) a.1) = 0 := by
    calc
      _ = KZeroSpace.map ((wedgeFirst x₀ y₀).comp (secondAxis x₀ y₀)) a.1 :=
        (DFunLike.congr_fun
          (KZeroSpace.map_comp (secondAxis x₀ y₀) (wedgeFirst x₀ y₀)) a.1).symm
      _ = KZeroSpace.map (ContinuousMap.const Y x₀) a.1 := by rw [wedgeFirst_secondAxis]
      _ = KZeroSpace.constant Y (KZeroSpace.pointEval x₀ a.1) :=
        KZeroSpace.map_const x₀ a.1
      _ = 0 := by rw [a.2, map_zero]
  rw [hfirst]
  simp

/-- The precise K₀ wedge comparison needed to pass from both axis
restrictions to the restriction on their whole union. -/
def AxisRestrictionInjective (x₀ : X) (y₀ : Y) : Prop :=
  Function.Injective (fun c : KZeroSpace (Space x₀ y₀) =>
    (KZeroSpace.map (firstAxis x₀ y₀) c,
      KZeroSpace.map (secondAxis x₀ y₀) c))

/-- The external product vanishes on the whole fat wedge once the actual
projection-cycle K₀ axis comparison is injective. -/
theorem wedgeExternalProduct_zero_of_axis_injective (x₀ : X) (y₀ : Y)
    (hinj : AxisRestrictionInjective x₀ y₀)
    (a : ReducedKZeroSpace X x₀) (b : ReducedKZeroSpace Y y₀) :
    wedgeExternalProduct x₀ y₀ a b = 0 := by
  apply hinj
  apply Prod.ext
  · simpa using wedgeExternalProduct_firstAxis_zero x₀ y₀ a b
  · simpa using wedgeExternalProduct_secondAxis_zero x₀ y₀ a b

/-- The literal fat wedge is closed in the product of two Hausdorff spaces. -/
theorem isClosed_space [T2Space X] [T2Space Y] (x₀ : X) (y₀ : Y) :
    IsClosed (Space x₀ y₀) := by
  have h : Space x₀ y₀ =
      (Prod.fst ⁻¹' ({x₀} : Set X)) ∪
        (Prod.snd ⁻¹' ({y₀} : Set Y)) := by
    ext p
    simp [Space]
  rw [h]
  exact (isClosed_singleton.preimage continuous_fst).union
    (isClosed_singleton.preimage continuous_snd)

/-- The closed fat wedge of compact Hausdorff spaces is compact. -/
instance compactSpace [T2Space X] [T2Space Y] [CompactSpace X]
    [CompactSpace Y] (x₀ : X) (y₀ : Y) : CompactSpace (Space x₀ y₀) :=
  isCompact_iff_compactSpace.mp (isClosed_space x₀ y₀).isCompact

/-- With a genuine K₀ wedge comparison, cofiber base exactness lifts the
actual reduced external product to the cone of the literal inclusion. -/
theorem externalProduct_cone_lift_of_axis_injective
    [T2Space X] [T2Space Y] [CompactSpace X] [CompactSpace Y]
    (x₀ : X) (y₀ : Y) (hinj : AxisRestrictionInjective x₀ y₀)
    (a : ReducedKZeroSpace X x₀) (b : ReducedKZeroSpace Y y₀) :
    ∃ c : ReducedKZeroSpace
        (StableAdams.SphereKTheory.TopologicalMappingCone.Space (inclusion x₀ y₀))
        (StableAdams.SphereKTheory.TopologicalMappingCone.apex (inclusion x₀ y₀)),
      reducedRestriction (inclusion x₀ y₀) (wedgePoint x₀ y₀) c =
        externalReduced x₀ y₀ a b := by
  have hattach : reducedAttach (inclusion x₀ y₀) (wedgePoint x₀ y₀)
      (externalReduced x₀ y₀ a b) = 0 := by
    apply Subtype.ext
    exact wedgeExternalProduct_zero_of_axis_injective x₀ y₀ hinj a b
  exact (reducedRestriction_exact_at_base (inclusion x₀ y₀)
    (wedgePoint x₀ y₀) (externalReduced x₀ y₀ a b)).mp hattach

end StableAdams.SphereKTheory.ComplexTopologicalKTheory.KTheory.FatWedge
