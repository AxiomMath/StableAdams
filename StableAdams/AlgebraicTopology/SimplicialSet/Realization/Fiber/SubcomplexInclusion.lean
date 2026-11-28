module

public import StableAdams.AlgebraicTopology.SimplicialSet.Realization.Fiber.Subcomplex
public import StableAdams.Topology.Homotopy.Cofibration.NDRPair
import StableAdams.Topology.CWComplex.Attachment.Basic
import StableAdams.Topology.CWComplex.HomotopyExtension.RelCWComplex
import StableAdams.AlgebraicTopology.SimplicialSet.Realization.ClosedEmbedding
import StableAdams.AlgebraicTopology.SimplicialSet.Realization.Hausdorff
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory Limits Opposite Simplicial Topology Set Metric
open StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.RealizationPiZero StableAdams.ArithmeticFractureSquare.SlicedFibre

noncomputable section

universe u v

namespace StableAdams.ArithmeticFractureSquare.SlicedSubcomplex

variable {K L : SSet.{u}} (f : K ⟶ L) {m : ℕ} (σ : L.nonDegenerate m)
    (b : stdSimplex ℝ (Fin (m + 1))) (A : K.Subcomplex)

theorem inclusion_mem (x : ActualFibre (A.ι ≫ f) σ b) :
    SSet.toTop.map f (SSet.toTop.map A.ι x.1) = simplex σ.1 b := by
  change (SSet.toTop.map A.ι ≫ SSet.toTop.map f) x.1 = simplex σ.1 b
  rw [← SSet.toTop.map_comp]
  exact x.2

def inclusion : C(ActualFibre (A.ι ≫ f) σ b, ActualFibre f σ b) :=
  ⟨fun x ↦ ⟨SSet.toTop.map A.ι x.1, inclusion_mem f σ b A x⟩,
    ((SSet.toTop.map A.ι).hom.continuous.comp continuous_subtype_val).subtype_mk _⟩

theorem inclusion_val (x : ActualFibre (A.ι ≫ f) σ b) :
    (inclusion f σ b A x).1 = SSet.toTop.map A.ι x.1 := rfl

theorem inclusion_injective : Function.Injective (inclusion f σ b A) := by
  intro x y h
  exact Subtype.ext ((ClosedMono.isClosedEmbedding_toTop_map A.ι).injective
    (congrArg Subtype.val h))

theorem inclusion_isClosedMap : IsClosedMap (inclusion f σ b A) := by
  have h : IsClosedMap (fun x : ActualFibre (A.ι ≫ f) σ b ↦ SSet.toTop.map A.ι x.1) :=
    (ClosedMono.isClosedEmbedding_toTop_map A.ι).isClosedMap.comp
      (isClosed_actualFibre (A.ι ≫ f) σ b).isClosedMap_subtype_val
  exact h.subtype_mk (p := fun z ↦ SSet.toTop.map f z = simplex σ.1 b)
    (inclusion_mem f σ b A)

theorem inclusion_range : range (inclusion f σ b A) = carrier f σ b A := by
  ext z
  constructor
  · rintro ⟨x, rfl⟩
    exact ⟨x.1, rfl⟩
  · rintro ⟨x, hx⟩
    have hm : SSet.toTop.map (A.ι ≫ f) x = simplex σ.1 b := by
      rw [SSet.toTop.map_comp]
      change SSet.toTop.map f (SSet.toTop.map A.ι x) = simplex σ.1 b
      rw [hx]
      exact z.2
    exact ⟨⟨x, hm⟩, Subtype.ext hx⟩

def toCarrier : C(ActualFibre (A.ι ≫ f) σ b, carrier f σ b A) :=
  ⟨fun x ↦ ⟨inclusion f σ b A x, ⟨x.1, rfl⟩⟩,
    (inclusion f σ b A).continuous.subtype_mk _⟩

theorem toCarrier_bijective : Function.Bijective (toCarrier f σ b A) := by
  constructor
  · intro x y h
    exact inclusion_injective f σ b A (congrArg Subtype.val h)
  · intro z
    obtain ⟨x, hx⟩ := (inclusion_range f σ b A).symm.subset z.2
    exact ⟨x, Subtype.ext hx⟩

def actualFibreHomeo : ActualFibre (A.ι ≫ f) σ b ≃ₜ carrier f σ b A :=
  (Equiv.ofBijective (toCarrier f σ b A) (toCarrier_bijective f σ b A)).toHomeomorphOfContinuousClosed (toCarrier f σ b A).continuous
      ((inclusion_isClosedMap f σ b A).subtype_mk (fun x ↦ ⟨x.1, rfl⟩))

theorem actualFibreHomeo_val (x : ActualFibre (A.ι ≫ f) σ b) :
    (actualFibreHomeo f σ b A x).1.1 = SSet.toTop.map A.ι x.1 := rfl

theorem carrier_isClosedHEP (hb : ∀ j, 0 < b j) :
    StableAdams.ArithmeticFractureSquare.NDR.IsClosedHEP.{v} (carrier f σ b A) := by
  let := fibreCW f σ b hb
  exact StableAdams.ArithmeticFractureSquare.CWHEP.isClosedHEP_of_homeomorph
    (Homeomorph.Set.univ (ActualFibre f σ b)) rfl
    (StableAdams.ArithmeticFractureSquare.CWHEP.isClosedHEP_subcomplex (slicedCWSubcomplex f σ b hb A))

end StableAdams.ArithmeticFractureSquare.SlicedSubcomplex
