module

public import StableAdams.AlgebraicTopology.SimplicialSet.Realization.SingularCounit.HEPSystem
public import StableAdams.AlgebraicTopology.SimplicialSet.Realization.Fiber.Subcomplex
import StableAdams.Topology.CWComplex.Attachment.Basic
import StableAdams.AlgebraicTopology.SimplicialSet.Realization.Fiber.SubcomplexInclusion
import StableAdams.AlgebraicTopology.SimplicialSet.Realization.ClosedEmbedding
import StableAdams.AlgebraicTopology.SimplicialSet.Realization.CompactFactorization
import StableAdams.AlgebraicTopology.SimplicialSet.Realization.HomotopyExtensionProperty
import StableAdams.AlgebraicTopology.SimplicialSet.Realization.SerreFibration.Preimage
import StableAdams.AlgebraicTopology.SimplicialObject.GeometricRealization.Skeleton.Stages
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory Limits Simplicial Set Topology Metric
open StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.RealizationPiZero StableAdams.ArithmeticFractureSquare.SlicedFibre
open StableAdams.ArithmeticFractureSquare.SlicedSubcomplex

noncomputable section
universe u

namespace StableAdams.ArithmeticFractureSquare.StrictFibreGluing

variable {K L : SSet.{u}}

def realizedCarrier (A : K.Subcomplex) : Set (SSet.toTop.obj K) :=
  range (SSet.toTop.map A.ι)

theorem realizedCarrier_closed (A : K.Subcomplex) : IsClosed (realizedCarrier A) :=
  (ClosedMono.isClosedEmbedding_toTop_map A.ι).isClosed_range

theorem realizedCarrier_inf (A B : K.Subcomplex) :
    realizedCarrier (A ⊓ B) = realizedCarrier A ∩ realizedCarrier B := by
  ext z
  obtain ⟨n, τ, w, hw, rfl⟩ := CompactFactor.exists_canon_point z
  simp only [realizedCarrier, mem_inter_iff, simplex_mem_range_iff _ τ w hw]
  rfl

theorem realizedCarrier_sup (A B : K.Subcomplex) :
    realizedCarrier (A ⊔ B) = realizedCarrier A ∪ realizedCarrier B := by
  ext z
  obtain ⟨n, τ, w, hw, rfl⟩ := CompactFactor.exists_canon_point z
  simp only [realizedCarrier, mem_union, simplex_mem_range_iff _ τ w hw]
  rfl

theorem realizedCarrier_bot : realizedCarrier (⊥ : K.Subcomplex) = ∅ := by
  ext z
  obtain ⟨n, τ, w, hw, rfl⟩ := CompactFactor.exists_canon_point z
  simp only [realizedCarrier, simplex_mem_range_iff _ τ w hw]
  rfl

theorem realizedCarrier_isClosedHEP (A : K.Subcomplex) :
    StableAdams.ArithmeticFractureSquare.NDR.IsClosedHEP.{u} (realizedCarrier A) :=
  ⟨realizedCarrier_closed A, StableAdams.SimplicialSpaceRealization.hasHEP_range (SSet.toTop.map A.ι).hom
    (fun _Z _ g H hH => HEP.hep A.ι g H hH)⟩

theorem realizedCarrier_relative (A B : K.Subcomplex) :
    StableAdams.ArithmeticFractureSquare.NDR.IsClosedHEP.{u} (Subtype.val ⁻¹' realizedCarrier B : Set (realizedCarrier A)) := by
  let e : SSet.toTop.obj (A : SSet.{u}) ≃ₜ realizedCarrier A :=
    (ClosedMono.isClosedEmbedding_toTop_map A.ι).isEmbedding.toHomeomorph
  apply CWHEP.isClosedHEP_of_homeomorph e (T := realizedCarrier (B.preimage A.ι))
  · exact (Serre.QuillenFibre.range_toTop_preimage A.ι B).symm
  · exact realizedCarrier_isClosedHEP _

def realizationSystem (K : SSet.{u}) : HEPSystem (SSet.toTop.obj K) where
  good := {S | ∃ A : K.Subcomplex, realizedCarrier A = S}
  empty_mem := ⟨⊥, realizedCarrier_bot⟩
  union_mem := by
    rintro _ _ ⟨A, rfl⟩ ⟨B, rfl⟩
    exact ⟨A ⊔ B, realizedCarrier_sup A B⟩
  inter_mem := by
    rintro _ _ ⟨A, rfl⟩ ⟨B, rfl⟩
    exact ⟨A ⊓ B, realizedCarrier_inf A B⟩
  closed := by rintro _ ⟨A, rfl⟩; exact realizedCarrier_closed A
  relative := by rintro _ _ ⟨A, rfl⟩ ⟨B, rfl⟩; exact realizedCarrier_relative A B

variable (f : K ⟶ L) {m : ℕ} (σ : L.nonDegenerate m)
  (b : stdSimplex ℝ (Fin (m + 1))) (hb : ∀ j, 0 < b j)

theorem slicedCarrier_bot : carrier f σ b (⊥ : K.Subcomplex) = ∅ := by
  change Subtype.val ⁻¹' realizedCarrier (⊥ : K.Subcomplex) = ∅
  rw [realizedCarrier_bot, preimage_empty]

include hb in
theorem slicedCarrier_relative (A B : K.Subcomplex) :
    StableAdams.ArithmeticFractureSquare.NDR.IsClosedHEP.{u} (Subtype.val ⁻¹' carrier f σ b B : Set (carrier f σ b A)) := by
  apply CWHEP.isClosedHEP_of_homeomorph (actualFibreHomeo f σ b A)
    (T := carrier (A.ι ≫ f) σ b (B.preimage A.ι))
  · ext x
    change SSet.toTop.map A.ι x.1 ∈ range (SSet.toTop.map B.ι) ↔
      x.1 ∈ range (SSet.toTop.map (B.preimage A.ι).ι)
    rw [Serre.QuillenFibre.range_toTop_preimage]
    rfl
  · exact carrier_isClosedHEP (A.ι ≫ f) σ b _ hb

def slicedSystem : HEPSystem (ActualFibre f σ b) where
  good := {S | ∃ A : K.Subcomplex, carrier f σ b A = S}
  empty_mem := ⟨⊥, slicedCarrier_bot f σ b⟩
  union_mem := by
    rintro _ _ ⟨A, rfl⟩ ⟨B, rfl⟩
    exact ⟨A ⊔ B, carrier_sup f σ b hb A B⟩
  inter_mem := by
    rintro _ _ ⟨A, rfl⟩ ⟨B, rfl⟩
    exact ⟨A ⊓ B, carrier_inf f σ b hb A B⟩
  closed := by rintro _ ⟨A, rfl⟩; exact carrier_closed f σ b A
  relative := by rintro _ _ ⟨A, rfl⟩ ⟨B, rfl⟩; exact slicedCarrier_relative f σ b hb A B

end StableAdams.ArithmeticFractureSquare.StrictFibreGluing
