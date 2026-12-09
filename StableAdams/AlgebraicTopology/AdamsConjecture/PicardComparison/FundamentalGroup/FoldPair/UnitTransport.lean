module

public import StableAdams.AlgebraicTopology.Picard.Even.UnitCoordinate.HomotopyCategoryComparison
import StableAdams.AlgebraicTopology.Quasicategory.Cocartesian.MappingSpan
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory Simplicial Opposite
open StableAdams.SectionedFibrationClassification StableAdams.SectionedFibrationClassification.QCat StableAdams.PicardGammaSpace StableAdams.PicardFundamentalGroup
open StableAdams.AlgebraicPermutativeCategories.PicardCore StableAdams.PicardCoreUnitCoordinate

noncomputable section

namespace StableAdams.LocalizedTwoSphere.TwoSphereAdamsDegree

private abbrev F4Core (p : ℕ) := K (Pp p) (hmP p)

theorem F4Core_edge_of_component (p : ℕ) {z w : F4Core p _⦋0⦌}
    (h : SSet.π₀.mk z = SSet.π₀.mk w) : Nonempty ((F4Core p).Edge z w) := by
  let := (hmP p).1.1
  let : (InvertibleFiberCore.presentationFibre (Pp p)).Quasicategory := by
    rw [InvertibleFiberCore.presentationFibre, KanFib.fib_eq]
    exact Span.fib_quasicategory (Pp p) (CoCart.vtx 1)
  let B := InvertibleFiberCore.invertibleFull (Pp p) (hmP p)
  have : (B : SSet.{1}).Quasicategory := inferInstance
  change Nonempty ((Core.core (B : SSet.{1}) : SSet.{1}).Edge z w)
  obtain ⟨i⟩ := (Core.core_π₀_iff (X := (B : SSet.{1})) z.val w.val).1 h
  obtain ⟨f, hf⟩ := cls_surjective i.hom
  have he : IsEquivEdge f := by
    change IsIso (cls f)
    rw [hf]
    infer_instance
  exact ⟨SSet.Edge.mk ⟨f.edge, Core.edge_mem_core f he⟩
    (Subtype.ext f.src_eq) (Subtype.ext f.tgt_eq)⟩

theorem originalF4UnitTransport (p : ℕ)
    (z : F4Core p _⦋0⦌) (ell : (Core.LMap z z) _⦋0⦌)
    (uU : InvertibleComponents.vertex (qP (Pp p) (hmP p)) 1)
    (hcomp : SSet.π₀.mk z = SSet.π₀.mk (coreVertex (Pp p) (hmP p) uU)) :
    ∃ e : F4Core p _⦋1⦌, ∃ he₀ : (F4Core p).δ 1 e = z,
      ∃ he₁ : (F4Core p).δ 0 e = coreVertex (Pp p) (hmP p) uU,
      ∃ σ : (Core.LMap (coreVertex (Pp p) (hmP p) uU)
          (coreVertex (Pp p) (hmP p) uU)) _⦋0⦌,
        picardLoopEdgeEquiv (Pp p) (hmP p) _ (SSet.π₀.mk σ) =
          congPath (Pp p) (hmP p) e he₀ he₁
            (picardLoopEdgeEquiv (Pp p) (hmP p) z (SSet.π₀.mk ell)) := by
  obtain ⟨e⟩ := F4Core_edge_of_component p hcomp
  let w := coreVertex (Pp p) (hmP p) uU
  let c := congPath (Pp p) (hmP p) e.edge e.src_eq e.tgt_eq
    (picardLoopEdgeEquiv (Pp p) (hmP p) z (SSet.π₀.mk ell))
  let a := picardLoopEdgeEquiv (Pp p) (hmP p) w
  obtain ⟨σ, hσ⟩ := SSet.π₀.mk_surjective (a.symm c)
  exact ⟨e.edge, e.src_eq, e.tgt_eq, σ, (congrArg a hσ).trans (a.apply_symm_apply c)⟩

end StableAdams.LocalizedTwoSphere.TwoSphereAdamsDegree
