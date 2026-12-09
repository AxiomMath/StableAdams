module

public import StableAdams.AlgebraicTopology.AdamsConjecture.GeneratorDegree.UnitLoopTransport.AmbientRelativeNerve
public import StableAdams.AlgebraicTopology.Quasicategory.Cocartesian.MappingSpan
public import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Fold-to-unit-loop bridge: the class of the cutting loop in the fibre
-/
open CategoryTheory Simplicial Opposite StableAdams.GammaSpaceHomotopyTheory StableAdams.SectionedFibrationClassification StableAdams.SectionedFibrationClassification.QCat StableAdams.PicardGammaSpace StableAdams.PicardFundamentalGroup
open StableAdams.AlgebraicPermutativeCategories.PicardCore StableAdams.PicardCoreUnitCoordinate StableAdams.EvenPicardSpectrum.MayRectification StableAdams.PLocalStableAdamsConjecture
open StableAdams.GammaSpaceHomotopyTheory.RealizationPiZero StableAdams.MappingTorusLoopClass StableAdams.GammaSpaceHomotopyTheory.Spectrum StableAdams.PLocalStableAdamsConjecture.GammaBinary
open StableAdams.SectionedFibrationClassification.SymStab StableAdams.ConnectiveComplexKTheory.SymStab StableAdams.SectionedFibrationClassification.RelNerve
open StableAdams.SymmetricMonoidalLocalization.CentralMonoidal StableAdams.SymmetricMonoidalLocalization.DerivedSymmetric
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace StableAdams.PLocalStableAdamsConjecture.FoldToUnitLoopTrace

variable (p : ℕ)

instance fibre_quasicategory : (fibre p).Quasicategory := by
  let := (hmP p).1.1
  change (InvertibleFiberCore.presentationFibre (Pp p)).Quasicategory
  rw [InvertibleFiberCore.presentationFibre, KanFib.fib_eq]
  exact Span.fib_quasicategory (Pp p) (CoCart.vtx 1)

set_option maxHeartbeats 4000000 in
/-- The class in the fibre of the core loop cutting two Γ-fibre edges whose ambient images are
two fibre edges `E₀`, `E₁`. -/
theorem fold_loop_class {a b : (Eb1 p) _⦋0⦌} (ε₀ ε₁ : (Eb1 p).Edge a b) {A B : (fibre p) _⦋0⦌}
    (E₀ E₁ : (fibre p).Edge A B)
    (h₀ : (amb p).app (op ⦋1⦌) ε₀.edge =
      (fiberIncl (specY (WJp p)) (CoCart.pt 1)).app (op ⦋1⦌) ((fibreIso p).hom.app (op ⦋1⦌) E₀.edge))
    (h₁ : (amb p).app (op ⦋1⦌) ε₁.edge =
      (fiberIncl (specY (WJp p)) (CoCart.pt 1)).app (op ⦋1⦌) ((fibreIso p).hom.app (op ⦋1⦌) E₁.edge))
    [IsIso (cls E₀)]
    (ell : (Core.LMap ((xiIso p).inv.app _ b) ((xiIso p).inv.app _ b)) _⦋0⦌)
    (hcls : cls (ε₀.map (xiIso p).inv) ≫ cls (cutLoopEdge ell) = cls (ε₁.map (xiIso p).inv)) :
    ∃ hz : (F4I p).app (op ⦋0⦌) ((xiIso p).inv.app _ b) = B,
      cls (loopEdgeX (F4I p) _ ell) =
        eqToHom (congrArg SSet.Truncated.HomotopyCategory₂.mk hz) ≫ (inv (cls E₀) ≫ cls E₁) ≫
          eqToHom (congrArg SSet.Truncated.HomotopyCategory₂.mk hz.symm) := by
  obtain ⟨t⟩ := (tri_iff (ε₀.map (xiIso p).inv) (cutLoopEdge ell) (ε₁.map (xiIso p).inv)).2 hcls
  have hX := (tri_iff _ _ _).1 ⟨t.map (F4I p)⟩
  obtain ⟨hx0, hy0, e0⟩ := cls_of_edge_eq ((ε₀.map (xiIso p).inv).map (F4I p)) E₀
    (core_edge_eq p ε₀ E₀ h₀)
  obtain ⟨hx1, hy1, e1⟩ := cls_of_edge_eq ((ε₁.map (xiIso p).inv).map (F4I p)) E₁
    (core_edge_eq p ε₁ E₁ h₁)
  have hloop : cls ((cutLoopEdge ell).map (F4I p)) = cls (loopEdgeX (F4I p) _ ell) :=
    congrArg cls (SSet.Edge.ext rfl)
  refine ⟨hy0, ?_⟩
  rw [e0, e1, hloop] at hX
  subst hx0 hy0
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id] at hX ⊢
  rw [← hX, IsIso.inv_hom_id_assoc]

end StableAdams.PLocalStableAdamsConjecture.FoldToUnitLoopTrace
