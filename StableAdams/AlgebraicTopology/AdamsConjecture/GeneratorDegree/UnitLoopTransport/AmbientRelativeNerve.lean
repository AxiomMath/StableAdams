module

public import StableAdams.AlgebraicTopology.AdamsConjecture.GeneratorDegree.UnitLoopTransport.ZeroSpaceTrace
public import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Fold-to-unit-loop bridge: comparison in the ambient relative nerve

`xi_amb` (by `rfl`) and `fibreIso_theta` identify the two ambient inclusions; `core_edge_eq`
reads a Γ-fibre edge with a prescribed ambient image as that fibre edge in the core;
`cls_of_edge_eq` compares classes of edges with the same underlying simplex.
-/
open CategoryTheory Simplicial Opposite StableAdams.GammaSpaceHomotopyTheory StableAdams.SectionedFibrationClassification StableAdams.SectionedFibrationClassification.QCat StableAdams.PicardGammaSpace StableAdams.PicardFundamentalGroup
open StableAdams.AlgebraicPermutativeCategories.PicardCore StableAdams.PicardCoreUnitCoordinate StableAdams.EvenPicardSpectrum.MayRectification StableAdams.PLocalStableAdamsConjecture
open StableAdams.GammaSpaceHomotopyTheory.RealizationPiZero StableAdams.MappingTorusLoopClass StableAdams.GammaSpaceHomotopyTheory.Spectrum StableAdams.PLocalStableAdamsConjecture.GammaBinary
open StableAdams.SectionedFibrationClassification.SymStab StableAdams.ConnectiveComplexKTheory.SymStab StableAdams.SectionedFibrationClassification.RelNerve
open StableAdams.SymmetricMonoidalLocalization.CentralMonoidal StableAdams.SymmetricMonoidalLocalization.DerivedSymmetric
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace StableAdams.PLocalStableAdamsConjecture.FoldToUnitLoopTrace

abbrev F4I (p : ℕ) := coreIncl (S := InvertibleFiberCore.invertibleFull (Pp p) (hmP p))
abbrev amb (p : ℕ) : Eb1 p ⟶ RN (specY (WJp p)) :=
  (CommaRect.Eb (qP (Pp p) (hmP p)) (CoCart.pt 1)).ι ≫ InvertiblePresentation.inclusion (Pp p) (hmP p)
abbrev theta (p : ℕ) : fibre p ⟶ RN (specY (WJp p)) := (CoCart.fib (Pp p) (CoCart.vtx 1)).ι

theorem xi_amb (p : ℕ) : (xiIso p).hom ≫ amb p = F4I p ≫ theta p := rfl

theorem fibreIso_theta (p : ℕ) : (fibreIso p).hom ≫ fiberIncl (specY (WJp p)) (CoCart.pt 1) = theta p :=
  fibIso_hom_incl _ _ _ _

variable (p : ℕ)

/-- An edge of the Γ-fibre whose ambient image is that of a fibre edge is, read in the core, that
fibre edge. -/
theorem core_edge_eq {a b : (Eb1 p) _⦋0⦌} (ε : (Eb1 p).Edge a b) {A B : (fibre p) _⦋0⦌}
    (E : (fibre p).Edge A B)
    (h : (amb p).app (op ⦋1⦌) ε.edge =
      (fiberIncl (specY (WJp p)) (CoCart.pt 1)).app (op ⦋1⦌) ((fibreIso p).hom.app (op ⦋1⦌) E.edge)) :
    ((ε.map (xiIso p).inv).map (F4I p)).edge = E.edge := by
  apply Subtype.ext
  have h1 : (theta p).app (op ⦋1⦌) (((ε.map (xiIso p).inv).map (F4I p)).edge) =
      (amb p).app (op ⦋1⦌) ε.edge := by
    have := congrArg (fun m : F4K p ⟶ RN (specY (WJp p)) ↦
      m.app (op ⦋1⦌) ((xiIso p).inv.app (op ⦋1⦌) ε.edge)) (xi_amb p)
    refine this.symm.trans ?_
    change (amb p).app _ ((xiIso p).hom.app _ ((xiIso p).inv.app _ ε.edge)) = _
    rw [Iso.inv_hom_id_app_apply]
  have h2 : (theta p).app (op ⦋1⦌) E.edge =
      (fiberIncl (specY (WJp p)) (CoCart.pt 1)).app (op ⦋1⦌) ((fibreIso p).hom.app (op ⦋1⦌) E.edge) :=
    (congrArg (fun m : fibre p ⟶ RN (specY (WJp p)) ↦ m.app (op ⦋1⦌) E.edge) (fibreIso_theta p)).symm
  exact h1.trans (h.trans h2.symm)

/-- Classes of edges with the same underlying simplex agree up to the endpoint identifications. -/
theorem cls_of_edge_eq {X : SSet.{1}} [X.Quasicategory] {x y x' y' : X _⦋0⦌}
    (e : X.Edge x y) (e' : X.Edge x' y') (h : e.edge = e'.edge) :
    ∃ (hx : x = x') (hy : y = y'),
      cls e = eqToHom (congrArg SSet.Truncated.HomotopyCategory₂.mk hx) ≫ cls e' ≫
        eqToHom (congrArg SSet.Truncated.HomotopyCategory₂.mk hy.symm) := by
  have hx : x = x' := e.src_eq.symm.trans ((congrArg _ h).trans e'.src_eq)
  have hy : y = y' := e.tgt_eq.symm.trans ((congrArg _ h).trans e'.tgt_eq)
  subst hx hy
  refine ⟨rfl, rfl, ?_⟩
  rw [show e = e' from SSet.Edge.ext h]
  simp

end StableAdams.PLocalStableAdamsConjecture.FoldToUnitLoopTrace
