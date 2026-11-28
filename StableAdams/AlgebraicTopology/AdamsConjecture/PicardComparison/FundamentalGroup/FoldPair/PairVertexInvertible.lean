module

public import StableAdams.AlgebraicTopology.Picard.PLocal.SmashInverse
public import StableAdams.AlgebraicTopology.Picard.Even.UnitCoordinate.HomotopyCategoryComparison
import StableAdams.Tactic.Extensions

@[expose] public section

attribute [local irreducible] StableAdams.SectionedFibrationClassification.SymSp.RelSmash.relMonoidal

open CategoryTheory MonoidalCategory Simplicial Opposite
open StableAdams.GammaSpaceHomotopyTheory StableAdams.SectionedFibrationClassification StableAdams.SectionedFibrationClassification.RelNerve StableAdams.PicardGammaSpace
open StableAdams.AlgebraicPermutativeCategories.PicardCore StableAdams.PicardCoreUnitCoordinate
open StableAdams.SectionedFibrationClassification.SymStab StableAdams.ConnectiveComplexKTheory.SymStab
open StableAdams.SymmetricMonoidalLocalization.CentralMonoidal StableAdams.SymmetricMonoidalLocalization.DerivedSymmetric

noncomputable section

namespace StableAdams.LocalizedTwoSphere.TwoSphereAdamsDegree

private abbrev Qp (p : ℕ) := (WCW (WJp p)).Q
private abbrev ambientCore (p : ℕ) := InvertiblePresentation.coreProjection (Pp p)
private abbrev ambientLeft (p : ℕ) := InvertiblePresentation.core_left (Pp p) (hmP p)
private abbrev ambientMonoidal (p : ℕ) := InvertiblePresentation.core_monoidal (Pp p) (hmP p)

def nativePairOriginalVertex (p : ℕ) (D V : CofSp) :
    InvertibleComponents.vertex (ambientCore p) 2 :=
  coreV (Pp p) (hmP p) 2 (fv 2 (lvn p 2 (pairFam D V)))

theorem nativePairProjection_invertible (p : ℕ) (D V : CofSp)
    (ev : (Qp p).obj (V ⊗ D) ≅ (Qp p).obj (𝟙_ CofSp)) (i : Fin 2) :
    IsInvertible p (vtx p ((pushA (InvertibleComponents.baseMap
      (StableAdams.GammaSpaceHomotopyTheory.FinPt.proj 2 i))).obj (pairFam D V))) := by
  apply (isInvertible_vtx_iff_smash p _).2
  fin_cases i
  · refine ⟨V, ⟨(Qp p).mapIso (whiskerRightIso
      (eqToIso (fib1_pr0_pair D V) ≪≫ ρ_ D) V ≪≫ β_ D V) ≪≫ ev⟩⟩
  · refine ⟨D, ⟨(Qp p).mapIso (whiskerRightIso
      (eqToIso (fib1_pr1_pair D V) ≪≫ ρ_ V) D) ≪≫ ev⟩⟩

theorem nativePairOriginalVertex_retained (p : ℕ) (D V : CofSp)
    (ev : (Qp p).obj (V ⊗ D) ≅ (Qp p).obj (𝟙_ CofSp)) :
    InvertiblePicard.P (ambientCore p) (ambientLeft p) (ambientMonoidal p)
      (nativePairOriginalVertex p D V).val := by
  let G := ambientCore p
  let hl := ambientLeft p
  let hm := ambientMonoidal p
  let w := nativePairOriginalVertex p D V
  apply (InvertibleRestriction.predicate_fibre_iff G hl hm w).2
  intro i
  let f := StableAdams.GammaSpaceHomotopyTheory.FinPt.proj 2 i
  let α := InvertibleComponents.baseMap.{1} f
  let x := lvn p 2 (pairFam D V)
  let y := coreV (Pp p) (hmP p) 1 (vtx p ((pushA α).obj (pairFam D V)))
  let M := (InvertibleComponents.componentMonoid G hl hm).toMonoid
  have hLift : InvertibleComponents.Lifted G f w y := by
    have h := lifted_fv (hmP p) f x
    rw [map_lvn p α (pairFam D V)] at h
    exact h
  have hEq : InvertibleComponents.act G hl f (SSet.π₀.mk w) = SSet.π₀.mk y :=
    InvertibleComponents.lifted_component G hl f w y hLift
  have hInv : InvertibleComponents.IsInvertible G hl hm y := nativePairProjection_invertible p D V ev i
  change @IsUnit _ M (InvertibleComponents.act G hl f (SSet.π₀.mk w))
  exact hEq.symm ▸ hInv

end StableAdams.LocalizedTwoSphere.TwoSphereAdamsDegree
