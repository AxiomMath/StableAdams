module

public import StableAdams.AlgebraicTopology.SimplicialCategory.BifibrantComparison.SimplicialComparison
public import StableAdams.AlgebraicTopology.Quasicategory.CategoricalEquivalence.CoreTestTwoOutOfThree
public import StableAdams.AlgebraicTopology.SimplicialNerve.Horn.InnerFiller
public import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# `Ψ` is a categorical equivalence

Generic `M`, `D`.

* **`psiD_catEquiv`**: `Ψ` has an inverse up to `J`-homotopies (`CET.T2`) and is a categorical
  equivalence on all full functor `∞`-categories (`JInv.IsCatEquivJ`), via the core test:
  `N_hc(pQ)` is a trivial fibration, `Λ ≫ N_hc(pQ) = N_hc(η) ≫ N_hc(Q e)`,
  `N_hc(pS) ≫ N_hc(pQ) = N_hc(Q a)`, `N_hc(pS) ≫ N_hc(pA) = 1` and the zigzag.
-/

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory Simplicial Opposite
  SimplicialCategory HomotopicalAlgebra MorphismProperty

universe u

noncomputable section

namespace StableAdams.GammaSpaceHomotopyTheory.PathObjectSimplicialCategory

open StableAdams.GammaSpaceHomotopyTheory.SimplicialModelFunctionComplex StableAdams.GammaSpaceHomotopyTheory.HammockColumnNormalization.Hammock StableAdams.GammaSpaceHomotopyTheory.DegreewiseHammockComparison.Hammock StableAdams.GammaSpaceHomotopyTheory.SimplicialIndexBarEvaluation.SCatQ
  StableAdams.GammaSpaceHomotopyTheory.UniverseGeneralHammockComparison.HamEnrU StableAdams.GammaSpaceHomotopyTheory.BifibrantLocalizationComparison StableAdams.GammaSpaceHomotopyTheory.BifibrantComparisonStrings StableAdams.SectionedFibrationClassification StableAdams.SectionedFibrationClassification.MappingSpace
  StableAdams.SectionedFibrationClassification.CoherentMapRes StableAdams.SectionedFibrationClassification.StrPrism StableAdams.SectionedFibrationClassification.FreeChain StableAdams.SectionedFibrationClassification.Binerve
  StableAdams.SectionedFibrationClassification.FunComplex SSet StableAdams.GammaSpaceHomotopyTheory.RestrictedEndRoofComparison.REnd StableAdams.GammaSpaceHomotopyTheory.StrictSequentialSpectrumModel.RoofConv StableAdams.SectionedFibrationClassification.CET

variable {M : Type (u + 1)} [Category.{u} M] [ModelCategory M] [SimplicialCategory M]
  [HasColimitsOfSize.{0, 0} M] [HasLimitsOfSize.{0, 0} M] (D : SimplicialModelFunctionComplex.SimplicialModelData M)

/-! ### `Ψ` is a categorical equivalence -/

/-- **`Ψ` is a categorical equivalence**: an inverse up to `J`-homotopies, and an equivalence on all
full functor `∞`-categories. -/
theorem psiD_catEquiv :
    haveI := CoherentHorn.hcNerve_quasicategory (O := UF M) (kan_UF D)
    haveI := CoherentHorn.hcNerve_quasicategory (O := QCat (HM M)) (fun a b => kan_hom a b)
    CET.T2 (PsiD D) ∧ JInv.IsCatEquivJ (PsiD D) := by
  have iUF := CoherentHorn.hcNerve_quasicategory (O := UF M) (kan_UF D)
  have iQU := CoherentHorn.hcNerve_quasicategory (O := QCat (UF M)) (fun a b => kan_hom a b)
  have iD := CoherentHorn.hcNerve_quasicategory (O := QCat (DF M)) (fun a b => kan_hom a b)
  have iC := CoherentHorn.hcNerve_quasicategory (O := QCat (HC M)) (fun a b => kan_hom a b)
  have iL := CoherentHorn.hcNerve_quasicategory (O := QCat (HM M)) (fun a b => kan_hom a b)
  have iP := CoherentHorn.hcNerve_quasicategory (O := PQ M)
    (pHom_kan (qaF M) (fun a b => kan_hom a b) (fun a b => kan_hom a b))
  obtain ⟨⟨-, hU⟩, ⟨-, hE⟩, ⟨-, hA⟩, ⟨-, hI⟩, -⟩ := bifibrant_localization_zigzag D
  have tU : T3 (DiscreteHc.hcMap (unitU M)) := t3_of_t2 hU
  have tE : T3 (DiscreteHc.hcMap (qeF M)) := t3_of_t2 hE
  have tA : T3 (DiscreteHc.hcMap (qaF M)) := t3_of_t2 hA
  have tI : T3 (DiscreteHc.hcMap (qIota M)) := t3_of_t2 hI
  have tQ : T3 (hcPQ M) := t3_of_t2 (t2_of_rlp_mono _ (hcPQ_rlp D))
  have tL : T3 (LamD D) :=
    t3_of_comp_left tQ ((congrArg (fun f => T3 f) (LamD_fac D)).mpr (t3_comp tU tE))
  have tS : T3 (DiscreteHc.hcMap (pS (qaF M))) :=
    t3_of_comp_left tQ ((congrArg (fun f => T3 f) (hcMap_pS_pQ (qaF M))).mpr tA)
  have tP : T3 (hcPA M) :=
    t3_of_comp_right tS ((congrArg (fun f => T3 f) (hcMap_pS_pA (qaF M))).mpr t3_id)
  have t2 : T2 (PsiD D) := t2_of_t3 (t3_comp tL (t3_comp tP tI))
  exact ⟨t2, (categorical_equivalence_functor_core_test (PsiD D)).2.2.2 t2⟩

end StableAdams.GammaSpaceHomotopyTheory.PathObjectSimplicialCategory
