module

public import StableAdams.AlgebraicTopology.Localization.SymmetricSpectra.SimplicialNerve.UnitSquare
public import StableAdams.AlgebraicTopology.SimplicialCategory.BifibrantComparison.SourceTriangle
public import StableAdams.AlgebraicTopology.Quasicategory.SymmetricMonoidal.Localization.CofibrantSymmetricSpectra
public import StableAdams.AlgebraicTopology.SimplicialCategory.BifibrantComparison.CoherentNerveComparison
import StableAdams.AlgebraicTopology.Quasicategory.Localization.WeakTransformationJHomotopy
import StableAdams.AlgebraicTopology.Localization.SymmetricSpectra.LocalEquivalenceOfFibrant
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory HomotopicalAlgebra Simplicial SimplicialCategory
open StableAdams.AlgebraicPermutativeCategories.SimplicialSymmetricSpectra StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.SimplicialModelFunctionComplex StableAdams.GammaSpaceHomotopyTheory.BifibrantComparisonStrings
open StableAdams.SectionedFibrationClassification StableAdams.SectionedFibrationClassification.Binerve StableAdams.SectionedFibrationClassification.SymSp StableAdams.SectionedFibrationClassification.SymStab
open StableAdams.SectionedFibrationClassification.QCat (JHomotopy)
open StableAdams.SmashingLocalization
open StableAdams.ConnectiveComplexKTheory.SymStab (WJp centralModelStructure levelW_le_WJp)
open StableAdams.SymmetricMonoidalLocalization.DerivedSymmetric StableAdams.SymmetricMonoidalLocalization.CentralMonoidal

noncomputable section

namespace StableAdams.EvenPicardSpectrum.MayRectification

universe u

/-- The universe comparison carries ordinary chains to the same chains with
their mapping simplices lifted. -/
private theorem ordinaryCoherent_ulift {M : Type (u + 1)} [Category.{u} M]
    [ModelCategory M] [SimplicialCategory M] :
    MappingComplexComponents.nerveToCoherent (McfS M) ≫ (CoherentNerveUniverseLift.ulNerveIso.{u, u + 1} (McfS M)).inv =
      BifibrantComparisonSourceTriangle.iN M := by
  symm
  apply (Iso.eq_comp_inv _).2
  ext N x
  refine EnrichedFunctor.ext SSet.{u} (fun _ => rfl) fun a b => ?_
  refine NatTrans.ext (funext fun U => ConcreteCategory.hom_ext _ _ fun s => ?_)
  have h : a.as ≤ b.as := SimplicialThickening.Path.le (DiscreteHc.pathOf' s)
  erw [Category.comp_id]
  change ULift.down ((((MappingComplexComponents.chainFunctor (C := BifibrantLocalizationComparison.UF M) _).map _ _).app U _)) = _
  have hl : (CoherentNerveUniverseLift.eU.{u, u + 1} N.unop.len).symm a.as ≤ (CoherentNerveUniverseLift.eU.{u, u + 1} N.unop.len).symm b.as := h
  rw [MappingComplexComponents.chainFunctor_map _ hl]
  change _ = ((MappingComplexComponents.chainFunctor (C := McfS M) (MappingComplexComponents.uliftChain x)).map a b).app U s
  rw [MappingComplexComponents.chainFunctor_map _ h]
  rfl

attribute [local instance] symSimplicial

/-- The coherent localization comparison for the actual central spectrum model. -/
abbrev nativeCentralPsi (p : ℕ) :
    hcNerve.{0, 1} (NativeCentralBifSpectrum p) ⟶ LocalizedFunctorJHomotopy.LL.{0, 1} (WJp p) :=
  letI := centralModelStructure p
  PathObjectSimplicialCategory.PsiCf (centralSMD p)

/-- The comparison adjusted on the ordinary source triangle. -/
abbrev nativeCentralPsi' (p : ℕ) :
    hcNerve.{0, 1} (NativeCentralBifSpectrum p) ⟶ LocalizedFunctorJHomotopy.LL.{0, 1} (WJp p) :=
  letI := centralModelStructure p
  (CoherentNerveUniverseLift.ulNerveIso.{0, 1} (McfS SymmetricSpectrum)).inv ≫ BifibrantComparisonSourceTriangle.PsiD' (centralSMD p)

/-- The ordinary nerve of the actual reflected chain, mapped into the
localization of the central model on symmetric spectra. -/
def nativeCentralOrdinaryLocalization (p : ℕ) :
    nerve NativeCofSpectrum ⟶ LocalizedFunctorJHomotopy.LL.{0, 1} (WJp p) :=
  letI := centralModelStructure p
  nerveMap (nativeCentralBifFunctor p) ≫ BifibrantLocalizationComparison.nerveI SymmetricSpectrum ≫ LocalizedFunctorJHomotopy.ell (WJp p)

private theorem nativeCentralPsi'_source (p : ℕ) :
    letI := centralModelStructure p
    MappingComplexComponents.nerveToCoherent (NativeCentralBifSpectrum p) ≫ nativeCentralPsi' p =
      BifibrantLocalizationComparison.nerveI SymmetricSpectrum ≫ LocalizedFunctorJHomotopy.ell (WJp p) := by
  let := centralModelStructure p
  exact (Category.assoc _ _ _).symm.trans
    ((congrArg (· ≫ BifibrantComparisonSourceTriangle.PsiD' (centralSMD p)) ordinaryCoherent_ulift).trans
      ((Category.assoc _ _ _).trans (BifibrantComparisonSourceTriangle.psiD'_source (centralSMD p))))

/-- The prescribed reflected endpoint followed by the adjusted comparison
reads the localization of the actual ordinary chain. -/
theorem nativeCentralOrdinarySquareNerve_psi' (p : ℕ) :
    nativeCentralOrdinarySquareNerve p ≫ DiscreteHc.hcMap (nativeCentralReflected p) ≫
        nativeCentralPsi' p =
      nativeCentralOrdinaryLocalization p := by
  exact (Category.assoc _ _ _).symm.trans
    ((congrArg (· ≫ nativeCentralPsi' p) (nativeCentralOrdinarySquareNerve_reflected p)).trans
      ((Category.assoc _ _ _).trans
        (congrArg (nerveMap (nativeCentralBifFunctor p) ≫ ·) (nativeCentralPsi'_source p))))

/-- The comparison from the localization used by the native May spectrum
diagram to the localization used by the central coherent nerve. -/
abbrev nativeCentralCofLocIncl (p : ℕ) :
    LocalizedFunctorJHomotopy.LL.{0, 1} (WCW (WJp p)) ⟶ LocalizedFunctorJHomotopy.LL.{0, 1} (WJp p) :=
  LocalizedFunctorJHomotopy.LMap (ObjectProperty.ι IsCof) (incl_rel (WJp p))

/-- The native May chain localized before any central fibrant replacement. -/
abbrev nativeCentralUnreflectedLocalization (p : ℕ) :
    nerve NativeCofSpectrum ⟶ LocalizedFunctorJHomotopy.LL.{0, 1} (WJp p) :=
  LocalizedFunctorJHomotopy.ell (WCW (WJp p)) ≫ nativeCentralCofLocIncl p

/-- The actual central unit compares the localized unreflected and reflected
ordinary endpoints for every native cofibrant chain. -/
theorem nativeCentralOrdinaryLocalization_jHomotopy (p : ℕ) :
    Nonempty (JHomotopy (nativeCentralUnreflectedLocalization p) (nativeCentralOrdinaryLocalization p)) := by
  let := centralModelStructure p
  let I := ObjectProperty.ι IsCof
  let R := I ⋙ LcFun p
  have hR : WCW (WJp p) ≤ (WJp p).inverseImage R := fun _ _ f h =>
    levelW_le_WJp p _ (LcFun_map_levelW p f.hom h)
  obtain ⟨H⟩ := LocalizedFunctorJHomotopy.LMap_jHomotopy I R (incl_rel (WJp p)) hR
    ((Functor.rightUnitor I).inv ≫ Functor.whiskerLeft I (centralUnitN p)) (by
      intro E
      change WJp p (𝟙 E.obj ≫ centralUnit p E.obj)
      rw [Category.id_comp]
      exact centralUnit_WJp p E.obj)
  have hr : LocalizedFunctorJHomotopy.ell (WCW (WJp p)) ≫ LocalizedFunctorJHomotopy.LMap R hR =
      nativeCentralOrdinaryLocalization p :=
    (LocalizedFunctorJHomotopy.ell_natural R hR).symm.trans rfl
  exact hr ▸ ⟨CTest.JHomotopy.pre H (LocalizedFunctorJHomotopy.ell (WCW (WJp p)))⟩

end StableAdams.EvenPicardSpectrum.MayRectification
