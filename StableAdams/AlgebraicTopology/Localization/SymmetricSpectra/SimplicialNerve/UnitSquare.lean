module

public import StableAdams.AlgebraicTopology.SimplicialNerve.EnrichedUnitSquares
public import StableAdams.AlgebraicTopology.Localization.SymmetricSpectra.LocalSphere
public import StableAdams.AlgebraicTopology.Spectra.Symmetric.DerivedSmash.Cofibrant
public import StableAdams.AlgebraicTopology.Localization.SymmetricSpectra.SimplicialNerve.UnitPrecomposition
public import StableAdams.AlgebraicTopology.ModelCategory.KanQuillen.TrivialFibrationLifting
public import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory Limits HomotopicalAlgebra MorphismProperty Simplicial SimplicialCategory
open StableAdams.AlgebraicPermutativeCategories.SimplicialSymmetricSpectra StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.SimplicialModelFunctionComplex StableAdams.SectionedFibrationClassification
open StableAdams.SectionedFibrationClassification.Binerve StableAdams.SectionedFibrationClassification.SymSp StableAdams.SmashingLocalization
open StableAdams.ConnectiveComplexKTheory.SymStab (centralModelStructure)
open StableAdams.SymmetricMonoidalLocalization.DerivedSymmetric

noncomputable section

namespace StableAdams.EvenPicardSpectrum.MayRectification

attribute [local instance] symSimplicial

/-- The actual simplicial enrichment of the native cofibrant spectra. -/
abbrev NativeCofSpectrum := SimplicialFull SymmetricSpectrum IsCof

private theorem nativeCentralReflect_cofibrant (p : ℕ) (E : NativeCofSpectrum) :
    IsCof (Lc p E.obj) := by
  have he : initial.to E.obj ≫ centralUnit p E.obj = initial.to (Lc p E.obj) :=
    initialIsInitial.hom_ext _ _
  change genI.rlp.llp (initial.to (Lc p E.obj))
  rw [← he]
  exact genI.rlp.llp.comp_mem _ _ E.property (centralUnit_cof p E.obj)

/-- Central reflection of a native cofibrant spectrum, still cofibrant. -/
def nativeCentralCofReflect (p : ℕ) (E : NativeCofSpectrum) : NativeCofSpectrum :=
  ⟨Lc p E.obj, nativeCentralReflect_cofibrant p E⟩

/-- The central unit in the native full subcategory. -/
abbrev nativeCentralCofUnit (p : ℕ) (E : NativeCofSpectrum) : E ⟶ nativeCentralCofReflect p E :=
  InducedCategory.homMk (centralUnit p E.obj)

/-- Objects with native and central coordinates and the actual unit between them. -/
abbrev NativeCentralUnitSquares (p : ℕ) :=
  EnrichedUnitSquares.Ob (nativeCentralCofReflect p) (nativeCentralCofUnit p)

/-- The raw projection on the native coherent nerve. -/
def nativeCentralRawNerve (p : ℕ) :
    hcNerve.{0, 1} (NativeCentralUnitSquares p) ⟶ hcNerve.{0, 1} NativeCofSpectrum :=
  DiscreteHc.hcMap (EnrichedUnitSquares.projectRaw (η := nativeCentralCofUnit p))

private theorem fullWhisker_eq {C : Type 1} [Category.{0} C] [SimplicialCategory C]
    (P : ObjectProperty C) {X Y : SimplicialFull C P} (f : X ⟶ Y) (Z : SimplicialFull C P) :
    eHomWhiskerRight SSet.{0} f Z = ((sHomFunctor C).map f.hom.op).app Z.obj := rfl

private theorem nativeCentralSourcePre_rlp (p : ℕ) (E F : NativeCofSpectrum) :
    (monomorphisms SSet.{0}).rlp (centralNativeSourcePre p E.obj (Lc p F.obj)) := by
  have hF := (central_unit_reflection p F.obj).2.2.1
  obtain ⟨fib, weak⟩ := (central_unit_reflection p E.obj).2.2.2 (Lc p F.obj) hF
  exact KQ.rlp_mono_of_trivialFibration (centralNativeSourcePre p E.obj (Lc p F.obj)) fib weak

/-- Every compatible boundary lifts through the raw coherent projection. -/
theorem nativeCentralRawNerve_rlp (p : ℕ) :
    (monomorphisms SSet.{1}).rlp (nativeCentralRawNerve p) := by
  apply EnrichedUnitSquares.projectRaw_coherentNerve_rlp
  intro E F
  rw [fullWhisker_eq IsCof]
  exact nativeCentralSourcePre_rlp p E F

abbrev NativeCentralBifSpectrum (p : ℕ) : Type 1 :=
  letI := centralModelStructure p
  McfS SymmetricSpectrum

private def centralReflectedObject (p : ℕ) (E : NativeCofSpectrum) : NativeCentralBifSpectrum p :=
  letI := centralModelStructure p
  ⟨(nativeCentralCofReflect p E).obj,
    (isCofibrant_iff _).2 ((cofibration_iff _).2 (nativeCentralReflect_cofibrant p E)),
    refl_fibrant (centralSMD p) E.obj⟩

/-- The second projection reads the reflected families between actual
cofibrant and central-fibrant spectra. -/
def nativeCentralReflected (p : ℕ) :
    EnrichedFunctor SSet.{0} (NativeCentralUnitSquares p) (NativeCentralBifSpectrum p) where
  obj E := centralReflectedObject p E.base
  map E F := (EnrichedUnitSquares.projectReflected (η := nativeCentralCofUnit p)).map E F
  map_id E := (EnrichedUnitSquares.projectReflected (η := nativeCentralCofUnit p)).map_id E
  map_comp E F G := (EnrichedUnitSquares.projectReflected (η := nativeCentralCofUnit p)).map_comp E F G

private def nativeCentralCofFunctor (p : ℕ) : NativeCofSpectrum ⥤ NativeCofSpectrum where
  obj := nativeCentralCofReflect p
  map f := InducedCategory.homMk ((LcFun p).map f.hom)
  map_id E := InducedCategory.hom_ext ((LcFun p).map_id E.obj)
  map_comp f g := InducedCategory.hom_ext ((LcFun p).map_comp f.hom g.hom)

private def nativeCentralCofUnitN (p : ℕ) : 𝟭 NativeCofSpectrum ⟶ nativeCentralCofFunctor p where
  app := nativeCentralCofUnit p
  naturality _ _ f := InducedCategory.hom_ext ((centralUnitN p).naturality f.hom)

/-- The ordinary restriction of the actual central reflection to cofibrant
inputs and cofibrant-fibrant outputs. -/
def nativeCentralBifFunctor (p : ℕ) : NativeCofSpectrum ⥤ NativeCentralBifSpectrum p where
  obj := centralReflectedObject p
  map f := InducedCategory.homMk ((LcFun p).map f.hom)
  map_id E := InducedCategory.hom_ext ((LcFun p).map_id E.obj)
  map_comp f g := InducedCategory.hom_ext ((LcFun p).map_comp f.hom g.hom)

private abbrev nativeCentralOrdinary (p : ℕ) :=
  EnrichedUnitSquares.ordinaryLift (nativeCentralCofUnitN p)

/-- The strict unit squares of a native chain, regarded as a coherent diagram. -/
def nativeCentralOrdinarySquareNerve (p : ℕ) :
    nerve NativeCofSpectrum ⟶ hcNerve.{0, 1} (NativeCentralUnitSquares p) :=
  nerveMap (nativeCentralOrdinary p) ≫ MappingComplexComponents.nerveToCoherent _

/-- Raw projection reads the same strict chain before central reflection. -/
theorem nativeCentralOrdinarySquareNerve_raw (p : ℕ) :
    nativeCentralOrdinarySquareNerve p ≫ nativeCentralRawNerve p =
      MappingComplexComponents.nerveToCoherent NativeCofSpectrum := by
  change (nerveMap (nativeCentralOrdinary p) ≫ MappingComplexComponents.nerveToCoherent _) ≫
    DiscreteHc.hcMap (EnrichedUnitSquares.projectRaw (η := nativeCentralCofUnit p)) = _
  exact (Category.assoc _ _ _).trans (EnrichedUnitSquares.ordinaryLift_nerve_raw (nativeCentralCofUnitN p))

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 900000 in
/-- Reflected projection reads the actual pointwise reflection of the
strict chain, with its usual coherent nerve map. -/
theorem nativeCentralOrdinarySquareNerve_reflected (p : ℕ) :
    nativeCentralOrdinarySquareNerve p ≫ DiscreteHc.hcMap (nativeCentralReflected p) =
      nerveMap (nativeCentralBifFunctor p) ≫ MappingComplexComponents.nerveToCoherent (NativeCentralBifSpectrum p) := by
  change (nerveMap (nativeCentralOrdinary p) ≫ MappingComplexComponents.nerveToCoherent _) ≫
    DiscreteHc.hcMap (nativeCentralReflected p) = _
  refine (Category.assoc _ _ _).trans ?_
  refine EnrichedUnitSquares.nerve_projection (nativeCentralOrdinary p) (nativeCentralReflected p)
    (nativeCentralBifFunctor p) (fun _ => rfl) ?_
  intro E F f
  refine (Category.assoc _ _ _).symm.trans ((Category.comp_id _).trans ?_)
  exact EnrichedUnitSquares.ordinaryLift_reflected (nativeCentralCofUnitN p) f

end StableAdams.EvenPicardSpectrum.MayRectification
