module

public import StableAdams.AlgebraicTopology.Spectra.Symmetric.SuspensionSpectrum.MappingSpace.SingularComparison
import all StableAdams.AlgebraicTopology.SphericalFibration.SelfEquivalence.SuspensionSpectrum.PointedMappingComplex
public import StableAdams.Topology.FiberBundle.Join.Circle
import StableAdams.Topology.Compactness.CompactlyGenerated.KProductQuotientMap

@[expose] public section

open CategoryTheory MonoidalClosed Opposite Simplicial Topology
open StableAdams.GammaSpaceHomotopyTheory StableAdams.SectionedFibrationClassification StableAdams.SectionedFibrationClassification.CBar StableAdams.ConnectiveComplexKTheory.ContData
open StableAdams.ArithmeticFractureSquare.CompactTest

noncomputable section
namespace StableAdams.EvenPicardSpectrum.MayRectification
variable (X : PtSSet.{1}) [∀ U : SimplexCategoryᵒᵖ, Small.{0} ((PtSSet.toSSet.obj X).obj U)]

def nativePositivePointedCGWH (m : ℕ) : PtCGWH.{0} :=
  PtCGWH.of (RV (smallPointed X) (m+1)) PtCGWH.isWeakHausdorff_of_t2 (rpt (smallPointed X) (m+1))

private abbrev W (m : ℕ) := nativePositivePointedCGWH X m
private abbrev Maps (m : ℕ) := (ihom (W X m)).obj (W X m)
private abbrev Labels (m : ℕ) := TopCat.of (SM X (m+1))

def nativePositiveTopMappingSimplex {m q : ℕ} (g : C(simplexParameter q, SM X (m+1))) :
    C(simplexParameter q, Maps X m) := by
  letI : IsGeneratedBy tests.{0} (simplexParameter q) := isGeneratedBy_of_locallyCompact _
  let F := commonEvalLabelFamily X g
  let h : C(kProd.{0} (W X m) (simplexParameter q), W X m) :=
    ⟨fun z => F ((WithGeneratedByTopology.equiv z).2, (WithGeneratedByTopology.equiv z).1),
      F.continuous.comp (continuous_swap.comp WithGeneratedByTopology.continuous_equiv)⟩
  exact pointedFamilyEquiv (W X m).pt (W X m).pt ⟨h, commonEvalLabelFamily_mark X g⟩

theorem nativePositiveTopMappingSimplex_eval {m q : ℕ} (g : C(simplexParameter q, SM X (m+1)))
    (t : simplexParameter q) (x : W X m) :
    PtCGWH.ev (nativePositiveTopMappingSimplex X g t) x = commonEvalLabelFamily X g (t,x) := rfl

def nativePositiveTopMappingSing (m : ℕ) :
    TopCat.toSSet.obj (Labels X m) ⟶ SSet.uliftFunctor.{1,0}.obj (TopCat.toSSet.obj (TopCat.of (Maps X m))) where
  app U := ↾fun s => ULift.up (((TopCat.of (Maps X m)).toSSetObjEquivSet U).symm
    (nativePositiveTopMappingSimplex X ((Labels X m).toSSetObjEquivSet U s)))
  naturality U V θ := by
    apply ConcreteCategory.hom_ext
    intro s
    apply congrArg ULift.up
    apply ((TopCat.of (Maps X m)).toSSetObjEquivSet V).injective
    ext t
    change nativePositiveTopMappingSimplex X ((Labels X m).toSSetObjEquivSet V
      ((TopCat.toSSet.obj (Labels X m)).map θ s)) t = _
    let g := (Labels X m).toSSetObjEquivSet U s
    let M := TopCat.of (Maps X m)
    let G := nativePositiveTopMappingSimplex X g
    let r := (M.toSSetObjEquivSet U).symm G
    have h : M.toSSetObjEquivSet V ((TopCat.toSSet.obj M).map θ r) t =
        G (stdSimplex.map θ.unop.toOrderHom t) := TopCat.toSSetObjEquivSet_naturality_apply θ.unop r t
    refine Eq.trans ?_ h.symm
    apply PtCGWH.mapStar_hom_ext
    intro x
    change smallPowerTensorHomeo X m (sv (((Labels X m).toSSetObjEquivSet V
      ((TopCat.toSSet.obj (Labels X m)).map θ s)) t) _) =
      smallPowerTensorHomeo X m (sv (g (stdSimplex.map θ.unop.toOrderHom t)) _)
    exact congrArg (fun a : SM X (m+1) => smallPowerTensorHomeo X m
      (sv a ((smallPowerTensorHomeo X m).symm x))) (TopCat.toSSetObjEquivSet_naturality_apply θ.unop s t)

private theorem topSing_eval (m : ℕ) (U : SimplexCategoryᵒᵖ)
    (s : (TopCat.toSSet.obj (Labels X m)).obj U) (t : simplexParameter U.unop.len) (x : W X m) :
    PtCGWH.ev (((TopCat.of (Maps X m)).toSSetObjEquivSet U
      (((nativePositiveTopMappingSing X m).app U s).down)) t) x =
      commonEvalLabelFamily X ((Labels X m).toSSetObjEquivSet U s) (t,x) :=
  nativePositiveTopMappingSimplex_eval X _ _ _

private abbrev S (A : PtCGWH.{0}) := PtTop.sing ⟨TopCat.of A,A.pt⟩
private abbrev F (A : PtCGWH.{0}) := (StableAdams.SectionedFibrationClassification.SymSp.Lfree 0).obj (S A)
attribute [local instance] StableAdams.SmashingLocalization.symSimplicial
private abbrev H (A : PtCGWH.{0}) := SimplicialCategory.sHom (F A) (F A)

private def read (A : PtCGWH.{0}) {U : SimplexCategoryᵒᵖ} (h : (H A).obj U)
    (V : SimplexCategoryᵒᵖ) (θ : U ⟶ V) (x : (S A).obj V) (t : simplexParameter V.unop.len) : A :=
  (TopCat.of A).toSSetObjEquivSet V (((((nativeFreeZeroMappingIso (S A) (S A)).hom.app U h).app V θ.unop).toFun x)) t

private theorem read_ext (A : PtCGWH.{0}) {U : SimplexCategoryᵒᵖ} {f g : (H A).obj U}
    (e : ∀ V θ x t, read A f V θ x t = read A g V θ x t) : f = g := by
  apply ((nativeFreeZeroMappingIso (S A) (S A)).app U).toEquiv.injective
  apply PtSSet.MapFam.ext
  funext V θ
  apply Pointed.Hom.ext
  funext x
  apply ((TopCat.of A).toSSetObjEquivSet V).injective
  exact ContinuousMap.ext (e V θ.op x)

attribute [local irreducible] nativeFreeZeroMappingIso nativePositiveEnrichedSingMap
open private comp_apply from StableAdams.AlgebraicTopology.SphericalFibration.SelfEquivalence.SuspensionSpectrum.PointedMappingComplex

private theorem eval_transport {S S' T : Type} {f : S → T} {f' : S' → T} {a : S} {a' : S'} {r : T}
    (h : f a = r) (ha : HEq a a') (hf : HEq f f') : f' a' = r := by
  cases ha
  cases hf
  exact h

private theorem comparison_transport {B B' : PtSSet.{0}} {K P P' : SSet.{0}}
    {U V : SimplexCategoryᵒᵖ} {c : K ⟶ P} {M : P ≅ PtSSet.toSSet.obj (PtSSet.mapObj B B)}
    {M' : P' ≅ PtSSet.toSSet.obj (PtSSet.mapObj B' B')} {g : K.obj U} {θ : U ⟶ V} {x : B.obj V}
    {e' : P'.obj U} {x' : B'.obj V} (hB : B = B') (hP : P = P') (hM : HEq M M')
    (he : HEq (c.app U g) e') (hx : HEq x x') :
    HEq ((((c ≫ (M ≪≫ Models.Tau.mapObjIso B B).hom).app U g).1.app V θ) x)
      (((M'.hom.app U e').app V θ.unop).toFun x') := by
  subst hB hP
  cases hM
  cases he
  cases hx
  exact heq_of_eq (Models.Tau.mapObjIso_hom_app_coe_app B B (M.hom.app U (c.app U g)) θ x)

private theorem label_transport {B B' : PtSSet.{0}} {K : SSet.{1}} {P P' : SSet.{0}}
    {U V : SimplexCategoryᵒᵖ} {l : K ⟶ SSet.uliftFunctor.{1,0}.obj P}
    {M : P ≅ PtSSet.toSSet.obj (PtSSet.mapObj B B)}
    {M' : P' ≅ PtSSet.toSSet.obj (PtSSet.mapObj B' B')} {s : K.obj U} {α : V.unop ⟶ U.unop}
    {x : B.obj V} {e' : P'.obj U} {x' : B'.obj V} (hB : B = B') (hP : P = P') (hM : HEq M M')
    (he : HEq (l.app U s).down e') (hx : HEq x x') :
    HEq ((((l ≫ SSet.uliftFunctor.{1,0}.map M.hom).app U s).down.app V α).toFun x)
      (((M'.hom.app U e').app V α).toFun x') := by
  subst hB hP
  cases hM
  cases he
  cases hx
  rfl

private theorem read_comparison (A : PtCGWH.{0}) (U V : SimplexCategoryᵒᵖ)
    (g : (TopCat.toSSet.obj (TopCat.of ((ihom A).obj A))).obj U) (θ : U ⟶ V)
    (x : (S A).obj V) (t : simplexParameter V.unop.len) :
    read A ((nativeSingularMappingComparison A A).app U g) V θ x t =
      PtCGWH.ev (((TopCat.of ((ihom A).obj A)).toSSetObjEquivSet U g) (stdSimplex.map θ.unop.toOrderHom t))
        (((TopCat.of A).toSSetObjEquivSet V x) t) :=
  by
    have h := nativeSingularMappingComparison_read A A U V g θ x t
    unfold read
    exact eval_transport (f := fun w => (TopCat.of A).toSSetObjEquivSet V w t)
      (f' := fun w => (TopCat.of A).toSSetObjEquivSet V w t) h
      (comparison_transport (c := nativeSingularMappingComparison A A)
        (M := nativeFreeZeroMappingIso _ _) (M' := nativeFreeZeroMappingIso (S A) (S A)) (g := g)
        (θ := θ) (x := x) (e' := (nativeSingularMappingComparison A A).app U g) (x' := x)
        rfl rfl HEq.rfl HEq.rfl HEq.rfl) HEq.rfl

private theorem read_label {m : ℕ} (U V : SimplexCategoryᵒᵖ)
    (s : (TopCat.toSSet.obj (Labels X m)).obj U) (θ : U ⟶ V) (x : (S (W X m)).obj V)
    (t : simplexParameter V.unop.len) :
    read (W X m) (((nativePositiveEnrichedSingMap X m).app U s).down) V θ x t =
      commonEvalLabelFamily X ((Labels X m).toSSetObjEquivSet U s)
        (stdSimplex.map θ.unop.toOrderHom t, ((TopCat.of (W X m)).toSSetObjEquivSet V x) t) :=
  by
    have h := nativePositiveRawSingularMapping_read X m U V s θ.unop x t
    unfold read
    exact eval_transport (f := fun w => (commonRealPointed X m).X.toSSetObjEquivSet V w t)
      (f' := fun w => (TopCat.of (W X m)).toSSetObjEquivSet V w t) h
      (label_transport (l := nativePositiveEnrichedSingMap X m)
        (M := nativeFreeZeroMappingIso _ _)
        (M' := nativeFreeZeroMappingIso (S (W X m)) (S (W X m))) (s := s) (α := θ.unop) (x := x)
        (e' := ((nativePositiveEnrichedSingMap X m).app U s).down) (x' := x)
        rfl rfl HEq.rfl HEq.rfl HEq.rfl) HEq.rfl

theorem nativePositiveEnrichedSingMap_topologicalFactor (m : ℕ) :
    nativePositiveEnrichedSingMap X m = nativePositiveTopMappingSing X m ≫
      SSet.uliftFunctor.{1,0}.map (nativeSingularMappingComparison (W X m) (W X m)) := by
  apply NatTrans.ext
  funext U
  apply ConcreteCategory.hom_ext
  intro s
  apply ULift.ext
  let g := ((nativePositiveTopMappingSing X m).app U s).down
  apply read_ext (W X m)
  intro V θ x t
  exact (read_label X U V s θ x t).trans ((topSing_eval X m U s _ _).symm.trans
    (read_comparison (W X m) U V g θ x t).symm)

end StableAdams.EvenPicardSpectrum.MayRectification
