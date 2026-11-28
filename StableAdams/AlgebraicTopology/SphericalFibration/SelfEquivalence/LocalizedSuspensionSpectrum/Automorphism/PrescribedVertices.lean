module

public import StableAdams.AlgebraicTopology.SphericalFibration.SelfEquivalence.LocalizedSuspensionSpectrum.Automorphism.LocalizationUnitLift
import all StableAdams.AlgebraicTopology.SphericalFibration.SelfEquivalence.LocalizedSuspensionSpectrum.Automorphism.LocalizationUnitLift
public import StableAdams.AlgebraicTopology.Localization.SymmetricSpectra.LocalSphere

@[expose] public section
open CategoryTheory Simplicial Opposite MonoidalCategory SimplicialCategory
open StableAdams.GammaSpaceHomotopyTheory StableAdams.ConnectiveComplexKTheory.ContData StableAdams.AlgebraicPermutativeCategories.SimplicialSymmetricSpectra StableAdams.SectionedFibrationClassification.SymSp StableAdams.SmashingLocalization
noncomputable section
namespace StableAdams.EvenPicardSpectrum.MayRectification
open private E K up centralLabelVertex rawLabel mark mark_raw vertex_central from StableAdams.AlgebraicTopology.SphericalFibration.SelfEquivalence.LocalizedSuspensionSpectrum.Automorphism.LocalizationUnitLift
attribute [local instance] symSimplicial
private abbrev D (P : Type 1) : SSet.{1} := (Functor.const _).obj P

private def assembleVertices {P : Type 1} {K : SSet.{1}} (g : P → ((Δ[0] : SSet.{1}) ⟶ K)) :
    D P ⟶ K where
  app U := ↾fun a => (g a).app U (SSet.stdSimplex.const 0 0 U)
  naturality U V θ := by
    refine ConcreteCategory.hom_ext _ _ fun a => ?_
    have h := ConcreteCategory.congr_hom ((g a).naturality θ) (SSet.stdSimplex.const 0 0 U)
    exact (congrArg ((g a).app V) (SSet.stdSimplex.objEquiv.injective (Subsingleton.elim _ _))).trans h

private theorem assembleVertices_comp {P : Type 1} {K L : SSet.{1}}
    (g : P → ((Δ[0] : SSet.{1}) ⟶ K)) (f : K ⟶ L) :
    assembleVertices g ≫ f = assembleVertices (fun a => g a ≫ f) := rfl

private def pureVertex {P : Type 1} (a : P) : (Δ[0] : SSet.{1}) ⟶ D P where
  app _ := ↾fun _ => a

private theorem pureVertex_assemble {P : Type 1} {K : SSet.{1}} (a : P) (g : P → ((Δ[0] : SSet.{1}) ⟶ K)) :
    pureVertex a ≫ assembleVertices g = g a := by
  apply NatTrans.ext
  funext U
  apply ConcreteCategory.hom_ext
  intro t
  exact congrArg ((g a).app U) (SSet.stdSimplex.objEquiv.injective (Subsingleton.elim _ _))
private theorem assembleVertices_mono {P : Type 1} {K : SSet.{1}}
    (g : P → ((Δ[0] : SSet.{1}) ⟶ K)) (inj : Function.Injective g) :
    Mono (assembleVertices g) := by
  rw [NatTrans.mono_iff_mono_app]
  intro U
  apply (mono_iff_injective _).mpr
  intro a b h
  let j := (SimplexCategory.const ⦋0⦌ U.unop 0).op
  let f := assembleVertices g
  have eqn (a : P) : f.app (op ⦋0⦌) a = K.map j (f.app U a) :=
    ConcreteCategory.congr_hom (f.naturality j) a
  apply inj
  apply SSet.yonedaEquiv.injective
  have hz := (eqn a).trans ((congrArg (K.map j) h).trans (eqn b).symm)
  change (g a).app _ (SSet.stdSimplex.const 0 0 _) = (g b).app _ (SSet.stdSimplex.const 0 0 _) at hz
  have hx : SSet.stdSimplex.const.{1} 0 0 (op ⦋0⦌) = SSet.stdSimplex.objEquiv.symm (𝟙 ⦋0⦌) :=
    SSet.stdSimplex.objEquiv.injective (Subsingleton.elim _ _)
  rw [hx] at hz
  exact hz
variable (X : PtSSet.{1})
  [∀ U : SimplexCategoryᵒᵖ, Small.{0} ((PtSSet.toSSet.obj X).obj U)]

omit [∀ U : SimplexCategoryᵒᵖ, Small.{0} ((PtSSet.toSSet.obj X).obj U)] in
private theorem mark_injective (m : ℕ) : Function.Injective (mark X (m := m)) := by
  intro a b h
  let T := TopCat.of (SM X (m+1))
  have hh := congrArg (fun u => T.toSSetObjEquivSet (op ⦋0⦌) (SSet.yonedaEquiv u)) h
  simp only [mark, Equiv.apply_symm_apply] at hh
  exact congrArg (fun k : C(simplexParameter 0, SM X (m+1)) => k default) hh

theorem nativePositiveCentralEnrichedSingMap_all_labels (p m : ℕ) :
    ∃ l : K X m ⟶ up.obj (sHom (Lc p (E X m)) (Lc p (E X m))),
      (∀ a : SM X (m+1), mark X a ≫ l = centralLabelVertex ((LcFun p).map (rawLabel X a))) ∧
      l ≫ up.map (centralNativeSourcePre p (E X m) (Lc p (E X m))) =
        nativePositiveEnrichedSingMap_toCentral X p m := by
  let i := assembleVertices (mark X (m := m))
  let c := fun a : SM X (m+1) => centralLabelVertex ((LcFun p).map (rawLabel X a))
  let : Mono i := assembleVertices_mono _ (mark_injective X m)
  have fac (a : SM X (m+1)) : c a ≫ up.map (centralNativeSourcePre p (E X m) (Lc p (E X m))) =
      mark X a ≫ nativePositiveEnrichedSingMap_toCentral X p m :=
    (vertex_central p (rawLabel X a)).trans
      ((congrArg (· ≫ _) (mark_raw X a).symm).trans (Category.assoc _ _ _))
  obtain ⟨l,hl,hs⟩ := nativePositiveCentralEnrichedSingMap_relative_lift X p m i (assembleVertices c)
    ((assembleVertices_comp c _).trans ((congrArg assembleVertices (funext fac)).trans
      (assembleVertices_comp _ _).symm))
  refine ⟨l, fun a => ?_, hs⟩
  exact (congrArg (· ≫ l) (pureVertex_assemble a _).symm).trans
    ((Category.assoc _ _ _).trans ((congrArg (pureVertex a ≫ ·) hl).trans (pureVertex_assemble a c)))

end StableAdams.EvenPicardSpectrum.MayRectification
