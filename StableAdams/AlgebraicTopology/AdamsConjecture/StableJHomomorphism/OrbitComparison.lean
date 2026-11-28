module

public import StableAdams.AlgebraicTopology.AdamsConjecture.JClassifier.ZeroSectionBar
public import StableAdams.AlgebraicTopology.AdamsConjecture.AdamsOrbit.Generator.DerivedCoequalizer
import StableAdams.AlgebraicTopology.GammaSpace.SegalSpectrum.HomotopyCategory
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory MonoidalCategory AlgebraicGeometry Simplicial Topology
open StableAdams.GammaSpaceHomotopyTheory StableAdams.AlgebraicPermutativeCategories StableAdams.AlgebraicPermutativeCategories.FullDomain StableAdams.AlgebraicPermutativeCategories.EtGamma StableAdams.ConnectiveComplexKTheory.GammaSpaceRigidSections
open StableAdams.EtaleHomotopyType StableAdams.EtaleHomotopyType.RigidNerveEtaleComparison StableAdams.ArithmeticFractureSquare.TeichFrob StableAdams.ArithmeticFractureSquare.ModP.Et
open StableAdams.ArithmeticFractureSquare.ModP StableAdams.ArithmeticFractureSquare.PointNerve
open StableAdams.ArithmeticFractureSquare.RigidReedyU StableAdams.ArithmeticFractureSquare.RigidReedyU.AdamsTop
open StableAdams.SectionedSmashFibration StableAdams.SectionedSmashFibration.SectionedGammaSpace
open CategoryTheory.Limits StableAdams.GammaSpaceHomotopyTheory.GammaSpaceConnectedCover
open StableAdams.SectionedFibrationClassification StableAdams.SectionedFibrationClassification.CBar
open StableAdams.SequentialDerivedCoequalizer StableAdams.FreeSequentialSpectra

noncomputable section

namespace StableAdams.PLocalStableAdamsConjecture

section Natural

abbrev nablaAdams {V : GammaSpace.{1}} (f : V ⟶ V) : (V.nabla : Stable.{1}) ⟶ V.nabla :=
  GammaSpace.nablaMap f

theorem nabla_square {V W : GammaSpace.{1}} (f : V ⟶ V) (g : W ⟶ W) (e : V ⟶ W)
    (hsq : f ≫ e = e ≫ g) : GammaSpace.nablaMap f ≫ GammaSpace.nablaMap e =
      GammaSpace.nablaMap e ≫ GammaSpace.nablaMap g := by
  change nablaFunctor.map f ≫ nablaFunctor.map e = nablaFunctor.map e ≫ nablaFunctor.map g
  rw [← Functor.map_comp, ← Functor.map_comp, hsq]

def orbitPairHom {V W : GammaSpace.{1}} (f : V ⟶ V) (g : W ⟶ W) (e : V ⟶ W)
    (hsq : f ≫ e = e ≫ g) : adamsPair (nablaAdams f) ⟶ adamsPair (nablaAdams g) :=
  parallelPairHom _ _ _ _ (GammaSpace.nablaMap e) (GammaSpace.nablaMap e)
    ((Category.id_comp _).trans (Category.comp_id _).symm) (nabla_square f g e hsq)

theorem homotopyOrbitInclusion_natural {V W : GammaSpace.{1}} (f : V ⟶ V) (g : W ⟶ W) (e : V ⟶ W)
    (hsq : f ≫ e = e ≫ g) :
    homotopyOrbitInclusion (nablaAdams f) ≫ Ho.map (derivedFunctor.map (orbitPairHom f g e hsq)) =
      Ho.map (GammaSpace.nablaMap e) ≫ homotopyOrbitInclusion (nablaAdams g) := by
  have hn := derivedIso_natural (adamsPair (nablaAdams f)) Ho (orbitPairHom f g e hsq)
  have hb := StableAdams.HomotopyCoequalizerCylinder.base_map ((orbitPairHom f g e hsq).app WalkingParallelPair.zero)
    ((orbitPairHom f g e hsq).app WalkingParallelPair.one)
    ((orbitPairHom f g e hsq).naturality WalkingParallelPairHom.left)
    ((orbitPairHom f g e hsq).naturality WalkingParallelPairHom.right)
  calc homotopyOrbitInclusion (nablaAdams f) ≫ Ho.map (derivedFunctor.map (orbitPairHom f g e hsq))
      = Ho.map (base (𝟙 V.nabla) (GammaSpace.nablaMap f)) ≫
          ((derivedIso (adamsPair (nablaAdams f)) Ho).hom ≫
            Ho.map (derivedFunctor.map (orbitPairHom f g e hsq))) := Category.assoc _ _ _
    _ = Ho.map (base (𝟙 V.nabla) (GammaSpace.nablaMap f)) ≫
          (Ho.map (cylinderStableFunctor.map (orbitPairHom f g e hsq)) ≫
            (derivedIso (adamsPair (nablaAdams g)) Ho).hom) := congrArg (_ ≫ ·) hn.symm
    _ = Ho.map (base (𝟙 V.nabla) (GammaSpace.nablaMap f) ≫
            cylinderStableFunctor.map (orbitPairHom f g e hsq)) ≫
          (derivedIso (adamsPair (nablaAdams g)) Ho).hom :=
        (Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) (Ho.map_comp _ _).symm)
    _ = Ho.map (GammaSpace.nablaMap e ≫ base (𝟙 W.nabla) (GammaSpace.nablaMap g)) ≫
          (derivedIso (adamsPair (nablaAdams g)) Ho).hom :=
        congrArg (fun x => Ho.map x ≫ (derivedIso (adamsPair (nablaAdams g)) Ho).hom) hb
    _ = Ho.map (GammaSpace.nablaMap e) ≫ homotopyOrbitInclusion (nablaAdams g) :=
        (congrArg (· ≫ _) (Ho.map_comp _ _)).trans (Category.assoc _ _ _)

end Natural

variable (p : ℕ) [Fact p.Prime] {q : ℕ} [Fact q.Prime] (E : StableAdams.ArithmeticFractureSquare.ComplexEmbedding q)
  (eP : Vtx (ptsF (StableAdams.ArithmeticFractureSquare.Totalization.completionFunctor₀ p)))
  (eS : Vtx (setF (StableAdams.ArithmeticFractureSquare.Totalization.completionFunctor₀ p) ⋙
    ihom (etC ℂ (StableAdams.ArithmeticFractureSquare.Totalization.completionFunctor₀ p) (constSpec ℂ))))
  (e₁ eE e₃ : Vtx (etF (StableAdams.ArithmeticFractureSquare.Totalization.completionFunctor₀ p) ⋙
    ihom (etC ℂ (StableAdams.ArithmeticFractureSquare.Totalization.completionFunctor₀ p) (constSpec ℂ))))

abbrev arithmeticFractureBGL : RigSObj.{1} := AFS.afsObj (kapAn p E eP eS eE e₁ e₃)

abbrev fracAdamsMap : arithmeticFractureBGL p E eP eS e₁ eE e₃ ⟶ arithmeticFractureBGL p E eP eS e₁ eE e₃ :=
  psiAFSTop p E eP eS eE e₁ e₃

variable (X : SmashPow.PtSSet.{1})
  (hRF : IsSectioned X (Constr.RF.obj (arithmeticFractureBGL p E eP eS e₁ eE e₃)))
  (hAdams : RigSObj.IsEquiv (Constr.RF.map (fracAdamsMap p E eP eS e₁ eE e₃)))

abbrev barAdams :=
  nablaAdams (rfZeroRigidBarGammaAdams (arithmeticFractureBGL p E eP eS e₁ eE e₃) (fracAdamsMap p E eP eS e₁ eE e₃) X hRF hAdams)

def jOrbitIso :
    Ho.obj (homotopyOrbits (segalAdams p E eP eS e₁ eE e₃) : Spectrum.{1}) ≅
      Ho.obj (homotopyOrbits (barAdams p E eP eS e₁ eE e₃ X hRF hAdams) : Spectrum.{1}) :=
  original_rf_to_bar_derived_orbits (arithmeticFractureBGL p E eP eS e₁ eE e₃) (fracAdamsMap p E eP eS e₁ eE e₃) X hRF hAdams

abbrev singAdams := rfSingularZeroGammaAdams (arithmeticFractureBGL p E eP eS e₁ eE e₃) (fracAdamsMap p E eP eS e₁ eE e₃)

theorem uB_adams :
    RigSHom.zeroNat (show RigSHom (Constr.RF.obj (arithmeticFractureBGL p E eP eS e₁ eE e₃)).X
        (Constr.RF.obj (arithmeticFractureBGL p E eP eS e₁ eE e₃)).X from Constr.RF.map (fracAdamsMap p E eP eS e₁ eE e₃)) ≫
      uB (Constr.RF.obj (arithmeticFractureBGL p E eP eS e₁ eE e₃)).X.zeroGamma =
    uB (Constr.RF.obj (arithmeticFractureBGL p E eP eS e₁ eE e₃)).X.zeroGamma ≫ singAdams p E eP eS e₁ eE e₃ := by
  apply ObjectProperty.hom_ext
  exact NatTrans.ext (funext fun Y ↦ uF.naturality
    ((RigSHom.zeroNat (show RigSHom (Constr.RF.obj (arithmeticFractureBGL p E eP eS e₁ eE e₃)).X
        (Constr.RF.obj (arithmeticFractureBGL p E eP eS e₁ eE e₃)).X from
          Constr.RF.map (fracAdamsMap p E eP eS e₁ eE e₃))).hom.app Y))

abbrev rfPairHom := orbitPairHom _ (singAdams p E eP eS e₁ eE e₃) _ (uB_adams p E eP eS e₁ eE e₃)

abbrev barPairHom :=
  orbitPairHom _ (singAdams p E eP eS e₁ eE e₃)
    (rfZeroRigidBarGammaEval (arithmeticFractureBGL p E eP eS e₁ eE e₃) X hRF)
    (original_rf_zero_gamma_eval_adams (arithmeticFractureBGL p E eP eS e₁ eE e₃) (fracAdamsMap p E eP eS e₁ eE e₃) X hRF hAdams)

theorem barPairHom_weak :
    Spectrum.IsStableWeakEquivalence (derivedFunctor.map (barPairHom p E eP eS e₁ eE e₃ X hRF hAdams)) := by
  have hm := RelativeCategoryHammocks.levelWeak_le_stableWeak (StableAdams.GammaSpaceHomotopyTheory.SegalSpectrification.nabla_isLevelWeakEquivalence _
    (original_rf_zero_gamma_eval_level_weak (arithmeticFractureBGL p E eP eS e₁ eE e₃) X hRF))
  exact derivedFunctor_weak _ (by rintro (_ | _) <;> exact hm)

theorem jOrbitIso_hom_bar :
    (jOrbitIso p E eP eS e₁ eE e₃ X hRF hAdams).hom ≫
        Ho.map (derivedFunctor.map (barPairHom p E eP eS e₁ eE e₃ X hRF hAdams)) =
      Ho.map (derivedFunctor.map (rfPairHom p E eP eS e₁ eE e₃)) := by
  change (Ho.map (derivedFunctor.map (rfPairHom p E eP eS e₁ eE e₃)) ≫
      (Localization.isoOfHom Ho RelativeCategoryHammocks.stableWeakEquivalences
        (derivedFunctor.map (barPairHom p E eP eS e₁ eE e₃ X hRF hAdams))
        (barPairHom_weak p E eP eS e₁ eE e₃ X hRF hAdams)).inv) ≫ _ = _
  rw [Category.assoc]
  exact (congrArg (_ ≫ ·) (Iso.inv_hom_id _)).trans (Category.comp_id _)

theorem homotopyOrbitInclusion_jOrbitIso :
    homotopyOrbitInclusion (segalAdams p E eP eS e₁ eE e₃) ≫ (jOrbitIso p E eP eS e₁ eE e₃ X hRF hAdams).hom ≫
        Ho.map (derivedFunctor.map (barPairHom p E eP eS e₁ eE e₃ X hRF hAdams)) =
      Ho.map (GammaSpace.nablaMap (uB (Constr.RF.obj (arithmeticFractureBGL p E eP eS e₁ eE e₃)).X.zeroGamma)) ≫
        homotopyOrbitInclusion (nablaAdams (singAdams p E eP eS e₁ eE e₃)) :=
  (congrArg (_ ≫ ·) (jOrbitIso_hom_bar p E eP eS e₁ eE e₃ X hRF hAdams)).trans
    (homotopyOrbitInclusion_natural _ _ _ (uB_adams p E eP eS e₁ eE e₃))

theorem barOrbitIncl_eval :
    homotopyOrbitInclusion (barAdams p E eP eS e₁ eE e₃ X hRF hAdams) ≫
        Ho.map (derivedFunctor.map (barPairHom p E eP eS e₁ eE e₃ X hRF hAdams)) =
      Ho.map (GammaSpace.nablaMap (rfZeroRigidBarGammaEval (arithmeticFractureBGL p E eP eS e₁ eE e₃) X hRF)) ≫
        homotopyOrbitInclusion (nablaAdams (singAdams p E eP eS e₁ eE e₃)) :=
  homotopyOrbitInclusion_natural _ _ _ _

theorem homotopyOrbitInclusionOfIso_jOrbitIso {S : Spectrum.{1}}
    (e : Ho.obj (((GammaSpace.nabla (GradedGamma.E
      (StableAdams.ArithmeticFractureSquare.ClassicalAdams.RankOneFractureZero.base p E eP eS eE e₁ e₃)) : Stable.{1})) : Spectrum.{1}) ≅
      Ho.obj S) :
    homotopyOrbitInclusionOfIso (segalAdams p E eP eS e₁ eE e₃) e ≫ (jOrbitIso p E eP eS e₁ eE e₃ X hRF hAdams).hom ≫
        Ho.map (derivedFunctor.map (barPairHom p E eP eS e₁ eE e₃ X hRF hAdams)) =
      e.inv ≫ Ho.map (GammaSpace.nablaMap (uB (Constr.RF.obj (arithmeticFractureBGL p E eP eS e₁ eE e₃)).X.zeroGamma)) ≫
        homotopyOrbitInclusion (nablaAdams (singAdams p E eP eS e₁ eE e₃)) :=
  (Category.assoc _ _ _).trans (congrArg (e.inv ≫ ·) (homotopyOrbitInclusion_jOrbitIso p E eP eS e₁ eE e₃ X hRF hAdams))

end StableAdams.PLocalStableAdamsConjecture
