module

public import StableAdams.AlgebraicTopology.KTheory.Connective.Localization.RankPullback.CentralFactorization
public import StableAdams.AlgebraicTopology.AdamsConjecture.StableJHomomorphism.IntegerGammaSpaceUniverseLift
public import StableAdams.AlgebraicTopology.KTheory.Connective.Localization.GeneralLinear
import StableAdams.AlgebraicTopology.KTheory.Connective.Localization.ModelIndependence
import StableAdams.AlgebraicTopology.Spectra.Sequential.StableHomotopyGroup.StableWeakEquivalence
import StableAdams.AlgebraicTopology.SimplicialSet.Realization.UniverseLift
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory Opposite Simplicial StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.MonoidGamma
open StableAdams.ArithmeticFractureSquare.Coherent StableAdams.ArithmeticFractureSquare.ModP StableAdams.AlgebraicPermutativeCategories.RankLocal
open StableAdams.ConnectiveComplexKTheory.HZ StableAdams.ConnectiveComplexKTheory.KGeom

noncomputable section

set_option autoImplicit false

namespace StableAdams.ArithmeticFractureSquare.SpectrumUniverseLift

def circleSmashUL (X : PtSSet.{0}) :
    PtSSet.smash (ptCircle : PtSSet.{1}) (ptSSetUL.obj X) ⟶
      ptSSetUL.obj (PtSSet.smash (ptCircle : PtSSet.{0}) X) where
  app K := PointedSmash.lift
    (fun a b => ULift.up (PointedSmash.mk (ULift.up a.down) b.down))
    (fun b => congrArg ULift.up (PointedSmash.mk_point_left b.down))
    (fun a => by
      let C : Pointed.{0} := (ptCircle : PtSSet.{0}).obj K
      let c : C := ⟨a.down⟩
      change ULift.up (PointedSmash.mk c (X.obj K).point) =
        ULift.up (PointedSmash.obj C (X.obj K)).point
      have hc : PointedSmash.mk c (X.obj K).point = (PointedSmash.obj C (X.obj K)).point :=
        PointedSmash.mk_point_right (X := C) (Y := X.obj K) c
      exact congrArg ULift.up hc)
  naturality _ _ _ := PointedSmash.hom_ext fun _ _ => rfl

theorem circleSmashUL_mk (X : PtSSet.{0}) (K : SimplexCategoryᵒᵖ)
    (a : (ptCircle : PtSSet.{1}).obj K) (b : (ptSSetUL.obj X).obj K) :
    ((circleSmashUL X).app K).toFun (PointedSmash.mk a b) =
      ULift.up (PointedSmash.mk (ULift.up a.down) b.down) :=
  rfl

def spectrumULObj (E : Spectrum.{0}) : Spectrum.{1} where
  E n := ptSSetUL.obj (E.E n)
  σ n := circleSmashUL (E.E n) ≫ ptSSetUL.map (E.σ n)

def spectrumULMap {E F : Spectrum.{0}} (f : E ⟶ F) : spectrumULObj E ⟶ spectrumULObj F where
  f n := ptSSetUL.map (f.f n)
  comm n := NatTrans.ext (funext fun K => PointedSmash.hom_ext fun a b => by
    let z := PointedSmash.mk (X := (ptCircle : PtSSet.{0}).obj K) (Y := (E.E n).obj K)
      (ULift.up a.down) b.down
    have h := congrArg (fun g : PtSSet.smash (ptCircle : PtSSet.{0}) (E.E n) ⟶ F.E (n + 1) =>
      (g.app K).toFun z) (f.comm n)
    simp only [spectrumULObj, PtSSet.smashMap, NatTrans.comp_app, Pointed.Hom.comp_toFun',
      Function.comp_apply] at h ⊢
    exact congrArg ULift.up h)

def spectrumUL : Spectrum.{0} ⥤ Spectrum.{1} where
  obj := spectrumULObj
  map := spectrumULMap
  map_id E := Spectrum.hom_ext fun n => ptSSetUL.map_id (E.E n)
  map_comp f g := Spectrum.hom_ext fun n => ptSSetUL.map_comp (f.f n) (g.f n)

def gammaULMap {B C : GammaSpace.{0}} (f : B ⟶ C) : gammaUL B ⟶ gammaUL C :=
  ObjectProperty.homMk (CategoryTheory.Functor.whiskerRight f.hom ptSSetUL)

private theorem smashMap_circle_id_comp {X Y : PtSSet.{1}}
    (f : PtSSet.smash (ptCircle : PtSSet.{1}) X ⟶ Y) :
    PtSSet.smashMap (𝟙 (ptCircle : PtSSet.{1})) (𝟙 X) ≫ f = f := by
  have h : PtSSet.smashMap (𝟙 (ptCircle : PtSSet.{1})) (𝟙 X) =
      𝟙 (PtSSet.smash (ptCircle : PtSSet.{1}) X) :=
    NatTrans.ext (funext fun _ => PointedSmash.hom_ext fun _ _ => rfl)
  rw [h, Category.id_comp]

private theorem spectrumUL_nabla_struct (B : GammaSpace.{0}) (n : ℕ) :
    (spectrumULObj B.nabla).σ n = (gammaUL B).nabla.σ n :=
  NatTrans.ext (funext fun _ => PointedSmash.hom_ext fun _ _ => rfl)

private theorem nabla_struct_comm {X Y : PtSSet.{1}}
    {s t : PtSSet.smash (ptCircle : PtSSet.{1}) X ⟶ Y} (h : s = t) :
    s ≫ 𝟙 Y = PtSSet.smashMap (𝟙 (ptCircle : PtSSet.{1})) (𝟙 X) ≫ t :=
  (Category.comp_id s).trans (h.trans (smashMap_circle_id_comp t).symm)

def nablaULIso (B : GammaSpace.{0}) :
    spectrumUL.obj B.nabla ≅ (gammaUL B).nabla where
  hom :=
    { f n := 𝟙 (ptSSetUL.obj (B.nablaLevel n))
      comm n := nabla_struct_comm (X := ptSSetUL.obj (B.nablaLevel n))
        (Y := ptSSetUL.obj (B.nablaLevel (n + 1))) (spectrumUL_nabla_struct B n) }
  inv :=
    { f n := 𝟙 (ptSSetUL.obj (B.nablaLevel n))
      comm n := nabla_struct_comm (X := ptSSetUL.obj (B.nablaLevel n))
        (Y := ptSSetUL.obj (B.nablaLevel (n + 1))) (spectrumUL_nabla_struct B n).symm }
  hom_inv_id := Spectrum.hom_ext fun n => Category.id_comp _
  inv_hom_id := Spectrum.hom_ext fun n => Category.id_comp _

theorem nablaULIso_natural {B C : GammaSpace.{0}} (f : B ⟶ C) :
    spectrumUL.map (GammaSpace.nablaMap f) ≫ (nablaULIso C).hom =
      (nablaULIso B).hom ≫ GammaSpace.nablaMap (gammaULMap f) := by
  apply Spectrum.hom_ext
  intro n
  let l : ptSSetUL.obj (B.nablaLevel n) ⟶ ptSSetUL.obj (C.nablaLevel n) :=
    ptSSetUL.map (GammaSpace.nablaLevelMap f n)
  let r : ptSSetUL.obj (B.nablaLevel n) ⟶ ptSSetUL.obj (C.nablaLevel n) :=
    GammaSpace.nablaLevelMap (gammaULMap f) n
  have h : l = r := NatTrans.ext (funext fun _ => Pointed.Hom.ext (funext fun _ => rfl))
  exact (Category.comp_id l).trans (h.trans (Category.id_comp r).symm)

theorem spectrumUL_levelWeak {E F : Spectrum.{0}} (f : E ⟶ F)
    (hf : Spectrum.IsLevelWeakEquivalence f) :
    Spectrum.IsLevelWeakEquivalence (spectrumUL.map f) := by
  intro n
  change SSetW.IsWeakEquivalence (SSet.uliftFunctor.{1, 0}.map (PtSSet.toSSet.map (f.f n)))
  exact MixedVarianceBarComparison.ULiftReal.isWeakEquivalence_ulift _ (hf n)

theorem spectrumUL_unitary_stable {L : SSet.{0} ⥤ SSet.{0}}
    (hW : ∀ {F G : SSet.{0}} (f : F ⟶ G),
      SSetW.IsWeakEquivalence f → SSetW.IsWeakEquivalence (L.map f)) :
    Spectrum.IsStableWeakEquivalence (spectrumUL.map (klToBlSpec L)) :=
  RelativeCategoryHammocks.levelWeak_le_stableWeak (spectrumUL_levelWeak _ (klToBlSpec_isLevelWeak hW))

theorem spectrumUL_unitary_rank (L : SSet.{0} ⥤ SSet.{0}) :
    spectrumUL.map (klToBlSpec L) ≫ spectrumUL.map (buLocToHZ L) =
      spectrumUL.map (kuLocToHZ L) := by
  rw [← spectrumUL.map_comp, klToBlSpec_rank]

def liftedCoefficientLocalization (p : ℕ) [Fact p.Prime] :
    StableAdams.ArithmeticFractureSquare.ClassicalAdams.RankOneIntegralGamma.liftedIntegerGamma.nabla ⟶
      (gammaUL (gammaSpace (StableAdams.ArithmeticFractureSquare.PLocal.R p))).nabla :=
  GammaSpace.nablaMap (gammaULMap (gammaMonoidMap (coefP p)))

theorem liftedCoefficientLocalization_comm (p : ℕ) [Fact p.Prime] :
    spectrumUL.map (coefMap (coefP p)) ≫ (nablaULIso (gammaSpace (StableAdams.ArithmeticFractureSquare.PLocal.R p))).hom =
      (nablaULIso (gammaSpace ℤ)).hom ≫ liftedCoefficientLocalization p :=
  nablaULIso_natural (gammaMonoidMap (coefP p))

theorem spectrumUL_supplier_rank (p : ℕ) [Fact p.Prime] :
    spectrumUL.map (eSup p : kuLoc (pUFunctor p) ⟶ (kSup p : Spectrum.{0})) ≫
        spectrumUL.map (aSup p : (kSup p : Spectrum.{0}) ⟶ Hp p) =
      spectrumUL.map (kuLocToHZ (pUFunctor p)) ≫ spectrumUL.map (coefMap (coefP p)) := by
  let e : kuLoc (pUFunctor p) ⟶ (kSup p : Spectrum.{0}) := eSup p
  let a : (kSup p : Spectrum.{0}) ⟶ Hp p := aSup p
  have h : e ≫ a = kuLocToHZ (pUFunctor p) ≫ coefMap (coefP p) := eSup_aSup p
  calc
    spectrumUL.map e ≫ spectrumUL.map a = spectrumUL.map (e ≫ a) :=
      (spectrumUL.map_comp e a).symm
    _ = spectrumUL.map (kuLocToHZ (pUFunctor p) ≫ coefMap (coefP p)) :=
      congrArg (fun f : kuLoc (pUFunctor p) ⟶ Hp p => spectrumUL.map f) h
    _ = spectrumUL.map (kuLocToHZ (pUFunctor p)) ≫ spectrumUL.map (coefMap (coefP p)) :=
      spectrumUL.map_comp _ _

end StableAdams.ArithmeticFractureSquare.SpectrumUniverseLift
