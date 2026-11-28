module

public import StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.EvenDegree.PicardCoreVertex
public import StableAdams.AlgebraicTopology.GammaSpace.RigidSection.Presentation.Reconstruction
public import StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.OperatorFunctor.BaseProjection
public import StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.PicardMap.VertexInvertible
public import StableAdams.Tactic.Extensions

@[expose] public section

noncomputable section

namespace StableAdams.PLocalStableAdamsConjecture

section Slot

open CategoryTheory MonoidalCategory Simplicial Topology
open StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.PtSSet StableAdams.ConnectiveComplexKTheory.ContData
open StableAdams.SectionedFibrationClassification StableAdams.SectionedFibrationClassification.SymStab StableAdams.ConnectiveComplexKTheory.SymStab
open StableAdams.AlgebraicPermutativeCategories.PicardCore StableAdams.PLocalPicardGroup.InvertibleSpectra
open StableAdams.SectionedFibrationClassification.CBar
open StableAdams.SymmetricMonoidalLocalization.DerivedSymmetric StableAdams.SymmetricMonoidalLocalization.CentralMonoidal
open StableAdams.EvenPicardSpectrum StableAdams.EvenPicardSpectrum.MayRectification

theorem powerSlotSpectrum_zero (X : PtSSet.{1})
    [∀ U : SimplexCategoryᵒᵖ, Small.{0} ((PtSSet.toSSet.obj X).obj U)] (q : ℕ) :
    powerSlotSpectrum X q 0 = 𝟙_ CofSp := rfl

theorem mayOperatorBarTuple_X_of_grade_zero (X : PtSSet.{1})
    [∀ U : SimplexCategoryᵒᵖ, Small.{0} ((PtSSet.toSSet.obj X).obj U)] {q : ℕ}
    (s : (mayOperatorBar X) _⦋q⦌) (i : Fin (ULift.down (mayOperatorBarFirstTag X s)).n)
    (hi : (mayOperatorBarGrade X s).1 i.succ = 0) :
    (mayOperatorBarTuple X s).X i = 𝟙_ CofSp :=
  (congrArg (powerSlotSpectrum X q) hi).trans (powerSlotSpectrum_zero X q)

end Slot

section Retained

open CategoryTheory MonoidalCategory Simplicial Opposite SSet
open StableAdams.GammaSpaceHomotopyTheory StableAdams.SectionedFibrationClassification StableAdams.SectionedFibrationClassification.QCat StableAdams.PicardGammaSpace StableAdams.SectionedFibrationClassification.CBar
open StableAdams.SectionedFibrationClassification.SymStab StableAdams.ConnectiveComplexKTheory.SymStab
open StableAdams.AlgebraicPermutativeCategories.CoefProduct.CofBdry StableAdams.ArithmeticFractureSquare.ArithmeticFracture
open StableAdams.GammaSpaceHomotopyTheory.PtSSet StableAdams.ConnectiveComplexKTheory.ContData
open StableAdams.AlgebraicPermutativeCategories.PicardCore StableAdams.PLocalPicardGroup.InvertibleSpectra
open StableAdams.SymmetricMonoidalLocalization.DerivedSymmetric StableAdams.SymmetricMonoidalLocalization.CentralMonoidal
open StableAdams.EvenPicardSpectrum.MayRectification

private abbrev Qr (p : ℕ) := InvertiblePresentation.coreProjection (pres p)
private abbrev hQr (p : ℕ) := InvertiblePresentation.core_left (pres p) (pres_monoidal p)
private abbrev hmQr (p : ℕ) := InvertiblePresentation.core_monoidal (pres p) (pres_monoidal p)

theorem retainedPicard_picGamma (p : ℕ) [Fact p.Prime]
    (z : InvertibleComponents.vertex (PicardSpectrum.coreProjection (pres p) (pres_monoidal p)) 1)
    (A : CofSp) (hA : IsPicSpectrum p A)
    (h : InvertibleGroupLike.inclusionHom (Qr p) (hQr p) (hmQr p) (π₀.mk z) = cls p A) :
    PicardSpectrum.parametrizedComponents (pres p) (pres_monoidal p) (π₀.mk z) =
      picGammaEquiv p (picMk p ⟨A, hA⟩) := by
  let a := picMk p ⟨A, hA⟩
  have he : picPresEquiv p a = π₀.mk z := by
    apply (presUnitsEquiv p).injective
    change (presUnitsEquiv p) ((presUnitsEquiv p).symm (picUnitsEquiv p a)) =
      (presUnitsEquiv p) (π₀.mk z)
    rw [MulEquiv.apply_symm_apply]
    apply Units.ext
    change (toUnits p a : CompMon p) = (InvertibleGroupLike.unitsEquiv (Qr p) (hQr p) (hmQr p) _).val
    exact (toUnits_mk p ⟨A, hA⟩).trans
      (((InvertibleGroupLike.unitsEquiv_val (Qr p) (hQr p) (hmQr p) (π₀.mk z)).trans h).symm)
  have hg : picGammaEquiv p a =
      PicardSpectrum.parametrizedComponents (pres p) (pres_monoidal p) (π₀.mk z) :=
    congrArg (PicardSpectrum.parametrizedComponents (pres p) (pres_monoidal p)) he
  exact hg.symm

theorem retainedPicard_singleton_picGamma (p : ℕ) [Fact p.Prime]
    (z : InvertibleComponents.vertex (PicardSpectrum.coreProjection (pres p) (pres_monoidal p)) 1)
    (A : CofSp) (hA : IsPicSpectrum p A)
    (hz : (InvertiblePresentation.inclusion (pres p) (pres_monoidal p)).app (op ⦋0⦌) z.val =
      (vtx p ((sing1 (C := CofSp)).obj A)).val) :
    PicardSpectrum.parametrizedComponents (pres p) (pres_monoidal p) (π₀.mk z) =
      picGammaEquiv p (picMk p ⟨A, hA⟩) := by
  apply retainedPicard_picGamma p z A hA
  let f := InvertibleGroupLike.inclusion (Qr p) (hQr p) (hmQr p)
  let hf := InvertibleGroupLike.inclusion_over (Qr p) (hQr p) (hmQr p)
  let i := (InvertibleMaps.fibreMap (Qr p) (PicardSpectrum.coreProjection (pres p) (pres_monoidal p))
    f hf 1).app (op ⦋0⦌) z
  change π₀.mk i = cls p A
  have hx : i = coreV (pres p) (pres_monoidal p) 1 (vtx p ((sing1 (C := CofSp)).obj A)) := by
    apply Subtype.ext
    apply Subtype.ext
    exact hz
  exact congrArg SSet.π₀.mk hx

end Retained

section VertexReadout

open CategoryTheory Simplicial Opposite MonoidalCategory SSet
open StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.PtSSet StableAdams.SectionedFibrationClassification StableAdams.SectionedFibrationClassification.RelNerve
open StableAdams.PicardGammaSpace StableAdams.AlgebraicPermutativeCategories.PicardCore StableAdams.ConnectiveComplexKTheory.SymStab
open StableAdams.SymmetricMonoidalLocalization.DerivedSymmetric StableAdams.SymmetricMonoidalLocalization.CentralMonoidal
open StableAdams.EvenPicardSpectrum.MayRectification

theorem fiberVertex_congr (p : ℕ) {c c' : CoCart.FinS.{1}} (hc : c = c')
    {A : (pushCat.{0, 1} CofSp).obj c} {A' : (pushCat.{0, 1} CofSp).obj c'} (hA : HEq A A') :
    (fiberIncl (specY (WJp p)) c).app (op ⦋0⦌)
        (((ellNat (WCW (WJp p)) (WCW_iso _) (WCW_tensor _)).app c).app (op ⦋0⦌)
          (ComposableArrows.mk₀ A)) =
      (fiberIncl (specY (WJp p)) c').app (op ⦋0⦌)
        (((ellNat (WCW (WJp p)) (WCW_iso _) (WCW_tensor _)).app c').app (op ⦋0⦌)
          (ComposableArrows.mk₀ A')) := by
  subst hc
  cases hA
  rfl

variable (X : PtSSet.{1})
  [∀ U : SimplexCategoryᵒᵖ, Small.{0} ((PtSSet.toSSet.obj X).obj U)]

theorem mayOperatorBarSpectrumOverBase_vertex (p : ℕ) (h : MayOperatorBarGrothLaws X)
    (b : simplexCategoryOf (mayOperatorBar X)) :
    let Z := mayOperatorBarGrothObj X b
    (mayOperatorBarSpectrumOverBase X p h).left.app (op ⦋0⦌) (ComposableArrows.mk₀ b) =
      (fiberIncl (specY (WJp p)) Z.base).app (op ⦋0⦌)
        (((ellNat (WCW (WJp p)) (WCW_iso _) (WCW_tensor _)).app Z.base).app (op ⦋0⦌)
          (ComposableArrows.mk₀ Z.fiber)) := by
  intro Z
  let G := mayOperatorBarGrothFunctor X h
  let T := firstTag (mayOperatorBarTag X)
  have hT : G ⋙ Grothendieck.forget (pushCat CofSp) = T := mayOperatorBarGrothFunctor_base X h
  have aux (T' : simplexCategoryOf (mayOperatorBar X) ⥤ CoCart.FinS.{1})
      (he : G ⋙ Grothendieck.forget (pushCat CofSp) = T') :
      HEq ((he ▸ laxConeOfGrothFunctor G : LaxCone (T' ⋙ pushCat CofSp)).A b) (G.obj b).fiber := by
    subst T'
    exact HEq.rfl
  refine (spectrumOverTag_vertex_read T p (mayOperatorBarLaxCone X h) b).trans ?_
  exact fiberVertex_congr p (mayOperatorBarGrothObj_base X b).symm (aux T hT)

end VertexReadout

section UnitVertex

universe u

open CategoryTheory MonoidalCategory Simplicial Opposite
open StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.PtSSet StableAdams.SectionedFibrationClassification StableAdams.SectionedFibrationClassification.CBar StableAdams.SectionedFibrationClassification.RelNerve
open StableAdams.PicardGammaSpace StableAdams.AlgebraicPermutativeCategories.PicardCore StableAdams.PLocalPicardGroup.InvertibleSpectra
open StableAdams.ConnectiveComplexKTheory.SymStab StableAdams.ConnectiveComplexKTheory.MayGamma StableAdams.ConnectiveComplexKTheory.ContData
open StableAdams.SymmetricMonoidalLocalization.DerivedSymmetric StableAdams.SymmetricMonoidalLocalization.CentralMonoidal
open StableAdams.EvenPicardSpectrum StableAdams.EvenPicardSpectrum.MayRectification

theorem gradedGamma_grade_point (G : StableAdams.ConnectiveComplexKTheory.GammaSpaceRigidSections.GradedGamma.{u}) (n : ℕ)
    (K : SimplexCategoryᵒᵖ) :
    G.grade n K ((G.E.obj.obj (FinPt.of n)).obj K).point =
      (MonoidGamma.ptVec ℕ (FinPt.of n)).point := by
  rw [← G.E.act_point (FinPt.fromZero (FinPt.of n)) K, G.grade_act]
  have h0 : G.grade 0 K ((G.E.obj.obj (FinPt.of 0)).obj K).point =
      (MonoidGamma.ptVec ℕ (FinPt.of 0)).point :=
    Subsingleton.elim _ _
  rw [h0]
  exact ((MonoidGamma.pointedFunctor ℕ).map (FinPt.fromZero (FinPt.of n))).map_point

variable (X : PtSSet.{1})
  [∀ U : SimplexCategoryᵒᵖ, Small.{0} ((PtSSet.toSSet.obj X).obj U)]

/-- The formal one-point slot: the basepoint of `E(1)` in simplicial degree 0. -/
def mayOperatorBarUnitElement :
    OpRec.El (OpRec.ofFunctor (rectifiedTotalDiagram (inversePairLabelMay X))) 0 :=
  CategoryTheory.Functor.elementsMk _ (CoCart.pt 1)
    (((inversePairLabelMay X).obj.obj (PicardOverBase.base.obj (CoCart.pt.{1} 1))).obj (op ⦋0⦌)).point

def mayOperatorBarUnit : (mayOperatorBar X) _⦋0⦌ :=
  ComposableArrows.mk₀ (mayOperatorBarUnitElement X)

theorem mayOperatorBarUnit_first : mayOperatorBarFirstVertex X (mayOperatorBarUnit X) = mayOperatorBarUnitElement X :=
  rfl

theorem mayOperatorBarUnit_tag :
    (firstTag (mayOperatorBarTag X)).obj (mayOperatorBarSimplex X (mayOperatorBarUnit X)) = CoCart.pt 1 :=
  mayOperatorBarTag_at_first X (mayOperatorBarUnit X)

theorem mayOperatorBarUnit_grade :
    mayOperatorBarGrade X (mayOperatorBarUnit X) = (MonoidGamma.ptVec ℕ (FinPt.of 1)).point :=
  gradedGamma_grade_point (mayGradedE (selfEqDiscreteFixedSmash X)) 1 (op ⦋0⦌)

theorem mayOperatorBarUnit_tuple
    (i : Fin (ULift.down (mayOperatorBarFirstTag X (mayOperatorBarUnit X))).n) :
    (mayOperatorBarTuple X (mayOperatorBarUnit X)).X i = 𝟙_ CofSp :=
  mayOperatorBarTuple_X_of_grade_zero X (mayOperatorBarUnit X) i
    ((congrArg (fun v ↦ v.1 i.succ) (mayOperatorBarUnit_grade X)).trans rfl)

theorem nativeMayUnitGrothObj :
    mayOperatorBarGrothObj X (mayOperatorBarSimplex X (mayOperatorBarUnit X)) =
      ⟨CoCart.pt 1, (sing1 (C := CofSp)).obj (𝟙_ CofSp)⟩ := by
  change (⟨CoCart.pt 1, mayOperatorBarTuple X (mayOperatorBarUnit X)⟩ : labelledSpectrumTotal) =
    ⟨CoCart.pt 1, (sing1 (C := CofSp)).obj (𝟙_ CofSp)⟩
  have hfun : (fun i : Fin 1 ↦ (mayOperatorBarTuple X (mayOperatorBarUnit X)).X i) =
      fun _ ↦ 𝟙_ CofSp :=
    funext fun i ↦ mayOperatorBarUnit_tuple X i
  exact congrArg (fun F : Fin 1 → CofSp ↦ (⟨CoCart.pt 1, ⟨1, Fin.succ, F⟩⟩ : labelledSpectrumTotal)) hfun

theorem nativeMayUnitVertex_ambient (p : ℕ) [Fact p.Prime]
    (h : MayOperatorBarGrothLaws (singularLocalTwoSphere p)) :
    (InvertiblePresentation.inclusion (pres p) (pres_monoidal p)).app (op ⦋0⦌)
        (sphereMayOperatorBarPicardVertex p h
          (mayOperatorBarSimplex (singularLocalTwoSphere p) (mayOperatorBarUnit (singularLocalTwoSphere p)))
          (mayOperatorBarUnit_tag (singularLocalTwoSphere p))).val =
      (vtx p ((sing1 (C := CofSp)).obj (𝟙_ CofSp))).val := by
  rw [sphereMayOperatorBarPicardVertex_ambient]
  let B := (sing1 (C := CofSp)).obj (𝟙_ CofSp)
  have H := mayOperatorBarSpectrumOverBase_vertex (singularLocalTwoSphere p) p h
    (mayOperatorBarSimplex (singularLocalTwoSphere p) (mayOperatorBarUnit (singularLocalTwoSphere p)))
  dsimp only at H
  rw [nativeMayUnitGrothObj] at H
  exact H.trans ((fv_val 1 (lvn p 1 B)).symm.trans (congrArg Subtype.val (vtx_eq_fv p B).symm))

theorem nativeMayUnitVertex_picGamma (p : ℕ) [Fact p.Prime]
    (h : MayOperatorBarGrothLaws (singularLocalTwoSphere p)) :
    PicardSpectrum.parametrizedComponents (pres p) (pres_monoidal p)
      (SSet.π₀.mk (sphereMayOperatorBarPicardVertex p h
        (mayOperatorBarSimplex (singularLocalTwoSphere p) (mayOperatorBarUnit (singularLocalTwoSphere p)))
        (mayOperatorBarUnit_tag (singularLocalTwoSphere p)))) = 1 :=
  (retainedPicard_singleton_picGamma p _ (𝟙_ CofSp) (isPic_unit p)
    (nativeMayUnitVertex_ambient p h)).trans (picGammaEquiv_one p)

end UnitVertex

end StableAdams.PLocalStableAdamsConjecture
