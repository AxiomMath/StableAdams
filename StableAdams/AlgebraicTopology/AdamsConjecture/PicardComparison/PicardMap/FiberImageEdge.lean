module

public import StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.PicardMap.Basic
public import Mathlib.Tactic.TypeStar
public import StableAdams.AlgebraicTopology.Quasicategory.RelativeNerve.FiberOverTriangle
public import StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.OperatorFunctor.BaseProjection
public import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory Limits Simplicial Opposite Topology
open StableAdams.GammaSpaceHomotopyTheory StableAdams.SectionedFibrationClassification StableAdams.SectionedFibrationClassification.RelNerve
open StableAdams.ConnectiveComplexKTheory.GammaSpaceRigidSections
open StableAdams.SectionedFibrationClassification.SymStab StableAdams.ConnectiveComplexKTheory.SymStab
open StableAdams.SymmetricMonoidalLocalization.CentralMonoidal StableAdams.SymmetricMonoidalLocalization.DerivedSymmetric

noncomputable section

namespace StableAdams.EvenPicardSpectrum.MayRectification

private abbrev d₁ := op ⦋1⦌

private abbrev localize (p : ℕ) := ellNat (WCW (WJp p)) (WCW_iso _) (WCW_tensor _)

theorem fiberSimp_of_constant_top {B : Type 1} [SmallCategory B] {Y : B ⥤ SSet.{1}}
    (b : B) (s : Simp Y 1) (x : (Y.obj b) _⦋1⦌)
    (hb : s.b = (Functor.const _).obj b) (hx : HEq (topv s) x) :
    s = fiberSimp Y b x := by
  let E := ((CategoryTheory.evaluation SimplexCategoryᵒᵖ (Type 1)).obj d₁)
  have hPB := (fiber_isPullback (Y := Y) b).map E
  let z₀ : (Δ[0] : SSet.{1}) _⦋1⦌ := SSet.stdSimplex.objEquiv.symm
    (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0)
  obtain ⟨z, hz, _⟩ := Limits.Types.exists_of_isPullback hPB s z₀ hb
  change fiberSimp Y b z = s at hz
  have he : z = x := eq_of_heq ((heq_of_eq (topv_fiberSimp' z).symm).trans ((topv_heq hz).trans hx))
  exact hz.symm.trans (congrArg (fiberSimp Y b) he)

private theorem constChain_of_arrow {B : Type*} [Category B] {s t : B} (f : s ⟶ t)
    (h : Arrow.mk f = Arrow.mk (𝟙 t)) :
    ComposableArrows.mk₁ f = (Functor.const _).obj t := by
  obtain ⟨hs, ht, hf⟩ := (Arrow.mk_eq_mk_iff _ _).mp h
  refine ComposableArrows.ext₁ hs ht ?_
  change _ = eqToHom hs ≫ 𝟙 t ≫ eqToHom ht.symm
  exact hf

variable (X : PtSSet.{1})
  [∀ U : SimplexCategoryᵒᵖ, Small.{0} ((PtSSet.toSSet.obj X).obj U)]

theorem nativeMaylocalizedFiber_image (p : ℕ) (h : MayOperatorBarGrothLaws X)
    {s t : simplexCategoryOf (mayOperatorBar X)} (f : s ⟶ t)
    (hb : Arrow.mk (mayOperatorBarGrothArrow X f).base =
      Arrow.mk (𝟙 (mayOperatorBarGrothObj X t).base))
    (htop : HEq (topv ((mayOperatorBarSpectrumOverBase X p h).left.app d₁ (ComposableArrows.mk₁ f)))
      (((localize p).app (mayOperatorBarGrothObj X t).base).app d₁
        (ComposableArrows.mk₁ (mayOperatorBarGrothArrow X f).fiber))) :
    let b := (mayOperatorBarGrothObj X t).base
    (mayOperatorBarSpectrumOverBase X p h).left.app d₁ (ComposableArrows.mk₁ f) =
      (fiberIncl (specY (WJp p)) b).app d₁
        (((localize p).app b).app d₁ (ComposableArrows.mk₁ (mayOperatorBarGrothArrow X f).fiber)) := by
  intro b
  let T := firstTag (mayOperatorBarTag X)
  let c := ComposableArrows.mk₁ f
  let k : Simp (specY (WJp p)) 1 := (mayOperatorBarSpectrumOverBase X p h).left.app d₁ c
  let v := (((localize p).app b).app d₁ (ComposableArrows.mk₁ (mayOperatorBarGrothArrow X f).fiber))
  have ht : T.obj t = b := (mayOperatorBarGrothObj_base X t).symm
  have hmap : k.b = ComposableArrows.mk₁ (T.map f) := by
    change c ⋙ T = _
    exact ComposableArrows.ext₁ rfl rfl  (by simp only [eqToHom_refl, Category.id_comp, Category.comp_id]; rfl)
  have hc : k.b = (Functor.const _).obj b := by
    have hf := (mayOperatorBarGrothArrow_base X f).symm.trans hb
    have hi : Arrow.mk (𝟙 b) = Arrow.mk (𝟙 (T.obj t)) :=
      congrArg (fun e ↦ Arrow.mk (𝟙 e)) ht.symm
    exact hmap.trans ((constChain_of_arrow _ (hf.trans hi)).trans (congrArg (Functor.const _).obj ht))
  exact fiberSimp_of_constant_top b k v hc htop

end StableAdams.EvenPicardSpectrum.MayRectification
