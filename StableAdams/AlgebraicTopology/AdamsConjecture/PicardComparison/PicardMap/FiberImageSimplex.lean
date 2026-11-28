module

public import StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.PicardMap.Basic
public import StableAdams.AlgebraicTopology.Quasicategory.SymmetricMonoidal.Localization.PresentationMap
public import StableAdams.AlgebraicTopology.Quasicategory.RelativeNerve.FiberOverTriangle
public import StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.EvenDegree.StableLegs
public import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Localized fibre images of constant-tag simplices of every dimension

`n`-simplex versions of `spectrumOverTagOfLax_top`, `fiberSimp_of_constant_top` and
`nativeMaylocalizedFiber_image`, which are stated for 1-simplices only.
-/

open CategoryTheory Limits Simplicial Opposite Topology
open StableAdams.GammaSpaceHomotopyTheory StableAdams.SectionedFibrationClassification StableAdams.SectionedFibrationClassification.RelNerve StableAdams.PicardGammaSpace StableAdams.SectionedFibrationClassification.CBar
open StableAdams.ConnectiveComplexKTheory.GammaSpaceRigidSections
open StableAdams.SectionedFibrationClassification.SymStab StableAdams.ConnectiveComplexKTheory.SymStab StableAdams.SectionedFibrationClassification.BFGamma
open StableAdams.SymmetricMonoidalLocalization.CentralMonoidal StableAdams.SymmetricMonoidalLocalization.DerivedSymmetric

noncomputable section

namespace StableAdams.EvenPicardSpectrum.MayRectification

private abbrev CofDiagram := pushCat.{0, 1} CofSp
private abbrev localize (p : ℕ) := ellNat (WCW (WJp p)) (WCW_iso _) (WCW_tensor _)
private abbrev Y (p : ℕ) := specY (WJp p)

/-- `spectrumOverTagOfLax_top` in every simplicial degree. -/
theorem spectrumOverTagOfLax_top_simplex {A : Type 1} [SmallCategory A]
    (T : A ⥤ CoCart.FinS.{1}) (p : ℕ) (L : LaxCone (T ⋙ CofDiagram)) {n : ℕ}
    (c : ComposableArrows A n) :
    topv ((spectrumOverTagOfLax T p L).app (op ⦋n⦌) c) =
      ((localize p).app (T.obj (c.obj (Fin.last n)))).app (op ⦋n⦌) (topv (laxSimp L c)) := by
  let z := relNerveAlongSimp T (NF CofDiagram) (laxSimp L c)
  change topv (mapY (localize p) z) = _
  exact topv_mapY (localize p) z

/-- `fiberSimp_of_constant_top` in every simplicial degree. -/
theorem fiberSimp_of_constant_top_simplex {B : Type 1} [SmallCategory B] {Y : B ⥤ SSet.{1}}
    (b : B) {n : ℕ} (s : Simp Y n) (x : (Y.obj b).obj (op ⦋n⦌))
    (hb : s.b = (Functor.const _).obj b) (hx : HEq (topv s) x) :
    s = fiberSimp Y b x := by
  let E := ((CategoryTheory.evaluation SimplexCategoryᵒᵖ (Type 1)).obj (op ⦋n⦌))
  have hPB := (fiber_isPullback (Y := Y) b).map E
  let z₀ : (Δ[0] : SSet.{1}).obj (op ⦋n⦌) := SSet.stdSimplex.objEquiv.symm
    (SimplexCategory.const ⦋n⦌ ⦋0⦌ 0)
  obtain ⟨z, hz, _⟩ := Limits.Types.exists_of_isPullback hPB s z₀ hb
  change fiberSimp Y b z = s at hz
  have he : z = x := eq_of_heq ((heq_of_eq (topv_fiberSimp' z).symm).trans ((topv_heq hz).trans hx))
  exact hz.symm.trans (congrArg (fiberSimp Y b) he)

section native

variable (X : PtSSet.{1})
  [∀ U : SimplexCategoryᵒᵖ, Small.{0} ((PtSSet.toSSet.obj X).obj U)]

/-- `nativeMaylocalizedFiber_image` in every simplicial degree, over an arbitrary tag `b`. -/
theorem nativeMaylocalizedFiber_image_simplex_at (p : ℕ) (h : MayOperatorBarGrothLaws X) {n : ℕ}
    (b : CoCart.FinS.{1})
    (c : ComposableArrows (simplexCategoryOf (mayOperatorBar X)) n)
    (hb : c ⋙ firstTag (mayOperatorBarTag X) = (Functor.const _).obj b)
    (x : ((specY (WJp p)).obj b).obj (op ⦋n⦌))
    (htop : HEq (topv ((mayOperatorBarSpectrumOverBase X p h).left.app (op ⦋n⦌) c)) x) :
    (mayOperatorBarSpectrumOverBase X p h).left.app (op ⦋n⦌) c =
      (fiberIncl (specY (WJp p)) b).app (op ⦋n⦌) x :=
  fiberSimp_of_constant_top_simplex b
    ((mayOperatorBarSpectrumOverBase X p h).left.app (op ⦋n⦌) c) x hb htop

theorem nativeMaylocalizedFiber_image_simplex (p : ℕ) (h : MayOperatorBarGrothLaws X) {n : ℕ}
    (c : ComposableArrows (simplexCategoryOf (mayOperatorBar X)) n)
    (hb : c ⋙ firstTag (mayOperatorBarTag X) = (Functor.const _).obj (CoCart.pt 1))
    (x : ((specY (WJp p)).obj (CoCart.pt 1)).obj (op ⦋n⦌))
    (htop : HEq (topv ((mayOperatorBarSpectrumOverBase X p h).left.app (op ⦋n⦌) c)) x) :
    (mayOperatorBarSpectrumOverBase X p h).left.app (op ⦋n⦌) c =
      (fiberIncl (specY (WJp p)) (CoCart.pt 1)).app (op ⦋n⦌) x :=
  nativeMaylocalizedFiber_image_simplex_at X p h (CoCart.pt 1) c hb x htop

/-- The top of the localized image of a chain is the localization of the top of its lax
simplex (the `n`-ary form of the first step of `mayF4LocalizedTop_terminal`). -/
theorem mayOperatorBarSpectrumOverBase_top_simplex (p : ℕ) (h : MayOperatorBarGrothLaws X) {n : ℕ}
    (c : ComposableArrows (simplexCategoryOf (mayOperatorBar X)) n) :
    topv ((mayOperatorBarSpectrumOverBase X p h).left.app (op ⦋n⦌) c) =
      ((localize p).app ((firstTag (mayOperatorBarTag X)).obj (c.obj (Fin.last n)))).app (op ⦋n⦌)
        (topv (laxSimp (mayOperatorBarLaxCone X h) c)) :=
  spectrumOverTagOfLax_top_simplex _ p _ c

end native

section original

variable (p : ℕ) [Fact p.Prime]

private abbrev one := FinPt.of 1
private abbrev unary := evalU (FinPt.of 1)
private abbrev Xp (p : ℕ) [Fact p.Prime] := singularLocalTwoSphere p
private abbrev laws (p : ℕ) [Fact p.Prime] := originalMayStrictLaws p

end original

end StableAdams.EvenPicardSpectrum.MayRectification
