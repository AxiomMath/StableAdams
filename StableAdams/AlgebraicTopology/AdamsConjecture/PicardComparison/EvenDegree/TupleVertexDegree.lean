module

public import StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.PicardMap.PicardCoreFactorization
public import StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.EvenDegree.TupleTensorDegree
import StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.PicardMap.VertexInvertible
import StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.EvenDegree.ComponentDegree
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory Simplicial Opposite SSet
open StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.PtSSet StableAdams.SectionedFibrationClassification StableAdams.SectionedFibrationClassification.RelNerve StableAdams.SectionedFibrationClassification.CBar
open StableAdams.PicardGammaSpace StableAdams.AlgebraicPermutativeCategories.PicardCore StableAdams.ConnectiveComplexKTheory.SymStab
open StableAdams.SymmetricMonoidalLocalization.DerivedSymmetric StableAdams.SymmetricMonoidalLocalization.CentralMonoidal

noncomputable section

namespace StableAdams.EvenPicardSpectrum.MayRectification

private abbrev X (p : ℕ) [Fact p.Prime] := singularLocalTwoSphere p
private abbrev PicProjection (p : ℕ) := InvertiblePresentation.projection (pres p) (pres_monoidal p)

private theorem nativeMayTupleVertex_read (p : ℕ) [Fact p.Prime]
    (h : MayOperatorBarGrothLaws (X p))
    (b : simplexCategoryOf (mayOperatorBar (X p))) :
    let Z := mayOperatorBarGrothObj (X p) b
    (mayOperatorBarSpectrumOverBase (X p) p h).left.app (op ⦋0⦌) (ComposableArrows.mk₀ b) =
      (fiberIncl (specY (WJp p)) Z.base).app (op ⦋0⦌)
        (((ellNat (WCW (WJp p)) (WCW_iso _) (WCW_tensor _)).app Z.base).app (op ⦋0⦌)
          (ComposableArrows.mk₀ Z.fiber)) := by
  let G := mayOperatorBarGrothFunctor (X p) h
  let T := firstTag (mayOperatorBarTag (X p))
  have aux (T' : simplexCategoryOf (mayOperatorBar (X p)) ⥤ CoCart.FinS.{1})
      (he : G ⋙ Grothendieck.forget (pushCat CofSp) = T') :
      let L := (he ▸ laxConeOfGrothFunctor G : LaxCone (T' ⋙ pushCat CofSp))
      let Z := mayOperatorBarGrothObj (X p) b
      (spectrumOverTagOfLax T' p L).app (op ⦋0⦌) (ComposableArrows.mk₀ b) =
        (fiberIncl (specY (WJp p)) Z.base).app (op ⦋0⦌)
          (((ellNat (WCW (WJp p)) (WCW_iso _) (WCW_tensor _)).app Z.base).app (op ⦋0⦌)
            (ComposableArrows.mk₀ Z.fiber)) := by
    subst T'
    exact spectrumOverTag_vertex_read _ p _ b
  exact aux T (mayOperatorBarGrothFunctor_base (X p) h)

theorem nativeMayRetainedTuple_componentDegree (p : ℕ) [Fact p.Prime]
    (h : MayOperatorBarGrothLaws (X p)) {q : ℕ}
    (s : (mayOperatorBar (X p)) _⦋q⦌)
    (z : InvertibleComponents.vertex (PicProjection p) (nativeTupleArity (X p) (q := q) s))
    (hz : z.val = (sphereMayOperatorBarPicardOver p h).left.app (op ⦋0⦌)
      (ComposableArrows.mk₀ (mayOperatorBarSimplex (X p) (q := q) s)))
    (f : FinPt.of (nativeTupleArity (X p) (q := q) s) ⟶ FinPt.of 1) :
    let A := mayOperatorBarTuple (X p) (q := q) s
    let l := fibL (fun i ↦ (InvertibleComponents.baseMap.{1} f).down.1 (A.π i)) (0 : Fin 1).succ
    componentDegree p (PicardSpectrum.parametrizedComponents (pres p) (pres_monoidal p)
      (InvertibleComponents.act (PicProjection p) (InvertiblePresentation.properties (pres p) (pres_monoidal p)).1
        f (π₀.mk z))) =
      ULift.up (Multiplicative.ofAdd
        (2 * ((l.map (nativeTupleRank (X p) (q := q) s)).sum : ℤ))) := by
  let F := sphereMayOperatorBarPicardOver p h
  let b := mayOperatorBarSimplex (X p) (q := q) s
  let A := mayOperatorBarTuple (X p) (q := q) s
  let i := InvertiblePresentation.inclusion (pres p) (pres_monoidal p)
  have e : F.left ≫ i = (mayOperatorBarSpectrumOverBase (X p) p h).left :=
    sphereMayOperatorBarPicardOver_inclusion p h
  have hi : i.app (op ⦋0⦌) (F.left.app (op ⦋0⦌) (ComposableArrows.mk₀ b)) =
      (mayOperatorBarSpectrumOverBase (X p) p h).left.app (op ⦋0⦌) (ComposableArrows.mk₀ b) :=
    congrArg (fun k : nerve (simplexCategoryOf (mayOperatorBar (X p))) ⟶ RN (specY (WJp p)) ↦
      k.app (op ⦋0⦌) (ComposableArrows.mk₀ b)) e
  apply retainedNativeTuple_componentDegree p (q := q) s z _ f
  exact (congrArg (i.app (op ⦋0⦌)) hz).trans
    (hi.trans ((nativeMayTupleVertex_read p h b).trans ((fv_val _ (lvn p _ A)).symm)))

def nativeMayRetainedTupleVertex (p : ℕ) [Fact p.Prime]
    (h : MayOperatorBarGrothLaws (X p)) {q : ℕ} (s : (mayOperatorBar (X p)) _⦋q⦌) :
    InvertibleComponents.vertex (PicProjection p) (nativeTupleArity (X p) (q := q) s) := by
  let b := mayOperatorBarSimplex (X p) (q := q) s
  let F := sphereMayOperatorBarPicardOver p h
  let u := ComposableArrows.mk₀ b
  refine ⟨F.left.app (op ⦋0⦌) u, ⟨SSet.stdSimplex.objEquiv.symm (𝟙 ⦋0⦌), ?_⟩⟩
  have e : F.left ≫ PicProjection p = mayOperatorBarFirstProjection (X p) := Over.w F
  have he : (PicProjection p).app (op ⦋0⦌) (F.left.app (op ⦋0⦌) u) =
      (mayOperatorBarFirstProjection (X p)).app (op ⦋0⦌) u :=
    congrArg (fun k : nerve (simplexCategoryOf (mayOperatorBar (X p))) ⟶ CoCart.NFin.{1} ↦
      k.app (op ⦋0⦌) u) e
  have hu : (mayOperatorBarFirstProjection (X p)).app (op ⦋0⦌) u =
      ComposableArrows.mk₀ ((firstTag (mayOperatorBarTag (X p))).obj b) :=
    ComposableArrows.ext₀ rfl
  have hb : (firstTag (mayOperatorBarTag (X p))).obj b = CoCart.pt (nativeTupleArity (X p) (q := q) s) :=
    mayOperatorBarTag_at_first (X p) (q := q) s
  exact (he.trans (hu.trans (congrArg ComposableArrows.mk₀ hb))).symm

theorem nativeMayRetainedTupleVertex_degree (p : ℕ) [Fact p.Prime]
    (h : MayOperatorBarGrothLaws (X p)) {q : ℕ} (s : (mayOperatorBar (X p)) _⦋q⦌)
    (f : FinPt.of (nativeTupleArity (X p) (q := q) s) ⟶ FinPt.of 1) :
    let A := mayOperatorBarTuple (X p) (q := q) s
    let l := fibL (fun i ↦ (InvertibleComponents.baseMap.{1} f).down.1 (A.π i)) (0 : Fin 1).succ
    componentDegree p (PicardSpectrum.parametrizedComponents (pres p) (pres_monoidal p)
      (InvertibleComponents.act (PicProjection p) (InvertiblePresentation.properties (pres p) (pres_monoidal p)).1
        f (π₀.mk (nativeMayRetainedTupleVertex p h (q := q) s)))) =
      ULift.up (Multiplicative.ofAdd (2 * ((l.map (nativeTupleRank (X p) (q := q) s)).sum : ℤ))) :=
  nativeMayRetainedTuple_componentDegree p h (q := q) s _ rfl f

end StableAdams.EvenPicardSpectrum.MayRectification
