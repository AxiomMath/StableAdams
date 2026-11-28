module

public import StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.EvenDegree.StableLegs
public import StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.EvenDegree.TupleTensorDegree
import StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.EvenDegree.TupleVertexDegree
import StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.EvenDegree.RankValue
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory Limits Simplicial Opposite SSet
open StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.PtSSet StableAdams.SectionedFibrationClassification StableAdams.SectionedFibrationClassification.CBar StableAdams.PicardGammaSpace
open StableAdams.SymmetricMonoidalLocalization.CentralMonoidal

noncomputable section

namespace StableAdams.EvenPicardSpectrum.MayRectification

private abbrev vertexIndex : SimplexCategoryᵒᵖ := op ⦋0⦌
private abbrev unary := FinPt.of 1
private abbrev X (p : ℕ) [Fact p.Prime] := singularLocalTwoSphere p

def nativeMayFocusedVertex (p : ℕ) [Fact p.Prime] {q : ℕ}
    (tuple : (mayOperatorBar (X p)) _⦋q⦌)
    (focus : FinPt.of (nativeTupleArity (X p) (q := q) tuple) ⟶ unary) :
    (sphereMayOperatorBarGamma p).level 1 _⦋0⦌ := by
  let R := mayOperatorBarFirstProjection (X p)
  let vertex := ComposableArrows.mk₀ (mayOperatorBarSimplex (X p) (q := q) tuple)
  exact ((GammaNormalize.quotientMap (PicardGamma.diagram R)).app unary).app vertexIndex
    (CommaRect.ofPair R vertex
      (eqToHom (mayOperatorBarTag_at_first (X p) (q := q) tuple) ≫
        InvertibleComponents.baseMap.{1} focus))

/-- At the actual focused May vertex the half-rank is the sum of the ranks
over the actual ordered nonbasepoint fibre. -/
theorem nativeMayHalfRank_retainedVertex (p : ℕ) [Fact p.Prime] {q : ℕ}
    (tuple : (mayOperatorBar (X p)) _⦋q⦌)
    (focus : FinPt.of (nativeTupleArity (X p) (q := q) tuple) ⟶ unary) :
    let A := mayOperatorBarTuple (X p) (q := q) tuple
    let fibre := fibL (fun slot ↦ (InvertibleComponents.baseMap.{1} focus).down.1 (A.π slot))
      (0 : Fin 1).succ
    GrouplikeOmegaSpectrum.hmEval RankGroup (π₀.mk
      (((sphereMayOperatorBarHalfRank p (originalMayStrictLaws p)).hom.app unary).app vertexIndex
        (nativeMayFocusedVertex p (q := q) tuple focus))) =
      ULift.up (Multiplicative.ofAdd ((fibre.map (nativeTupleRank (X p) (q := q) tuple)).sum : ℤ)) := by
  dsimp only
  let R := mayOperatorBarFirstProjection (X p)
  let P := picardCoreProjection p
  let laws := originalMayStrictLaws p
  let F := sphereMayOperatorBarPicardOver p laws
  let b := mayOperatorBarSimplex (X p) (q := q) tuple
  let vertex := ComposableArrows.mk₀ b
  let z := nativeMayRetainedTupleVertex p laws (q := q) tuple
  let useFocus := InvertibleComponents.baseMap.{1} focus
  let sourceTag := mayOperatorBarTag_at_first (X p) (q := q) tuple
  let arrow := eqToHom sourceTag ≫ useFocus
  let destTag := commaFibreVertex_base P (CoCart.pt
    (nativeTupleArity (X p) (q := q) tuple)) z
  let overTag := congrArg (fun map ↦ (map.app vertexIndex vertex).obj (Fin.last 0)) (Over.w F)
  have tags : eqToHom overTag ≫ arrow = eqToHom destTag ≫ useFocus := by
    exact (Category.assoc (eqToHom overTag) (eqToHom sourceTag) useFocus).symm.trans
      (congrArg (fun hom => hom ≫ useFocus) (eqToHom_trans overTag sourceTag))
  let c := CommaRect.ofPair R vertex arrow
  let normalize := GammaNormalize.quotientMap (PicardGamma.diagram P)
  have h := NatTrans.congr_app (mapOfTotal_quotient p R F unary) vertexIndex
  have pair : (((PicardOverBase.rawFunctor.map F).app unary).app vertexIndex) c =
      CommaRect.ofPair P z.val (eqToHom overTag ≫ arrow) := by
    change (CommaRect.LBf F.left (Over.w F) (CoCart.pt 1)).app vertexIndex c = _
    exact CommaRect.LBf_ofPair F.left (Over.w F) vertex arrow
  have focused :
      (((sphereMayOperatorBarToPicard p laws).hom.app unary).app vertexIndex)
        (nativeMayFocusedVertex p (q := q) tuple focus) =
      (normalize.app unary).app vertexIndex (CommaRect.ofPair P z.val (eqToHom destTag ≫ useFocus)) :=
    (ConcreteCategory.congr_hom h c).trans
      (congrArg ((normalize.app unary).app vertexIndex)
        (pair.trans (congrArg (CommaRect.ofPair P z.val) tags)))
  let x := nativeMayFocusedVertex p (q := q) tuple focus
  have degree := (congrArg (picardRankValue p) focused).trans
    ((picardRankValue_focused p z focus).trans
      (nativeMayRetainedTupleVertex_degree p laws (q := q) tuple focus))
  have square := congrArg (fun f : sphereMayOperatorBarGamma p ⟶ rankGammaTarget =>
    GrouplikeOmegaSpectrum.hmEval RankGroup (π₀.mk (((f.hom.app unary).app vertexIndex) x)))
    (originalMayStrictHalfRank_square p)
  apply doubleDegree_injective
  rw [doubleDegree_integer]
  exact (doubleGamma_coordinate _).symm.trans (square.symm.trans degree)

end StableAdams.EvenPicardSpectrum.MayRectification
