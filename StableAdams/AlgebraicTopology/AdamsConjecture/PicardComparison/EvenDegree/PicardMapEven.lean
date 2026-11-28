module

public import StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.EvenDegree.RankValue
public import StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.PicardMap.PicardCoreFactorization
import StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.EvenDegree.TupleVertexDegree
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory Limits Simplicial Opposite SSet
open StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.PtSSet StableAdams.SectionedFibrationClassification StableAdams.SectionedFibrationClassification.CBar StableAdams.PicardGammaSpace
open StableAdams.SymmetricMonoidalLocalization.CentralMonoidal

noncomputable section

namespace StableAdams.EvenPicardSpectrum.MayRectification

private abbrev d₀ : SimplexCategoryᵒᵖ := op ⦋0⦌
private abbrev one := FinPt.of 1
private abbrev X (p : ℕ) [Fact p.Prime] := singularLocalTwoSphere p
private abbrev P (p : ℕ) [Fact p.Prime] := picardCoreProjection p
private abbrev R (p : ℕ) [Fact p.Prime] := mayOperatorBarFirstProjection (X p)
private abbrev E (p : ℕ) [Fact p.Prime] := PicardGamma.gamma (R p)

private abbrev rankEven (r : RankGroup) : Prop := Even (Multiplicative.toAdd r.down)

private theorem mapOfTotal_vertex_ofPair (p : ℕ) [Fact p.Prime] {Z : SSet.{1}}
    (R : Z ⟶ CoCart.NFin.{1}) (F : Over.mk R ⟶ Over.mk (P p))
    (s : Z.obj d₀) (b : (R.app d₀ s).obj (Fin.last 0) ⟶ CoCart.pt 1) :
    ((mapOfTotal p R F).hom.app one).app d₀
      (((GammaNormalize.quotientMap (PicardGamma.diagram R)).app one).app d₀ (CommaRect.ofPair R s b)) =
    ((GammaNormalize.quotientMap (PicardGamma.diagram (P p))).app one).app d₀
      (CommaRect.ofPair (P p) (F.left.app d₀ s)
        (eqToHom (congrArg (fun c ↦ (c.app d₀ s).obj (Fin.last 0)) (Over.w F)) ≫ b)) := by
  let a := CommaRect.ofPair R s b
  let r := CommaRect.ofPair (P p) (F.left.app d₀ s)
    (eqToHom (congrArg (fun c ↦ (c.app d₀ s).obj (Fin.last 0)) (Over.w F)) ≫ b)
  have h := NatTrans.congr_app (mapOfTotal_quotient p R F one) d₀
  have e : (((PicardOverBase.rawFunctor.map F).app one).app d₀) a = r := by
    change (CommaRect.LBf F.left (Over.w F) (CoCart.pt 1)).app d₀ a = r
    exact CommaRect.LBf_ofPair F.left (Over.w F) s b
  exact (ConcreteCategory.congr_hom h a).trans
    (congrArg (((GammaNormalize.quotientMap (PicardGamma.diagram (P p))).app one).app d₀) e)

private theorem splitTransport {C : Type 1} [Category C] {a b c t : C}
    (e : a = b) (g : a = c) (f : c = b) (k : b ⟶ t) :
    eqToHom e ≫ k = eqToHom g ≫ (eqToHom f ≫ k) := by
  subst b
  subst c
  simp

private theorem nativeMayOfPair_even (p : ℕ) [Fact p.Prime] (h : MayOperatorBarGrothLaws (X p)) {q : ℕ}
    (s : (mayOperatorBar (X p)) _⦋q⦌)
    (b : ((R p).app d₀ (ComposableArrows.mk₀ (mayOperatorBarSimplex (X p) (q := q) s))).obj (Fin.last 0) ⟶ CoCart.pt 1) :
    rankEven (picardRankValue p (((sphereMayOperatorBarToPicard p h).hom.app one).app d₀
      (((GammaNormalize.quotientMap (PicardGamma.diagram (R p))).app one).app d₀
        (CommaRect.ofPair (R p) (ComposableArrows.mk₀ (mayOperatorBarSimplex (X p) (q := q) s)) b)))) := by
  let N := nativeTupleArity (X p) (q := q) s
  let c := mayOperatorBarSimplex (X p) (q := q) s
  let v := ComposableArrows.mk₀ c
  let z := nativeMayRetainedTupleVertex p h (q := q) s
  let F := sphereMayOperatorBarPicardOver p h
  have H : ((R p).app d₀ v).obj (Fin.last 0) = CoCart.pt N :=
    mayOperatorBarTag_at_first (X p) (q := q) s
  let β : CoCart.pt.{1} N ⟶ CoCart.pt 1 := eqToHom H.symm ≫ b
  let f : FinPt.of N ⟶ FinPt.of 1 := ⟨β.down.1, β.down.2⟩
  have hβ : InvertibleComponents.baseMap.{1} f = β := rfl
  let e := congrArg (fun k ↦ (k.app d₀ v).obj (Fin.last 0)) (Over.w F)
  let τ := commaFibreVertex_base (P p) (CoCart.pt N) z
  have hf : eqToHom e ≫ b = eqToHom τ ≫ InvertibleComponents.baseMap.{1} f :=
    (splitTransport e τ H.symm b).trans (congrArg (fun a ↦ eqToHom τ ≫ a) hβ.symm)
  let A := mayOperatorBarTuple (X p) (q := q) s
  let l := fibL (fun i ↦ (InvertibleComponents.baseMap.{1} f).down.1 (A.π i)) (0 : Fin 1).succ
  let m : ℤ := (l.map (nativeTupleRank (X p) (q := q) s)).sum
  refine ⟨m, ?_⟩
  have hv := mapOfTotal_vertex_ofPair p (R p) F v b
  have hr := congrArg (picardRankValue p) hv
  have hf' := congrArg (fun a ↦ picardRankValue p
    (((GammaNormalize.quotientMap (PicardGamma.diagram (P p))).app one).app d₀
      (CommaRect.ofPair (P p) z.val a))) hf
  have he := hr.trans (hf'.trans ((picardRankValue_focused p z f).trans
    (nativeMayRetainedTupleVertex_degree p h (q := q) s f)))
  have hd : Multiplicative.toAdd (picardRankValue p
      (((sphereMayOperatorBarToPicard p h).hom.app one).app d₀
        (((GammaNormalize.quotientMap (PicardGamma.diagram (R p))).app one).app d₀
          (CommaRect.ofPair (R p) v b)))).down = 2 * m :=
    congrArg (fun a : RankGroup ↦ Multiplicative.toAdd a.down) he
  exact hd.trans (two_mul m)

theorem nativeMayRightLeg_vertex_even (p : ℕ) [Fact p.Prime] (h : MayOperatorBarGrothLaws (X p))
    (x : (E p).level 1 _⦋0⦌) :
    rankEven (picardRankValue p (((sphereMayOperatorBarToPicard p h).hom.app one).app d₀ x)) := by
  let Q := ((GammaNormalize.quotientMap (PicardGamma.diagram (R p))).app one).app d₀
  let J := ((sphereMayOperatorBarToPicard p h).hom.app one).app d₀
  have everyPair (e : (nerve (simplexCategoryOf (mayOperatorBar (X p)))).obj d₀)
      (d : ((R p).app d₀ e).obj (Fin.last 0) ⟶ CoCart.pt 1) :
      rankEven (picardRankValue p (J (Q (CommaRect.ofPair (R p) e d)))) := by
    obtain ⟨b, rfl⟩ := ComposableArrows.mk₀_surjective e
    let q := b.objDown.1.unop.len
    let s : (mayOperatorBar (X p)) _⦋q⦌ := b.objDown.2
    let c := mayOperatorBarSimplex (X p) (q := q) s
    have hb : b = c := by cases b; rfl
    have H (b' : simplexCategoryOf (mayOperatorBar (X p))) (he : b' = c)
        (d' : ((R p).app d₀ (ComposableArrows.mk₀ b')).obj (Fin.last 0) ⟶ CoCart.pt 1) :
        rankEven (picardRankValue p (J (Q (CommaRect.ofPair (R p) (ComposableArrows.mk₀ b') d')))) := by
      subst b'
      exact nativeMayOfPair_even p h (q := q) s d'
    exact H b hb d
  refine Quotient.inductionOn x ?_
  intro a
  cases a with
  | none =>
    change rankEven (picardRankValue p (J (((E p).obj.obj one).obj d₀).point))
    have hJ := congrArg (picardRankValue p) J.map_point
    let T := ((rankGamma p).hom.app one).app d₀
    have hT : picardRankValue p (((picardGamma p).obj.obj one).obj d₀).point = 1 :=
      (congrArg (fun a ↦ GrouplikeOmegaSpectrum.hmEval RankGroup (π₀.mk a)) T.map_point).trans
        (GrouplikeOmegaSpectrum.hmEval RankGroup).map_one
    exact ⟨0, congrArg (fun a : RankGroup ↦ Multiplicative.toAdd a.down) (hJ.trans hT)⟩
  | some a =>
    obtain ⟨d, hd⟩ := CommaRect.exists_ofPair (R p) a
    change rankEven (picardRankValue p (J (Q a)))
    exact (congrArg (fun t ↦ picardRankValue p (J (Q t))) hd).symm ▸ everyPair _ d

end StableAdams.EvenPicardSpectrum.MayRectification
