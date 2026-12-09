module

public import StableAdams.AlgebraicTopology.AdamsConjecture.FractureSquare.LocalizationZigzag.BasePoint
public import StableAdams.AlgebraicTopology.AdamsConjecture.GeneratorDegree.MappingTorusComparison.LoopClass
public import StableAdams.AlgebraicTopology.AdamsConjecture.EtaleComparison.LegWeakEquivalence
public import StableAdams.AlgebraicTopology.AdamsConjecture.SphereScheme.CompletedRealizationEquiv
public import StableAdams.AlgebraicTopology.AdamsConjecture.PointsZigzag.RealizedLegWeakEquivalence
public import StableAdams.AlgebraicTopology.AdamsConjecture.GeneratorDegree.MappingTorusComparison.ArbitraryBasepoint
public import StableAdams.AlgebraicTopology.AdamsConjecture.RankOne.FrameTransport.CechBasePoint
public import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# A closed rank-one generator from the literal marks

With the literal ladder marks and actual inputs, the existence theorems give a
rank-one vertex and an Adams closing simplex. They fix the original derived rank equivalence
`π₁ ≃+ ℤ` and its positive generator from `p`, `q`, `p ≠ q` alone. The generator is the unique
class of rank `+1`. Every topological closing path, at the vertex or at any point, has trace equal to
that generator, and is homotopic to a literal closing simplex. The geometric F4 identity of any
closing path is not asserted here.
-/

open CategoryTheory Opposite Simplicial StableAdams.GammaSpaceHomotopyTheory MonoidalCategory
open StableAdams.EtaleHomotopyType.Straighten

noncomputable section
set_option autoImplicit false

namespace StableAdams.ArithmeticFractureSquare.ClassicalAdams.RankOneFractureMappingTorus

variable (p : ℕ) [Fact p.Prime] (q : ℕ) [Fact q.Prime] (hpq : p ≠ q)

/-- A rank-one vertex of the literal marked fibre (`exists_rankOne_vertex`). -/
def closedVertex :=
  Classical.choice (RankOneFractureClose.exists_rankOne_vertex (p := p) (E := StableAdams.ArithmeticFractureSquare.wittComplexEmbedding q) (eP := completedPointBaseVertex p) (eS₁ := pairingBaseVertex p) (eS := pairingBaseVertex p)
      (eS₃ := pairingBaseVertex p) (e₁ := etaleBaseVertex p) (eE := etaleBaseVertex p) (e₃ := etaleBaseVertex p)
      (v := StableAdams.RankOneFiberDegree.canonicalPaperPoint p) (eH₁ := markH p) (eH := markH p) (eH₃ := markH p)
      (eL₁ := markL p) (eL := markL p) (eL₃ := markL p) (eR₁ := markR p) (eR := markR p)
      (eR₃ := markR p) (e0 := mark0) (eT := analyticBaseVertex) (hz := zWeak_actual p)
      (hαS := alphaWeak_SN_actual p) (hαE := alphaWeak_EN_actual p) (hαG := alphaWeak_DGL_actual p)
      (hpq := hpq) (hzR := StableAdams.ArithmeticFractureSquare.HzR.isEquiv_rigZ_singularAnalyticRealization_completion p (markR p) (markR p))
      (eT₁ := analyticBaseVertex) (eT₃ := analyticBaseVertex) (hzT := StableAdams.ArithmeticFractureSquare.PointNerve.zWeak_singularAnalyticRealization_id))

/-- An Adams closing simplex at that vertex (`exists_closing`). -/
def closedClosing :=
  Classical.choice (RankOneFractureClose.exists_closing (p := p) (E := StableAdams.ArithmeticFractureSquare.wittComplexEmbedding q) (eP := completedPointBaseVertex p) (eS₁ := pairingBaseVertex p) (eS := pairingBaseVertex p)
      (eS₃ := pairingBaseVertex p) (e₁ := etaleBaseVertex p) (eE := etaleBaseVertex p) (e₃ := etaleBaseVertex p)
      (v := StableAdams.RankOneFiberDegree.canonicalPaperPoint p) (eH₁ := markH p) (eH := markH p) (eH₃ := markH p)
      (eL₁ := markL p) (eL := markL p) (eL₃ := markL p) (eR₁ := markR p) (eR := markR p)
      (eR₃ := markR p) (e0 := mark0) (eT := analyticBaseVertex) (hz := zWeak_actual p)
      (hαS := alphaWeak_SN_actual p) (hαE := alphaWeak_EN_actual p) (hαG := alphaWeak_DGL_actual p)
      (hpq := hpq) (hzR := StableAdams.ArithmeticFractureSquare.HzR.isEquiv_rigZ_singularAnalyticRealization_completion p (markR p) (markR p))
      (eT₁ := analyticBaseVertex) (eT₃ := analyticBaseVertex) (hzT := StableAdams.ArithmeticFractureSquare.PointNerve.zWeak_singularAnalyticRealization_id) (closedVertex p q hpq))

/-- The original positive derived generator. -/
def closedGenerator :=
  segalDerivedClosingGenerator (p := p) (E := StableAdams.ArithmeticFractureSquare.wittComplexEmbedding q) (eP := completedPointBaseVertex p) (eS := pairingBaseVertex p)
      (e₁ := etaleBaseVertex p) (eE := etaleBaseVertex p) (e₃ := etaleBaseVertex p)
      (y := closedVertex p q hpq) (cy := closedClosing p q hpq)

/-- At any point, along any base path, every topological closing path has trace equal to the generator. -/
theorem closed_closing_stableTrace_at :
    type_of% (kappa_closing_stableTrace_at (p := p) (E := StableAdams.ArithmeticFractureSquare.wittComplexEmbedding q) (eP := completedPointBaseVertex p) (eS := pairingBaseVertex p)
      (e₁ := etaleBaseVertex p) (eE := etaleBaseVertex p) (e₃ := etaleBaseVertex p)
      (y := closedVertex p q hpq) (cy := closedClosing p q hpq)
      (hSC := RankOneFractureClose.rankOne_simplyConnected (p := p) (E := StableAdams.ArithmeticFractureSquare.wittComplexEmbedding q) (eP := completedPointBaseVertex p) (eS₁ := pairingBaseVertex p) (eS := pairingBaseVertex p)
      (eS₃ := pairingBaseVertex p) (e₁ := etaleBaseVertex p) (eE := etaleBaseVertex p) (e₃ := etaleBaseVertex p)
      (v := StableAdams.RankOneFiberDegree.canonicalPaperPoint p) (eH₁ := markH p) (eH := markH p) (eH₃ := markH p)
      (eL₁ := markL p) (eL := markL p) (eL₃ := markL p) (eR₁ := markR p) (eR := markR p)
      (eR₃ := markR p) (e0 := mark0) (eT := analyticBaseVertex) (hz := zWeak_actual p)
      (hαS := alphaWeak_SN_actual p) (hαE := alphaWeak_EN_actual p) (hαG := alphaWeak_DGL_actual p)
      (hpq := hpq) (hzR := StableAdams.ArithmeticFractureSquare.HzR.isEquiv_rigZ_singularAnalyticRealization_completion p (markR p) (markR p))
      (eT₁ := analyticBaseVertex) (eT₃ := analyticBaseVertex) (hzT := StableAdams.ArithmeticFractureSquare.PointNerve.zWeak_singularAnalyticRealization_id))) :=
  kappa_closing_stableTrace_at (p := p) (E := StableAdams.ArithmeticFractureSquare.wittComplexEmbedding q) (eP := completedPointBaseVertex p) (eS := pairingBaseVertex p)
      (e₁ := etaleBaseVertex p) (eE := etaleBaseVertex p) (e₃ := etaleBaseVertex p)
      (y := closedVertex p q hpq) (cy := closedClosing p q hpq)
      (hSC := RankOneFractureClose.rankOne_simplyConnected (p := p) (E := StableAdams.ArithmeticFractureSquare.wittComplexEmbedding q) (eP := completedPointBaseVertex p) (eS₁ := pairingBaseVertex p) (eS := pairingBaseVertex p)
      (eS₃ := pairingBaseVertex p) (e₁ := etaleBaseVertex p) (eE := etaleBaseVertex p) (e₃ := etaleBaseVertex p)
      (v := StableAdams.RankOneFiberDegree.canonicalPaperPoint p) (eH₁ := markH p) (eH := markH p) (eH₃ := markH p)
      (eL₁ := markL p) (eL := markL p) (eL₃ := markL p) (eR₁ := markR p) (eR := markR p)
      (eR₃ := markR p) (e0 := mark0) (eT := analyticBaseVertex) (hz := zWeak_actual p)
      (hαS := alphaWeak_SN_actual p) (hαE := alphaWeak_EN_actual p) (hαG := alphaWeak_DGL_actual p)
      (hpq := hpq) (hzR := StableAdams.ArithmeticFractureSquare.HzR.isEquiv_rigZ_singularAnalyticRealization_completion p (markR p) (markR p))
      (eT₁ := analyticBaseVertex) (eT₃ := analyticBaseVertex) (hzT := StableAdams.ArithmeticFractureSquare.PointNerve.zWeak_singularAnalyticRealization_id))

end StableAdams.ArithmeticFractureSquare.ClassicalAdams.RankOneFractureMappingTorus
