module

public import StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.FundamentalGroup.FoldPair.Basic
public import StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.FundamentalGroup.RankOneEdge.RankOneFiberArrows
public import StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.FundamentalGroup.RankOneEvaluation.Basic
public import StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.FundamentalGroup.RankOneEdge.OperatorArrowTarget
public import StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.PicardMap.LocalSphereInvertible
public import StableAdams.AlgebraicTopology.GammaSpace.ParallelEdgeLoopClass.NerveRectangle
public import StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.FundamentalGroup.PicardImage.Rectangles
public import StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.FundamentalGroup.PicardImage.RectangleEquivalences
public import StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.FundamentalGroup.RankOneEdge.OperatorArrowSource
public import StableAdams.AlgebraicTopology.Quasicategory.Equivalence.ArrowObjectOpposite
public import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory Simplicial
open StableAdams.GammaSpaceHomotopyTheory StableAdams.SectionedFibrationClassification StableAdams.SectionedFibrationClassification.CBar StableAdams.SectionedFibrationClassification.Shuffle StableAdams.SectionedFibrationClassification.SymStab
open StableAdams.ConnectiveComplexKTheory.Principalization StableAdams.ConnectiveComplexKTheory.GammaSpaceRigidSections StableAdams.RankOneFiberDegree
open StableAdams.AlgebraicPermutativeCategories.PicardCore StableAdams.SectionedFibrationClassification.QCat StableAdams.SectionedFibrationClassification.RelNerve
open StableAdams.PrincipalizationUnitCorrection StableAdams.GammaSpaceHomotopyTheory.PtSSet
open StableAdams.ConnectiveComplexKTheory.ContData StableAdams.ConnectiveComplexKTheory.SymStab
open StableAdams.SymmetricMonoidalLocalization.CentralMonoidal StableAdams.SymmetricMonoidalLocalization.DerivedSymmetric

noncomputable section

namespace StableAdams.LocalizedTwoSphere.TwoSphereAdamsDegree

open StableAdams.EvenPicardSpectrum.MayRectification

universe u v

def LocalizedRectangleFaces {K : SSet.{u}} (e f r s : K _⦋1⦌) : Prop :=
  ∃ σ τ : K _⦋2⦌, K.δ 2 σ = e ∧ K.δ 0 σ = s ∧ K.δ 1 σ = K.δ 1 τ ∧
    K.δ 2 τ = r ∧ K.δ 0 τ = f

private abbrev mappedEdge {C : Type u} [Category.{v} C] {K : SSet.{max u v}}
    (L : nerve C ⟶ K) {x y : C} (f : x ⟶ y) := ((nerve.edgeMk f).map L).edge

private theorem parallelFaces {C : Type u} [Category.{v} C] {K : SSet.{max u v}}
    (L : nerve C ⟶ K) {A₀ A₁ B₀ B₁ P Q : C} (e₀ : A₀ ⟶ B₀) (e₁ : A₁ ⟶ B₁)
    (f₀ f₁ : P ⟶ Q) (i₀ : Arrow.mk e₀ ≅ Arrow.mk f₀) (i₁ : Arrow.mk e₁ ≅ Arrow.mk f₁)
    (ha : A₀ = A₁) (hb : B₀ = B₁) (hl : HEq i₀.hom.left i₁.hom.left)
    (hr : HEq i₀.hom.right i₁.hom.right) :
    LocalizedRectangleFaces (mappedEdge L e₀) (mappedEdge L f₀)
        (mappedEdge L i₀.hom.left) (mappedEdge L i₀.hom.right) ∧
      LocalizedRectangleFaces (mappedEdge L e₁) (mappedEdge L f₁)
        (mappedEdge L i₀.hom.left) (mappedEdge L i₀.hom.right) := by
  subst A₁ B₁
  have h₁ : e₁ ≫ i₀.hom.right = i₀.hom.left ≫ f₁ := by
    rw [eq_of_heq hl, eq_of_heq hr]
    exact (Arrow.w i₁.hom).symm
  obtain ⟨_, _, ⟨t₀⟩, ⟨s₀⟩, ⟨t₁⟩, ⟨s₁⟩⟩ := mappedNerveParallelRectangles L e₀ e₁ f₀ f₁
    i₀.hom.left i₀.hom.right (Arrow.w i₀.hom).symm h₁
  exact ⟨⟨t₀.simplex, s₀.simplex, t₀.d₂, t₀.d₀, t₀.d₁.trans s₀.d₁.symm, s₀.d₂, s₀.d₀⟩,
    ⟨t₁.simplex, s₁.simplex, t₁.d₂, t₁.d₀, t₁.d₁.trans s₁.d₁.symm, s₁.d₂, s₁.d₀⟩⟩

private abbrev L (p : ℕ) :=
  (ellNat (WCW (WJp p)) (WCW_iso _) (WCW_tensor _)).app (CoCart.pt 1)

theorem originalF4LocalizedGrothRectangles (p : ℕ) [Fact p.Prime] (J : Vec 1)
    (g : GK (rankOneFactors (singularLocalTwoSphere p) J)) (D : CofSp)
    (hr : J.1 (0 : Fin 1).succ = 1) :
    let X := singularLocalTwoSphere p
    let a := nativeRankOneInitial X
    let b := nativeRankOneTerminal X (mayF4RankOneLabel X J g hr)
    let pair (t : (Arrow.mk a).left ⟶ (Arrow.mk a).right) :=
      (pushA pr1).map (pairRightMap D _ _ t)
    ∃ r s : ((specY (WJp p)).obj (CoCart.pt 1)) _⦋1⦌,
      IsEquivEdge (SSet.Edge.mk' r) ∧ IsEquivEdge (SSet.Edge.mk' s) ∧
      LocalizedRectangleFaces (mappedEdge (L p) (nativeF4InitialGrothFiber X J g))
        (mappedEdge (L p) (pair a)) r s ∧
      LocalizedRectangleFaces (mappedEdge (L p) (nativeF4TerminalGrothFiber X J g))
        (mappedEdge (L p) (pair b)) r s := by
  dsimp only
  obtain ⟨i₀, i₁, hl, hs⟩ := originalF4UnaryGrothRectangles p J g D hr
  refine ⟨_, _, ?_, ?_, parallelFaces (L p) _ _ _ _ i₀ i₁
    (nativeF4GrothFiber_source_eq _ J g) (nativeF4GrothFiber_target_eq _ J g) hl hs⟩
  · exact (isEquivEdge_congr ((nerve.edgeMk i₀.hom.left).map (L p)) (SSet.Edge.mk' (mappedEdge (L p) i₀.hom.left)) rfl).1
      (nativeUnaryHorizontal_isEquiv p (Arrow.leftFunc.mapIso i₀))
  · exact (isEquivEdge_congr ((nerve.edgeMk i₀.hom.right).map (L p)) (SSet.Edge.mk' (mappedEdge (L p) i₀.hom.right)) rfl).1
      (nativeUnaryHorizontal_isEquiv p (Arrow.rightFunc.mapIso i₀))

end StableAdams.LocalizedTwoSphere.TwoSphereAdamsDegree
