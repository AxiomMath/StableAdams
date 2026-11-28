module

public import StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.FundamentalGroup.RankOneEdge.OperatorArrowTarget
public import StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.PicardMap.LocalSphereInvertible
public import StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.FundamentalGroup.RankOneEdge.RankOneFiberArrows
public import StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.FundamentalGroup.RankOneEvaluation.Basic
public import StableAdams.CategoryTheory.Monoidal.OperatorCategory.UnaryFiber
public import StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.FundamentalGroup.PicardImage.PairComparison
public import StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.FundamentalGroup.RankOneEdge.OperatorArrowSource
public import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory MonoidalCategory
open StableAdams.GammaSpaceHomotopyTheory StableAdams.SectionedFibrationClassification StableAdams.SectionedFibrationClassification.CBar StableAdams.SectionedFibrationClassification.Shuffle StableAdams.SectionedFibrationClassification.SymStab
open StableAdams.ConnectiveComplexKTheory.Principalization StableAdams.ConnectiveComplexKTheory.GammaSpaceRigidSections StableAdams.RankOneFiberDegree
open StableAdams.AlgebraicPermutativeCategories.PicardCore
open StableAdams.PrincipalizationUnitCorrection StableAdams.GammaSpaceHomotopyTheory.PtSSet
open StableAdams.ConnectiveComplexKTheory.ContData StableAdams.ConnectiveComplexKTheory.SymStab

open StableAdams.SymmetricMonoidalLocalization.CentralMonoidal StableAdams.SymmetricMonoidalLocalization.DerivedSymmetric

noncomputable section

namespace StableAdams.LocalizedTwoSphere.TwoSphereAdamsDegree

open StableAdams.EvenPicardSpectrum.MayRectification

universe u v

private abbrev F {C : Type (max u v)} [Category.{v} C] [MonoidalCategory C] := fib1 (C := C)

private def liftUnaryChart {C : Type (max u v)} [Category.{v} C] [MonoidalCategory C]
    {A B P Q : SObj C 1} (e : A ⟶ B) (f : P ⟶ Q)
    (i : Arrow.mk (F.map e) ≅ Arrow.mk (F.map f)) : Arrow.mk e ≅ Arrow.mk f :=
  Arrow.isoMk
    (unaryFibreIso (Arrow.leftFunc.mapIso i))
    (unaryFibreIso (Arrow.rightFunc.mapIso i))
    (unaryFibreIso_square (Arrow.leftFunc.mapIso i) (Arrow.rightFunc.mapIso i)
      e f (Arrow.w i.hom).symm).symm

private theorem liftUnaryChart_parallel {C : Type (max u v)} [Category.{v} C] [MonoidalCategory C]
    {A₀ A₁ B₀ B₁ P Q : SObj C 1}
    (e₀ : A₀ ⟶ B₀) (e₁ : A₁ ⟶ B₁) (f₀ f₁ : P ⟶ Q)
    (i₀ : Arrow.mk (F.map e₀) ≅ Arrow.mk (F.map f₀))
    (i₁ : Arrow.mk (F.map e₁) ≅ Arrow.mk (F.map f₁))
    (ha : A₀ = A₁) (hb : B₀ = B₁)
    (hl : HEq i₀.hom.left i₁.hom.left) (hr : HEq i₀.hom.right i₁.hom.right) :
    HEq (liftUnaryChart e₀ f₀ i₀).hom.left (liftUnaryChart e₁ f₁ i₁).hom.left ∧
      HEq (liftUnaryChart e₀ f₀ i₀).hom.right (liftUnaryChart e₁ f₁ i₁).hom.right := by
  subst A₁ B₁
  constructor
  · exact heq_of_eq (congrArg (fun k : F.obj A₀ ⟶ F.obj P ↦ unaryFibreArrow k)
      (eq_of_heq hl))
  · exact heq_of_eq (congrArg (fun k : F.obj B₀ ⟶ F.obj Q ↦ unaryFibreArrow k)
      (eq_of_heq hr))

section Actual

variable (p : ℕ) [Fact p.Prime] (J : Vec 1)
  (g : GK (rankOneFactors (singularLocalTwoSphere p) J))

private abbrev X (p : ℕ) [Fact p.Prime] := singularLocalTwoSphere p
private abbrev initial := nativeRankOneInitial (X p)
private abbrev U (p : ℕ) [Fact p.Prime] := (Arrow.mk (initial p)).left
private abbrev V (p : ℕ) [Fact p.Prime] := (Arrow.mk (initial p)).right
private abbrev terminal (hr : J.1 (0 : Fin 1).succ = 1) :=
  nativeRankOneTerminal (X p) (mayF4RankOneLabel (X p) J g hr)
private abbrev pairArrow (D : CofSp) (a : U p ⟶ V p) :=
  (pushA pr1).map (pairRightMap D (U p) (V p) a)

theorem originalF4UnaryGrothRectangles (D : CofSp) (hr : J.1 (0 : Fin 1).succ = 1) :
    ∃ (i₀ : Arrow.mk (nativeF4InitialGrothFiber (X p) J g) ≅
        Arrow.mk (pairArrow p D (initial p)))
      (i₁ : Arrow.mk (nativeF4TerminalGrothFiber (X p) J g) ≅
        Arrow.mk (pairArrow p D (terminal p J g hr))),
      HEq i₀.hom.left i₁.hom.left ∧ HEq i₀.hom.right i₁.hom.right := by
  obtain ⟨i₀, i₁, hl, hr'⟩ := originalF4SecondProjection_parallel p J g D hr
  let e₀ := nativeF4InitialGrothFiber (X p) J g
  let e₁ := nativeF4TerminalGrothFiber (X p) J g
  let f₀ := pairArrow p D (initial p)
  let f₁ := pairArrow p D (terminal p J g hr)
  exact ⟨liftUnaryChart e₀ f₀ i₀, liftUnaryChart e₁ f₁ i₁,
    liftUnaryChart_parallel e₀ e₁ f₀ f₁ i₀ i₁
      (nativeF4GrothFiber_source_eq (X p) J g)
      (nativeF4GrothFiber_target_eq (X p) J g) hl hr'⟩

end Actual

end StableAdams.LocalizedTwoSphere.TwoSphereAdamsDegree
