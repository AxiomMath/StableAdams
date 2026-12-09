module

public import StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.FundamentalGroup.FoldPair.Basic
public import StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.FundamentalGroup.RankOneEdge.Basic
public import StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.PicardMap.LocalSphereInvertible
public import Mathlib.Tactic.TypeStar
public import StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.FundamentalGroup.FoldPair.PairCoordinates
public import StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.FundamentalGroup.RankOneEvaluation.Basic
public import StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.FundamentalGroup.RankOneEdge.TargetChart
public import StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.FundamentalGroup.RankOneEdge.OperatorArrowSource
public import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory MonoidalCategory Simplicial Opposite
open StableAdams.SectionedFibrationClassification.Shuffle StableAdams.AlgebraicPermutativeCategories.PicardCore
open StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.PtSSet StableAdams.SectionedFibrationClassification StableAdams.SectionedFibrationClassification.CBar
open StableAdams.SectionedFibrationClassification.SymStab StableAdams.ConnectiveComplexKTheory.SymStab
open StableAdams.ConnectiveComplexKTheory.ContData StableAdams.ConnectiveComplexKTheory.GammaSpaceRigidSections StableAdams.ConnectiveComplexKTheory.Principalization
open StableAdams.PrincipalizationUnitCorrection StableAdams.RankOneFiberDegree
open StableAdams.SymmetricMonoidalLocalization.CentralMonoidal StableAdams.SymmetricMonoidalLocalization.DerivedSymmetric

noncomputable section

namespace StableAdams.LocalizedTwoSphere.TwoSphereAdamsDegree

open StableAdams.EvenPicardSpectrum.MayRectification

private def arrowIsoFromChart {C : Type*} [Category C] {A B U V T : C}
    (f : A ⟶ B) (g : U ⟶ V) (t : B ≅ T)
    (e : Arrow.mk (f ≫ t.hom) = Arrow.mk g) : Arrow.mk f ≅ Arrow.mk g :=
  (Arrow.isoMk (Iso.refl A) t (by simp) : Arrow.mk f ≅ Arrow.mk (f ≫ t.hom)) ≪≫ eqToIso e

private theorem arrowIsoFromChart_left {C : Type*} [Category C] {A B U V T : C}
    (f : A ⟶ B) (g : U ⟶ V) (t : B ≅ T)
    (e : Arrow.mk (f ≫ t.hom) = Arrow.mk g) :
    (arrowIsoFromChart f g t e).hom.left = eqToHom (congrArg Arrow.left e) := by
  change 𝟙 A ≫ (eqToHom e).left = _
  rw [Category.id_comp, Arrow.eqToHom_left]

private theorem arrowIsoFromChart_right {C : Type*} [Category C] {A B U V T : C}
    (f : A ⟶ B) (g : U ⟶ V) (t : B ≅ T)
    (e : Arrow.mk (f ≫ t.hom) = Arrow.mk g) :
    (arrowIsoFromChart f g t e).hom.right = t.hom ≫ eqToHom (congrArg Arrow.right e) := by
  change t.hom ≫ (eqToHom e).right = _
  rw [Arrow.eqToHom_right]

private theorem arrowIsoFromChart_parallel {C : Type*} [Category C]
    {A₀ A₁ B₀ B₁ U V T₀ T₁ : C}
    (f₀ : A₀ ⟶ B₀) (f₁ : A₁ ⟶ B₁) (a b : U ⟶ V)
    (t₀ : B₀ ≅ T₀) (t₁ : B₁ ≅ T₁)
    (e₀ : Arrow.mk (f₀ ≫ t₀.hom) = Arrow.mk a)
    (e₁ : Arrow.mk (f₁ ≫ t₁.hom) = Arrow.mk b)
    (hA : A₀ = A₁) (hB : B₀ = B₁) (hT : HEq t₀ t₁) :
    HEq (arrowIsoFromChart f₀ a t₀ e₀).hom.left
      (arrowIsoFromChart f₁ b t₁ e₁).hom.left ∧
    HEq (arrowIsoFromChart f₀ a t₀ e₀).hom.right
      (arrowIsoFromChart f₁ b t₁ e₁).hom.right := by
  have ht : T₀ = T₁ := (congrArg Arrow.right e₀).trans (congrArg Arrow.right e₁).symm
  subst A₁ B₁ T₁
  have h : t₀ = t₁ := eq_of_heq hT
  subst t₁
  constructor
  · apply heq_of_eq
    rw [arrowIsoFromChart_left, arrowIsoFromChart_left]
  · apply heq_of_eq
    rw [arrowIsoFromChart_right, arrowIsoFromChart_right]

private abbrev proj1Pair (D U : CofSp) := (pushA pr1).obj (pairFam D U)

private def proj1Chart (D U : CofSp) : (fib1 (C := CofSp)).obj (proj1Pair D U) ≅ U :=
  eqToIso (fib1_pr1_pair D U) ≪≫ ρ_ U

private theorem cast_arrow_square {C : Type*} [Category C] {A A' B B' : C}
    (hA : A = A') (hB : B = B') (f : A ⟶ B) (g : A' ⟶ B') (h : HEq f g) :
    f ≫ eqToHom hB = eqToHom hA ≫ g := by
  subst A' B'
  simpa only [eqToHom_refl, Category.comp_id, Category.id_comp] using eq_of_heq h

private theorem proj1Chart_natural (D U V : CofSp) (f : U ⟶ V) :
    (fib1 (C := CofSp)).map ((pushA pr1).map (pairRightMap D U V f)) ≫
      (proj1Chart D V).hom = (proj1Chart D U).hom ≫ f := by
  let F := fib1 (C := CofSp)
  let g := F.map ((pushA pr1).map (pairRightMap D U V f))
  let u := eqToHom (fib1_pr1_pair D U)
  let v := eqToHom (fib1_pr1_pair D V)
  have hg : g ≫ v = u ≫ (f ▷ 𝟙_ CofSp) :=
    cast_arrow_square (fib1_pr1_pair D U) (fib1_pr1_pair D V) g (f ▷ 𝟙_ CofSp)
      (heq_of_eq (pairRightMap_secondCoord D U V f))
  change g ≫ (v ≫ (ρ_ V).hom) = (u ≫ (ρ_ U).hom) ≫ f
  calc
    g ≫ (v ≫ (ρ_ V).hom) = (g ≫ v) ≫ (ρ_ V).hom := (Category.assoc _ _ _).symm
    _ = (u ≫ (f ▷ 𝟙_ CofSp)) ≫ (ρ_ V).hom := congrArg (· ≫ (ρ_ V).hom) hg
    _ = u ≫ ((ρ_ U).hom ≫ f) :=
      (Category.assoc _ _ _).trans (congrArg (u ≫ ·) (rightUnitor_naturality f))
    _ = (u ≫ (ρ_ U).hom) ≫ f := (Category.assoc _ _ _).symm

def pairProjectionArrowIso (D U V : CofSp) (f : U ⟶ V) :
    Arrow.mk ((fib1 (C := CofSp)).map ((pushA pr1).map (pairRightMap D U V f))) ≅
      Arrow.mk f :=
  Arrow.isoMk (proj1Chart D U) (proj1Chart D V) (proj1Chart_natural D U V f).symm

private theorem heq_postcomp {C : Type*} [Category C]
    {A B P Q : C} (e : A = B) {f : A ⟶ P} {g : B ⟶ P}
    (h : HEq f g) (k : P ⟶ Q) : HEq (f ≫ k) (g ≫ k) := by
  subst B
  exact heq_of_eq (congrArg (· ≫ k) (eq_of_heq h))

private abbrev pairArrowAt (D U V : CofSp) (a : U ⟶ V) :=
  (fib1 (C := CofSp)).map ((pushA pr1).map (pairRightMap D U V a))

private theorem extend_parallel_pair (D U V A₀ A₁ B₀ B₁ : CofSp)
    (e₀ : A₀ ⟶ B₀) (e₁ : A₁ ⟶ B₁) (a b : U ⟶ V)
    (c₀ : Arrow.mk e₀ ≅ Arrow.mk a) (c₁ : Arrow.mk e₁ ≅ Arrow.mk b)
    (hA : A₀ = A₁) (hB : B₀ = B₁)
    (hl : HEq c₀.hom.left c₁.hom.left) (hr : HEq c₀.hom.right c₁.hom.right) :
    ∃ (i₀ : Arrow.mk e₀ ≅ Arrow.mk (pairArrowAt D U V a))
      (i₁ : Arrow.mk e₁ ≅ Arrow.mk (pairArrowAt D U V b)),
      HEq i₀.hom.left i₁.hom.left ∧ HEq i₀.hom.right i₁.hom.right := by
  refine ⟨c₀ ≪≫ (pairProjectionArrowIso D U V a).symm,
    c₁ ≪≫ (pairProjectionArrowIso D U V b).symm, ?_, ?_⟩
  · exact heq_postcomp hA hl (proj1Chart D U).inv
  · exact heq_postcomp hB hr (proj1Chart D V).inv

section Actual

variable (p : ℕ) [Fact p.Prime] (J : Vec 1)
  (g : GK (rankOneFactors (singularLocalTwoSphere p) J))

private abbrev X (p : ℕ) [Fact p.Prime] := singularLocalTwoSphere p
private abbrev F := fib1 (C := CofSp)
private abbrev actual₀ := F.map (nativeF4InitialGrothFiber (X p) J g)
private abbrev actual₁ := F.map (nativeF4TerminalGrothFiber (X p) J g)
private abbrev a₀ := nativeRankOneInitial (X p)
private abbrev a₁ (hr : J.1 (0 : Fin 1).succ = 1) :=
  nativeRankOneTerminal (X p) (mayF4RankOneLabel (X p) J g hr)
private abbrev U (p : ℕ) [Fact p.Prime] := (Arrow.mk (a₀ p)).left
private abbrev V (p : ℕ) [Fact p.Prime] := (Arrow.mk (a₀ p)).right
private abbrev projArrow (D : CofSp) (a : U p ⟶ V p) :=
  F.map ((pushA pr1).map (pairRightMap D (U p) (V p) a))

private abbrev chart₀ (hr : J.1 (0 : Fin 1).succ = 1) :=
  arrowIsoFromChart (actual₀ p J g) (a₀ p) (originalF4InitialTargetChart p J g)
    (originalF4InitialGroth_evaluation p J g hr)

private abbrev chart₁ (hr : J.1 (0 : Fin 1).succ = 1) :=
  arrowIsoFromChart (actual₁ p J g) (a₁ p J g hr) (originalF4TerminalTargetChart p J g)
    (originalF4TerminalGroth_evaluation p J g hr)

set_option maxHeartbeats 1000000 in
theorem originalF4SecondProjection_parallel (D : CofSp) (hr : J.1 (0 : Fin 1).succ = 1) :
    ∃ (i₀ : Arrow.mk (actual₀ p J g) ≅ Arrow.mk (projArrow p D (a₀ p)))
      (i₁ : Arrow.mk (actual₁ p J g) ≅ Arrow.mk (projArrow p D (a₁ p J g hr))),
      HEq i₀.hom.left i₁.hom.left ∧ HEq i₀.hom.right i₁.hom.right := by
  let c₀ := chart₀ p J g hr
  let c₁ := chart₁ p J g hr
  have hA := congrArg F.obj (nativeF4GrothFiber_source_eq (X p) J g)
  have hB := congrArg F.obj (nativeF4GrothFiber_target_eq (X p) J g)
  have h := arrowIsoFromChart_parallel (actual₀ p J g) (actual₁ p J g) (a₀ p) (a₁ p J g hr)
    (originalF4InitialTargetChart p J g) (originalF4TerminalTargetChart p J g)
    (originalF4InitialGroth_evaluation p J g hr) (originalF4TerminalGroth_evaluation p J g hr)
    hA hB (originalF4TargetChart_eq p J g)
  exact extend_parallel_pair D (U p) (V p) _ _ _ _ (actual₀ p J g) (actual₁ p J g)
    (a₀ p) (a₁ p J g hr) c₀ c₁ hA hB h.1 h.2

end Actual

end StableAdams.LocalizedTwoSphere.TwoSphereAdamsDegree
