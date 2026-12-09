module

public import StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.ActionHomotopy.CrossingEvaluation
public import StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.ActionHomotopy.CompositionChart
import all StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.ActionHomotopy.CrossingEvaluation
public import StableAdams.AlgebraicTopology.SimplicialNerve.Prism.FreeChain.SourceOperator
import Batteries.Tactic.OpenPrivate
import StableAdams.AlgebraicTopology.SimplicialNerve.Prism.FreeChain.SourceComposition

@[expose] public section

open CategoryTheory Opposite Simplicial MonoidalCategory CartesianMonoidalCategory
open StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.PtSSet StableAdams.SmashingLocalization StableAdams.SectionedFibrationClassification StableAdams.SectionedFibrationClassification.Binerve StableAdams.SectionedFibrationClassification.FreeChain

noncomputable section
namespace StableAdams.EvenPicardSpectrum.MayRectification
attribute [local instance] symSimplicial
open private RankChain RankLaws raw bareSource from StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.ActionHomotopy.CrossingEvaluation
set_option backward.isDefEq.respectTransparency false
variable (X : PtSSet.{1}) (m : ℕ) [∀ U : SimplexCategoryᵒᵖ, Small.{0} ((PtSSet.toSSet.obj X).obj U)]

def nativeMayMixedGapConstantSource {n : ℕ} (s : RankChain X m n) (a c : Binerve.T.{0} n) (hac : a.as ≤ c.as) :
    (a ⟶[SSet.{0}] c) ⟶ (bareSource X m s a ⟶[SSet.{0}] bareSource X m s c) :=
  toUnit _ ≫ eHomEquiv SSet.{0} (C := NativeCofSpectrum) (nativeMayRawRankCotensorActionArrow X s hac)

def NativeMayMixedGapSourceEvaluation {n : ℕ} (laws : RankLaws X m) (s : RankChain X m n)
    (colour : Fin (n+1) →o Fin 2) (a c b : Binerve.T.{0} n) (hac : a.as ≤ c.as) : Prop :=
  ∀ (q : ℕ) (x : (a ⟶[SSet.{0}] c) _⦋q⦌) (y : (c ⟶[SSet.{0}] b) _⦋q⦌),
    lcomp q (a := bareSource X m s a) (b := raw X m) (c := raw X m)
      ((nativeMayMixedRankBareEvaluation X m s colour a b).app (op ⦋q⦌) ((eComp SSet.{0} a c b).app (op ⦋q⦌) (x,y)))
      ((lvlMap (mayCotensorMixedSourceOperator colour c b y)).map
        ((nativeMaySubdividedSmallLabelChain X m laws s).map (homOfLE hac))) =
    lcomp q (a := bareSource X m s a) (b := bareSource X m s c) (c := raw X m)
      ((nativeMayMixedGapConstantSource X m s a c hac).app (op ⦋q⦌) x)
      ((nativeMayMixedRankBareEvaluation X m s colour c b).app (op ⦋q⦌) y)

private theorem assemble {C : Type*} [Category* C] {A B D : C} (u : A ⟶ D) (coef h g : D ⟶ D)
    (s : A ⟶ B) (v : B ⟶ D) (hh : h = coef ≫ g) (hv : u ≫ coef = s ≫ v) :
    u ≫ h = s ≫ v ≫ g := by rw [hh, ← Category.assoc, hv, Category.assoc]

private theorem assembleHom {O : Type 1} [EnrichedCategory SSet.{0} O] {A B D : O} {K L T : SSet.{0}}
    (μ : K ⊗ L ⟶ T) (e : T ⟶ (A ⟶[SSet.{0}] D)) (h : T ⟶ (D ⟶[SSet.{0}] D))
    (src : K ⟶ (A ⟶[SSet.{0}] B)) (v : L ⟶ (B ⟶[SSet.{0}] D)) (g : L ⟶ (D ⟶[SSet.{0}] D))
    (coef : ∀ q, L _⦋q⦌ → (D ⟶[SSet.{0}] D) _⦋q⦌)
    (hh : ∀ q x y, h.app (op ⦋q⦌) (μ.app (op ⦋q⦌) (x,y)) =
      lcomp q (a := D) (b := D) (c := D) (coef q y) (g.app (op ⦋q⦌) y))
    (hv : ∀ q x y, lcomp q (a := A) (b := D) (c := D) (e.app (op ⦋q⦌) (μ.app (op ⦋q⦌) (x,y))) (coef q y) =
      lcomp q (a := A) (b := B) (c := D) (src.app (op ⦋q⦌) x) (v.app (op ⦋q⦌) y)) :
    μ ≫ lift e h ≫ eComp SSet.{0} A D D =
      (src ⊗ₘ (lift v g ≫ eComp SSet.{0} B D D)) ≫ eComp SSet.{0} A B D := by
  refine NatTrans.ext (funext fun U => ConcreteCategory.hom_ext _ _ fun w => ?_)
  obtain ⟨⟨q⟩⟩ := U
  obtain ⟨x,y⟩ := w
  exact assemble (C := Lvl O q) (A := ⟨A⟩) (B := ⟨B⟩) (D := ⟨D⟩)
    _ _ _ _ _ _ (hh q x y) (hv q x y)

private theorem labelSplit {O : Type 1} [EnrichedCategory SSet.{0} O] {n q : ℕ}
    (C : ComposableArrows (Lvl O n) n) (colour : Fin (n+1) →o Fin 2) (a c b : Binerve.T.{0} n)
    (hac : a.as ≤ c.as) (hc : colour c.as.down = 0)
    (x : (a ⟶[SSet.{0}] c) _⦋q⦌) (y : (c ⟶[SSet.{0}] b) _⦋q⦌) :
    (mayCotensorMixedThetaMap colour a b ≫ (phi C).map a.as b.as).app (op ⦋q⦌) ((eComp SSet.{0} a c b).app (op ⦋q⦌) (x,y)) =
      lcomp q (a := (C.obj a.as.down).as) (b := (C.obj c.as.down).as) (c := (C.obj b.as.down).as)
        ((lvlMap (mayCotensorMixedSourceOperator colour c b y)).map (C.map (homOfLE hac)))
        ((mayCotensorMixedThetaMap colour c b ≫ (phi C).map c.as b.as).app (op ⦋q⦌) y) :=
  mayCotensorMixedThetaMap_comp_source_phiApp C colour a c b hc x y

set_option maxHeartbeats 1200000 in
theorem nativeMayMixedRankBareGapHom_comp_source_of_evaluation {n : ℕ} (laws : RankLaws X m)
    (s : RankChain X m n) (colour : Fin (n+1) →o Fin 2) (a c b : Binerve.T.{0} n)
    (hac : a.as ≤ c.as) (hc : colour c.as.down = 0)
    (he : NativeMayMixedGapSourceEvaluation X m laws s colour a c b hac) :
    eComp SSet.{0} a c b ≫ nativeMayMixedRankBareGapHom X m laws s colour a b =
      (nativeMayMixedGapConstantSource X m s a c hac ⊗ₘ nativeMayMixedRankBareGapHom X m laws s colour c b) ≫
        eComp SSet.{0} (bareSource X m s a) (bareSource X m s c) (raw X m) := by
  unfold nativeMayMixedRankBareGapHom
  apply assembleHom (O := NativeCofSpectrum) (A := bareSource X m s a)
    (B := bareSource X m s c) (D := raw X m) (eComp SSet.{0} a c b)
    (nativeMayMixedRankBareEvaluation X m s colour a b) (nativeMayMixedRankGapLabels X m laws s colour a b)
    (nativeMayMixedGapConstantSource X m s a c hac) (nativeMayMixedRankBareEvaluation X m s colour c b)
    (nativeMayMixedRankGapLabels X m laws s colour c b) (fun q y => (lvlMap (mayCotensorMixedSourceOperator colour c b y)).map
      ((nativeMaySubdividedSmallLabelChain X m laws s).map (homOfLE hac)))
  · intro q x y
    unfold nativeMayMixedRankGapLabels
    exact labelSplit (nativeMaySubdividedSmallLabelChain X m laws s) colour a c b hac hc x y
  · exact he

end StableAdams.EvenPicardSpectrum.MayRectification
