module

public import StableAdams.AlgebraicTopology.Picard.PLocal.FiberMappingSpace
public import StableAdams.AlgebraicTopology.Picard.FundamentalGroup.LoopEdge
public import StableAdams.AlgebraicTopology.Quasicategory.HomotopyCategory.LoopClass
public import StableAdams.AlgebraicTopology.Quasicategory.MappingSpace.LeftBaseArrow
public import StableAdams.AlgebraicTopology.Quasicategory.MappingSpace.LeftKanComplex
import Mathlib.Tactic.Lemma
import StableAdams.AlgebraicTopology.Picard.FundamentalGroup.UnitLoopCoordinate
import StableAdams.AlgebraicTopology.Quasicategory.MappingSpace.LoopCoreHomotopyGroup
import StableAdams.AlgebraicTopology.SimplicialSet.KanComplex.HomotopyGroup.WeakEquivalenceBijective
import StableAdams.AlgebraicTopology.Quasicategory.MappingSpace.LeftPinch
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# From the Picard core to `L(Sp, W_{J_p})` on higher homotopy of loop mapping objects

`lmapMap_weak_of_fmapPost`: postcomposition is a weak equivalence on left mapping objects when it is
one on full mapping objects (naturality of the left pinch, `leftPinch_natural`, and
`leftPinch_weq`). With `PicardCore.fibreMap_weak` this gives the actual comparison
`Fp : fibre p ⟶ L(Sp, W_{J_p})` on loop mapping objects, and with `picard_cmp_bijective` the
composite `K_p ⟶ fibre p ⟶ L(Sp, W_{J_p})` is bijective on `π_{n+1}` of loop mapping objects at
the identity loop of every vertex.
-/

open CategoryTheory Simplicial Opposite

universe u

noncomputable section

namespace StableAdams.PLocalStableAdamsConjecture.CoreLMap

open SSet StableAdams.SectionedFibrationClassification StableAdams.SectionedFibrationClassification.Core StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.KanCx StableAdams.PicardFundamentalGroup

theorem lmapMap_weak_of_fmapPost {X Y : SSet.{u}} [X.Quasicategory] [Y.Quasicategory] (f : X ⟶ Y)
    (x z : X _⦋0⦌) (h : SSetW.IsWeakEquivalence (CoherentMapRes.fmapPost f x z)) :
    SSetW.IsWeakEquivalence (NLMap.lmapMap f x z) := by
  have hn := SliceIface.leftPinch_natural x z f
  have h1 : SSetW.IsWeakEquivalence (NLMap.lmapMap f x z ≫ SliceIface.leftPinch _ _) := by
    rw [← hn]
    exact SSetW.IsWeakEquivalence.comp (SliceIface.leftPinch_weq x z) h
  exact SSetW.IsWeakEquivalence.of_comp_left (SliceIface.leftPinch_weq _ _) h1

lemma lmapMap_comp {X Y Z : SSet.{u}} (f : X ⟶ Y) (g : Y ⟶ Z) (x z : X _⦋0⦌) :
    NLMap.lmapMap (f ≫ g) x z = NLMap.lmapMap f x z ≫ NLMap.lmapMap g (f.app _ x) (f.app _ z) := rfl

attribute [local instance] Core.LMap_kanComplex

variable (p : ℕ)

instance fibreQ : (StableAdams.AlgebraicPermutativeCategories.PicardCore.fibre p).Quasicategory :=
  StableAdams.PicardFundamentalGroup.fibQ (StableAdams.AlgebraicPermutativeCategories.PicardCore.pres p) (StableAdams.AlgebraicPermutativeCategories.PicardCore.pres_monoidal p)

/-- **`Fp` on loop mapping objects is a weak equivalence.** -/
theorem fibre_lmap_weak (a b : (StableAdams.AlgebraicPermutativeCategories.PicardCore.fibre p) _⦋0⦌) :
    SSetW.IsWeakEquivalence (NLMap.lmapMap (StableAdams.AlgebraicPermutativeCategories.PicardCore.Fp p) a b) :=
  lmapMap_weak_of_fmapPost _ a b (StableAdams.AlgebraicPermutativeCategories.PicardCore.fibreMap_weak p a b)

/-- The comparison `K_p ⟶ L(Sp, W_{J_p})`. -/
abbrev toLL : (K (StableAdams.AlgebraicPermutativeCategories.PicardCore.pres p) (StableAdams.AlgebraicPermutativeCategories.PicardCore.pres_monoidal p)) ⟶
    StableAdams.GammaSpaceHomotopyTheory.LocalizedFunctorJHomotopy.LL (StableAdams.ConnectiveComplexKTheory.SymStab.WJp p) :=
  coreIncl (S := StableAdams.PicardGammaSpace.InvertibleFiberCore.invertibleFull (StableAdams.AlgebraicPermutativeCategories.PicardCore.pres p)
    (StableAdams.AlgebraicPermutativeCategories.PicardCore.pres_monoidal p)) ≫ StableAdams.AlgebraicPermutativeCategories.PicardCore.Fp p

/-- **Link 1+2.** For every vertex `y` of the Picard core, `K_p ⟶ L(Sp, W_{J_p})` is bijective on
`π_{n+1}` of loop mapping objects at the identity loop. -/
theorem picard_LL_bijective
    (y : (K (StableAdams.AlgebraicPermutativeCategories.PicardCore.pres p) (StableAdams.AlgebraicPermutativeCategories.PicardCore.pres_monoidal p)) _⦋0⦌)
    (n : ℕ) :
    haveI : KanComplex (Core.LMap (X := (core (StableAdams.PicardGammaSpace.InvertibleFiberCore.invertibleFull
      (StableAdams.AlgebraicPermutativeCategories.PicardCore.pres p) (StableAdams.AlgebraicPermutativeCategories.PicardCore.pres_monoidal p) :
        SSet.{1}) : SSet.{1})) y y) := Core.LMap_kanComplex y y
    haveI := Core.LMap_kanComplex ((toLL p).app _ y) ((toLL p).app _ y)
    Function.Bijective (mapπ (NLMap.lmapMap (toLL p) y y) rfl :
      π _ (n + 1) (ofPt (K := (core (StableAdams.PicardGammaSpace.InvertibleFiberCore.invertibleFull
        (StableAdams.AlgebraicPermutativeCategories.PicardCore.pres p) (StableAdams.AlgebraicPermutativeCategories.PicardCore.pres_monoidal p) :
          SSet.{1}) : SSet.{1})) y RelativeMorphism.const) → π _ (n + 1) _) := by
  haveI : KanComplex (Core.LMap (X := (core (StableAdams.PicardGammaSpace.InvertibleFiberCore.invertibleFull
    (StableAdams.AlgebraicPermutativeCategories.PicardCore.pres p) (StableAdams.AlgebraicPermutativeCategories.PicardCore.pres_monoidal p) :
      SSet.{1}) : SSet.{1})) y y) := Core.LMap_kanComplex y y
  have h1 := picard_cmp_bijective (StableAdams.AlgebraicPermutativeCategories.PicardCore.pres p)
    (StableAdams.AlgebraicPermutativeCategories.PicardCore.pres_monoidal p) y n
  haveI := Core.LMap_kanComplex
    ((coreIncl (S := StableAdams.PicardGammaSpace.InvertibleFiberCore.invertibleFull (StableAdams.AlgebraicPermutativeCategories.PicardCore.pres p)
      (StableAdams.AlgebraicPermutativeCategories.PicardCore.pres_monoidal p))).app _ y)
    ((coreIncl (S := StableAdams.PicardGammaSpace.InvertibleFiberCore.invertibleFull (StableAdams.AlgebraicPermutativeCategories.PicardCore.pres p)
      (StableAdams.AlgebraicPermutativeCategories.PicardCore.pres_monoidal p))).app _ y)
  haveI := Core.LMap_kanComplex ((toLL p).app _ y) ((toLL p).app _ y)
  have h2 := StableAdams.PLocalStableAdamsConjecture.WeakPi.bijective_mapπ_of_weak _
    (fibre_lmap_weak p _ _) ((cmp (S := StableAdams.PicardGammaSpace.InvertibleFiberCore.invertibleFull
      (StableAdams.AlgebraicPermutativeCategories.PicardCore.pres p) (StableAdams.AlgebraicPermutativeCategories.PicardCore.pres_monoidal p)) y).app _
        (ofPt y RelativeMorphism.const)) n
  have hc : (mapπ (NLMap.lmapMap (toLL p) y y) rfl : π _ (n + 1) (ofPt (K := (core (StableAdams.PicardGammaSpace.InvertibleFiberCore.invertibleFull
        (StableAdams.AlgebraicPermutativeCategories.PicardCore.pres p) (StableAdams.AlgebraicPermutativeCategories.PicardCore.pres_monoidal p) :
          SSet.{1}) : SSet.{1})) y RelativeMorphism.const) → _) =
      mapπ (NLMap.lmapMap (StableAdams.AlgebraicPermutativeCategories.PicardCore.Fp p) _ _) rfl ∘ mapπ (cmp y) rfl := by
    funext α
    obtain ⟨q, rfl⟩ := π.mk_surjective α
    rfl
  rw [hc]
  exact h2.comp h1

end StableAdams.PLocalStableAdamsConjecture.CoreLMap
