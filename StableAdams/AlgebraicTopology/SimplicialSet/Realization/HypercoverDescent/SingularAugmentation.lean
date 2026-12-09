module

public import StableAdams.AlgebraicTopology.SimplicialSet.Realization.HypercoverDescent.AugmentedRealization
public import StableAdams.AlgebraicTopology.SimplicialObject.GeometricRealization.Bisimplicial.LevelwiseSingular
import StableAdams.AlgebraicTopology.ModelCategory.KanQuillen.ModelStructure
import StableAdams.Topology.Homotopy.WeakHomotopyEquivalence.TwoOutOfThree
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Singular-form descent for augmented simplicial spaces

For a simplicial space `Y : Δᵒᵖ ⥤ TopCat` with augmentation `ε : Y ⟶ const T`:

* `singAug ε : diag (Sing Y) ⟶ Sing T`, `σ ∈ Sing_k(Y_k) ↦ ε_k ∘ σ`. This is the singular form of
  the augmentation, the one that appears in Friedlander's `τ` for each row of a hypercovering;
* `counit_singAug`: on realizations, `counit_T ∘ |singAug ε| = augQ ε ∘ q_Y`, where
  `q_Y : |diag Sing Y| → Q Y` is `qZ`;
* **`isWeak_singAug_iff`**: if `Y` is CGWH and proper (`IsCGWHSimplicial Y`,
  `IsProperSimplicialSpace Y`, the exact hypotheses of `isWeak_qZ`), then
  `singAug ε` is a weak equivalence iff `augQ ε : Q Y → T` is a weak homotopy equivalence.

The thin realization `Q` is homotopically meaningful only for proper spaces; the singular form
`singAug` needs no hypothesis to state.
-/

noncomputable section

universe u

open CategoryTheory Opposite Simplicial

namespace StableAdams.EtaleHomotopyType

namespace SingDescent

open StableAdams.SimplicialSpaceRealization StableAdams.GammaSpaceHomotopyTheory.Bisimplicial AugRealization

variable {Y : SimplexCategoryᵒᵖ ⥤ TopCat.{u}} {T : TopCat.{u}}
  (ε : Y ⟶ (Functor.const SimplexCategoryᵒᵖ).obj T)

/-- **The singular augmentation** `diag (Sing Y) ⟶ Sing T`. -/
def singAug : diag.obj (Y ⋙ TopCat.toSSet) ⟶ TopCat.toSSet.obj T where
  app k := (TopCat.toSSet.map (ε.app k)).app k
  naturality k k' θ := by
    change ((TopCat.toSSet.map (Y.map θ)).app k ≫ (TopCat.toSSet.obj (Y.obj k')).map θ) ≫
        (TopCat.toSSet.map (ε.app k')).app k' =
      (TopCat.toSSet.map (ε.app k)).app k ≫ (TopCat.toSSet.obj T).map θ
    rw [Category.assoc, (TopCat.toSSet.map (ε.app k')).naturality θ, ← Category.assoc,
      ← NatTrans.comp_app, ← Functor.map_comp]
    have : Y.map θ ≫ ε.app k' = ε.app k := (ε.naturality θ).trans (Category.comp_id _)
    rw [this]
    rfl

/-- **The realized comparison square.** -/
theorem counit_singAug (z : |diag.obj (Y ⋙ TopCat.toSSet)|) :
    sSetTopAdj.counit.app T (SSet.toTop.map (singAug ε) z) = augQ ε (qZ Y z) := by
  obtain ⟨n, σ, t, rfl⟩ := StableAdams.GammaSpaceHomotopyTheory.RealizationPiZero.exists_simplex z
  rw [StableAdams.GammaSpaceHomotopyTheory.RealizationPiZero.simplex_naturality, counit_simplex, qZ_simplex]
  rfl

/-- **Singular-form descent is `Q`-form descent for proper CGWH simplicial spaces.** -/
theorem isWeak_singAug_iff (hZ : IsCGWHSimplicial Y) (hP : IsProperSimplicialSpace Y) :
    StableAdams.GammaSpaceHomotopyTheory.SSetW.IsWeakEquivalence (singAug ε) ↔
      StableAdams.GammaSpaceHomotopyTheory.IsWeakHomotopyEquivalence (augQ ε) := by
  have hq := isWeak_qZ hZ hP
  have hc := StableAdams.GammaSpaceHomotopyTheory.KanQuillen.isWeakHomotopyEquivalence_counit T
  have heq : (sSetTopAdj.counit.app T).hom.comp (SSet.toTop.map (singAug ε)).hom =
      (augQ ε).comp (qZ Y) := ContinuousMap.ext fun z => counit_singAug ε z
  change StableAdams.GammaSpaceHomotopyTheory.IsWeakHomotopyEquivalence (SSet.toTop.map (singAug ε)).hom ↔ _
  rw [← StableAdams.GammaSpaceHomotopyTheory.IsWeakHomotopyEquivalence.comp_iff_left hc, heq,
    StableAdams.GammaSpaceHomotopyTheory.IsWeakHomotopyEquivalence.comp_iff_right hq]

end SingDescent

end StableAdams.EtaleHomotopyType
