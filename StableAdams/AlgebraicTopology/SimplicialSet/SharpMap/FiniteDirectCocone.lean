module

public import StableAdams.AlgebraicTopology.SimplicialSet.SharpMap.Defs
public import StableAdams.AlgebraicTopology.SimplicialSet.WeakHomotopyEquivalence.MonoGluing
public import StableAdams.AlgebraicTopology.HomotopyLimit.HomotopyPullback.Basic
import Mathlib.Tactic.Lemma
import StableAdams.AlgebraicTopology.SimplicialSet.SharpMap.FiniteDirectGluing
import StableAdams.AlgebraicTopology.SimplicialSet.SharpMap.SpanBaseComparison
import StableAdams.AlgebraicTopology.HomotopyLimit.HomotopyPullback.SimplicialSet
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Finite direct gluing and base comparison for arbitrary colimit cocones

Restatements of `DegreewiseHammockInvariance.simplicial_sharp_finite_direct_gluing` and
`MappingComplexComponents.simplicial_finite_cofibrant_base_comparison` for any colimit cocones (not only the chosen
colimits), so that they apply to the actual objects of the skeletal presentation.
-/

open CategoryTheory Limits MorphismProperty HomotopicalAlgebra

universe u

namespace StableAdams.GammaSpaceHomotopyTheory.StrongCotensorPrefixRefinement

open StableAdams.GammaSpaceHomotopyTheory.ProperModelDerivedPullback StableAdams.GammaSpaceHomotopyTheory.StrictSequentialSpectrumModel StableAdams.GammaSpaceHomotopyTheory.ReedyFunctorialFactorization.Reedy

attribute [local instance] KanQuillen.modelCategory

variable {J : Type u} [SmallCategory J] [FinCategory J] (deg : J → ℕ)
  (hdeg : ∀ ⦃X Y : J⦄ (g : X ⟶ Y), ¬ identities J g → deg X < deg Y)
  {A B : J ⥤ SSet.{u}} (f : A ⟶ B)
  (hA : ∀ x, Mono (latchMap (SimplicialModelFunctionComplex.directReedy deg hdeg) A x))
  (hB : ∀ x, Mono (latchMap (SimplicialModelFunctionComplex.directReedy deg hdeg) B x))
  {cA : Cocone A} {cB : Cocone B} (hcA : IsColimit cA) (hcB : IsColimit cB)
  (φ : cA.pt ⟶ cB.pt) (hφ : ∀ j, cA.ι.app j ≫ φ = f.app j ≫ cB.ι.app j)

include hφ in
/-- The comparison of the cocone points with the chosen colimits. -/
lemma colimMap_eq_iso :
    (hcA.coconePointUniqueUpToIso (colimit.isColimit A)).hom ≫ colimMap f =
      φ ≫ (hcB.coconePointUniqueUpToIso (colimit.isColimit B)).hom := by
  refine hcA.hom_ext fun j => ?_
  rw [IsColimit.comp_coconePointUniqueUpToIso_hom_assoc, reassoc_of% (hφ j),
    IsColimit.comp_coconePointUniqueUpToIso_hom]
  exact ι_colimMap f j

include hA hB hcA hcB hφ in
/-- **Finite direct gluing**, arbitrary colimit cocones. -/
theorem directGluing (hp : ∀ j, IsSharp (f.app j))
    (hsq : ∀ ⦃j j' : J⦄ (g : j ⟶ j'),
      IsHomotopyCartesian sSetFact (B.map g) (f.app j') (f.app j) (A.map g) (f.naturality g).symm) :
    IsSharp φ ∧ ∀ j, IsHomotopyCartesian sSetFact (cB.ι.app j) φ (f.app j) (cA.ι.app j)
      (hφ j).symm := by
  obtain ⟨h1, h2⟩ := DegreewiseHammockInvariance.simplicial_sharp_finite_direct_gluing deg hdeg f hA hB hp hsq
  set eA := hcA.coconePointUniqueUpToIso (colimit.isColimit A)
  set eB := hcB.coconePointUniqueUpToIso (colimit.isColimit B)
  have e := colimMap_eq_iso f hcA hcB φ hφ
  refine ⟨isSharp_of_iso h1 eA.hom eB.hom e, fun j => ?_⟩
  -- transport the square along `eA`, `eB` on the right column
  have hj := h2 j
  refine (PointedSimplicialSetModel.sSet_isHomotopyCartesian_iff_of_weakEquivalence _ _ _ _ (hφ j).symm
    (colimit.ι B j) (colimMap f) (f.app j) (colimit.ι A j) (ι_colimMap f j).symm (𝟙 _)
    eA.hom eB.hom (𝟙 _) ?_ e.symm ?_ ?_ (SSetW.isWeakEquivalence_id _)
    (SSetW.isWeakEquivalence_of_isIso _) (SSetW.isWeakEquivalence_of_isIso _)
    (SSetW.isWeakEquivalence_id _)).2 hj
  · rw [Category.id_comp]; exact IsColimit.comp_coconePointUniqueUpToIso_hom _ _ j
  · simp
  · rw [Category.id_comp]; exact IsColimit.comp_coconePointUniqueUpToIso_hom _ _ j

include hA hB hcA hcB hφ in
/-- **Finite cofibrant base comparison**, arbitrary colimit cocones. -/
theorem baseCmp {H T : SSet.{u}} (q : H ⟶ T) (hq : IsSharp q)
    (α : A ⟶ (Functor.const J).obj H) (β : B ⟶ (Functor.const J).obj T)
    (hw : ∀ j, f.app j ≫ β.app j = α.app j ≫ q)
    (hsq : ∀ j, IsHomotopyCartesian sSetFact (β.app j) q (f.app j) (α.app j) (hw j))
    (tA : cA.pt ⟶ H) (tB : cB.pt ⟶ T) (htA : ∀ j, cA.ι.app j ≫ tA = α.app j)
    (htB : ∀ j, cB.ι.app j ≫ tB = β.app j) (w : φ ≫ tB = tA ≫ q) :
    IsHomotopyCartesian sSetFact tB q φ tA w := by
  have h := MappingComplexComponents.simplicial_finite_cofibrant_base_comparison q β f α hw deg hdeg hA hB hq hsq
  set eA := hcA.coconePointUniqueUpToIso (colimit.isColimit A)
  set eB := hcB.coconePointUniqueUpToIso (colimit.isColimit B)
  refine hc_of_iso_left h eA.hom eB.hom ?_ (colimMap_eq_iso f hcA hcB φ hφ).symm ?_ w
  · refine hcB.hom_ext fun j => ?_
    rw [IsColimit.comp_coconePointUniqueUpToIso_hom_assoc, htB]
    exact colimit.ι_desc _ _
  · refine hcA.hom_ext fun j => ?_
    rw [IsColimit.comp_coconePointUniqueUpToIso_hom_assoc, htA]
    exact colimit.ι_desc _ _

end StableAdams.GammaSpaceHomotopyTheory.StrongCotensorPrefixRefinement
