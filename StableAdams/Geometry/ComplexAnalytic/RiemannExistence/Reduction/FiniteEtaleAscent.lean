module

public import StableAdams.Geometry.ComplexAnalytic.RiemannExistence.PuncturedLine.ModerateAlgebraOverBase
public import StableAdams.AlgebraicGeometry.EtaleCohomology.ArtinComparison.DegreeOne.RiemannExistence
public import StableAdams.Geometry.ComplexAnalytic.RiemannExistence.Reduction.NilpotentPointsSpec
import Mathlib.RingTheory.Finiteness.ModuleFinitePresentation
import Mathlib.RingTheory.TotallySplit
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar
import StableAdams.AlgebraicGeometry.Analytification.ComplexPoints.ClosedImmersion
import StableAdams.Topology.Covering.Proper
import StableAdams.Geometry.ComplexAnalytic.RiemannExistence.FullyFaithful.FiniteEtaleCoveringMap
import StableAdams.Geometry.ComplexAnalytic.RiemannExistence.Reduction.FiberwiseDescent
import StableAdams.Geometry.ComplexAnalytic.RiemannExistence.FullyFaithful.ExistsUniqueHom
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Riemann existence ascends along finite étale surjections

* `t2Space_of_isSeparatedMap`, `IsCoveringMap.comp_of_finite`: finite-fibre coverings compose.
* **`riemannExistenceAffine_of_finiteEtale`**: if `Y` is affine of finite type over `ℂ` and satisfies
  `RiemannExistenceAffine`, and `π : Z ⟶ Y` is finite étale surjective, then `Z` satisfies
  `RiemannExistenceAffine`. The covering `E → Pt Z → Pt Y` is algebraized over `Y`, and the map to
  `Pt Z` descends to a `Y`-morphism by full faithfulness.
* `locallyOfFiniteType_specOver_AS`: `specOver (AS S)` is locally of finite type over `Spec ℂ`.
-/

noncomputable section

open Set Topology CategoryTheory AlgebraicGeometry StableAdams.AlgebraicPermutativeCategories

namespace StableAdams.EtaleHomotopyType

namespace Artin

lemma t2Space_of_isSeparatedMap {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] [T2Space Y]
    {f : X → Y} (hf : Continuous f) (hs : IsSeparatedMap f) : T2Space X := by
  refine ⟨fun x y hxy => ?_⟩
  by_cases h : f x = f y
  · exact hs x y h hxy
  · obtain ⟨u, v, hu, hv, hxu, hyv, huv⟩ := t2_separation h
    exact ⟨f ⁻¹' u, f ⁻¹' v, hu.preimage hf, hv.preimage hf, hxu, hyv, huv.preimage f⟩

/-- **Finite-fibre coverings compose.** -/
lemma IsCoveringMap.comp_of_finite {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace Z] [T2Space X] {f : X → Y} {g : Y → Z} (hf : IsCoveringMap f)
    (hg : IsCoveringMap g) (hff : ∀ y, (f ⁻¹' {y}).Finite) (hgf : ∀ z, (g ⁻¹' {z}).Finite) :
    IsCoveringMap (g ∘ f) ∧ ∀ z, ((g ∘ f) ⁻¹' {z}).Finite := by
  have hfin : ∀ z, ((g ∘ f) ⁻¹' {z}).Finite := fun z => by
    refine ((hgf z).biUnion fun y _ => hff y).subset fun x hx => ?_
    exact mem_iUnion₂.2 ⟨f x, hx, rfl⟩
  refine ⟨?_, hfin⟩
  rw [isCoveringMap_iff_isCoveringMapOn_univ]
  refine IsClosedMap.isCoveringMapOn_of_isLocalHomeomorphOn
    ((hg.isClosedMap_of_finite hgf).comp (hf.isClosedMap_of_finite hff)) (fun z _ => hfin z) ?_
  rw [preimage_univ]
  exact (hg.isLocalHomeomorph.comp hf.isLocalHomeomorph).isLocalHomeomorphOn

/-- **Riemann existence ascends along finite étale surjections.** -/
theorem riemannExistenceAffine_of_finiteEtale {Y Z : Over SpecC} [IsAffine Y.left]
    [LocallyOfFiniteType Y.hom] (π : Z ⟶ Y) [IsFinite π.left] [Etale π.left] [Surjective π.left]
    (hY : RiemannExistenceAffine Y) : RiemannExistenceAffine Z := by
  intro E f hcov hsurj hfin
  have : LocallyOfFiniteType Z.hom := by rw [← Over.w π]; infer_instance
  have : IsAffine Z.left := isAffine_of_isAffineHom π.left
  obtain ⟨hπc, hπfin⟩ := finite_etale_isCoveringMap Y Z π
  have hπs : Function.Surjective (ptFunctor.map π) :=
    surjective_Pt_map_of_isFinite Z.hom Y.hom π.left (Over.w π)
  have : T2Space (ptFunctor.obj Z) := t2Space_Pt Z.hom
  have : T2Space E := t2Space_of_isSeparatedMap hcov.continuous hcov.isSeparatedMap
  obtain ⟨hc, hcfin⟩ := IsCoveringMap.comp_of_finite hcov hπc hfin hπfin
  obtain ⟨W, g, hgf, hge, -, e, he⟩ := hY E (f ≫ ptFunctor.map π) hc (hπs.comp hsurj) hcfin
  let σ : ptFunctor.obj W → ptFunctor.obj Z := fun w => f (e w)
  have hσc : Continuous σ := f.hom.continuous.comp e.continuous
  have hσ : ∀ w, ptFunctor.map π (σ w) = ptFunctor.map g w := fun w => he w
  obtain ⟨u, ⟨hu, hua⟩, -⟩ := existsUnique_overHom_of_continuous_affine (Z := Y) g π σ hσc hσ
  have hul : u.left ≫ π.left = g.left := by rw [← Over.comp_left, hu]
  have : IsFinite (u.left ≫ π.left) := by rw [hul]; exact hgf
  have : Etale (u.left ≫ π.left) := by rw [hul]; exact hge
  have hufin : IsFinite u.left := MorphismProperty.of_postcomp (W := @IsFinite) (W' := @IsSeparated)
    u.left π.left inferInstance ‹_›
  have huet : Etale u.left := Etale.of_comp u.left π.left
  have hus : Function.Surjective (ptFunctor.map u) := by
    intro z
    obtain ⟨x, rfl⟩ := hsurj z
    refine ⟨e.symm x, ?_⟩
    rw [hua]
    simp [σ]
  exact ⟨W, u, hufin, huet, surjective_of_surjective_ptFunctor_map u hus, e,
    fun w => (hua w).symm⟩

instance locallyOfFiniteType_specOver_AS (S : Finset ℂ) : LocallyOfFiniteType (specOver (AS S)).hom := by
  change LocallyOfFiniteType (specStr (AS S))
  exact HasRingHomProperty.Spec_iff.2 (RingHom.finiteType_algebraMap.2 inferInstance)

end Artin

end StableAdams.EtaleHomotopyType
