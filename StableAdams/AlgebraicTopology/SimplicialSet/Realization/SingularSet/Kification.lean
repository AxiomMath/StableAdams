module

public import Mathlib.AlgebraicTopology.SingularSet
public import StableAdams.Topology.Compactness.CompactlyGenerated.Kification
import Mathlib.Algebra.Order.Algebra
import Mathlib.Tactic.Lemma
import StableAdams.AlgebraicTopology.BarConstruction.TwoSided.CGWH.SingularNerve

@[expose] public section

/-!
# Singular complexes do not see kification

For a topological space `Y`, the continuous identity `kY → Y` from its kification (the compactly
generated topology, tests in `CompHaus.{u}`) induces a natural isomorphism `Sing(kY) ≅ Sing(Y)`, which
in each degree is the identity on the underlying functions `Δⁿ_top → Y`: the standard topological
simplex is metrizable, hence compactly generated, so the kification mapping property applies.

`Sing` is Mathlib's `TopCat.toSSet` (`n`-simplices: continuous maps from `stdSimplex ℝ (Fin (n+1))`),
the singular functor of the pinned realization–singular adjunction `sSetTopAdj`.
-/

open CategoryTheory TopologicalSpace Simplicial

namespace StableAdams.SectionedFibrationClassification

namespace SingK

universe u

/-- The kification `kY`: `Y` with its compactly generated topology. -/
def kObj (Y : TopCat.{u}) : TopCat.{u} := @TopCat.of Y (compactlyGenerated.{u} Y)

/-- Kification on maps. -/
def kMap {Y Z : TopCat.{u}} (f : Y ⟶ Z) : kObj Y ⟶ kObj Z :=
  @TopCat.ofHom Y Z (compactlyGenerated.{u} Y) (compactlyGenerated.{u} Z)
    (StableAdams.MatrixPolarDecomposition.TopologyFrontier.kificationMap.{u} f.hom)

/-- The continuous identity `kY → Y`. -/
def kCounit (Y : TopCat.{u}) : kObj Y ⟶ Y :=
  @TopCat.ofHom Y Y (compactlyGenerated.{u} Y) Y.str (@ContinuousMap.mk Y Y (compactlyGenerated.{u} Y) Y.str id
    (StableAdams.MatrixPolarDecomposition.TopologyFrontier.kification_counit.{u} Y))

lemma kCounit_app_fun (Y : TopCat.{u}) (n : SimplexCategoryᵒᵖ) (σ : (TopCat.toSSet.obj (kObj Y)).obj n) :
    ⇑(TopCat.toSSetObjEquiv Y n ((TopCat.toSSet.map (kCounit Y)).app n σ)) =
      ⇑(TopCat.toSSetObjEquiv (kObj Y) n σ) := by
  rw [ContArrowFunctor.toSSetObjEquiv_map_app]
  rfl

lemma bijective_kCounit_app (Y : TopCat.{u}) (n : SimplexCategoryᵒᵖ) :
    Function.Bijective ((TopCat.toSSet.map (kCounit Y)).app n) := by
  constructor
  · intro σ τ h
    apply (TopCat.toSSetObjEquiv (kObj Y) n).injective
    have h' := congrArg (fun x => ⇑(TopCat.toSSetObjEquiv Y n x)) h
    simp only [kCounit_app_fun] at h'
    exact ContinuousMap.ext (congrFun h')
  · intro σ
    let f := TopCat.toSSetObjEquiv Y n σ
    have : MetrizableSpace (Convexity.StdSimplex ℝ (Fin (n.unop.len + 1))) :=
      (Convexity.StdSimplex.isEmbedding_toFun_comp_weights ℝ _).metrizableSpace
    have hf : @Continuous _ (kObj Y) _ (compactlyGenerated.{u} Y) f :=
      (StableAdams.MatrixPolarDecomposition.TopologyFrontier.kification_mapping_iff.{0, u, u} _ Y f).1 f.continuous
    refine ⟨(TopCat.toSSetObjEquiv (kObj Y) n).symm ⟨f, hf⟩, ?_⟩
    apply (TopCat.toSSetObjEquiv Y n).injective
    apply ContinuousMap.ext
    intro x
    exact (congrFun (kCounit_app_fun Y n _) x).trans (by rw [Equiv.apply_symm_apply]; rfl)

instance (Y : TopCat.{u}) : IsIso (TopCat.toSSet.map (kCounit Y)) := by
  have : ∀ n, IsIso ((TopCat.toSSet.map (kCounit Y)).app n) := fun n =>
    (isIso_iff_bijective _).2 (bijective_kCounit_app Y n)
  exact NatIso.isIso_of_isIso_app _

end SingK

end StableAdams.SectionedFibrationClassification
