module

public import StableAdams.AlgebraicTopology.Quasicategory.CategoricalEquivalence.FunctorCoreTest
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Categorical equivalences of left fibrations: the categorical test and restriction over the base

* A categorical equivalence in the full functor `∞`-category sense (`JInv.IsCatEquivJ`) between
  quasicategories satisfies the core test `CET.T3` (and hence `CET.T2`): restrict the
  `J`-homotopies of the precomposition maps to the cores and then to `Δ[1] ⊆ J`.
* For left fibrations `p : E → N B`, `q : F → N B`, `r : D → N B` and a map `f : E → F` over `N B`
  satisfying the core test, restriction `f^* : Map_{NB}(F, D) → Map_{NB}(E, D)` is a weak
  equivalence: it is the map of strict fibers of the Kan fibrations
  `𝓕(F, D) → 𝓕(F, N B)`, `𝓕(E, D) → 𝓕(E, N B)` over the points `q`, `p`.
-/

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonoidalClosed Simplicial Opposite

namespace StableAdams.SectionedFibrationClassification

universe u

namespace CatLF

open SSet SSet.modelCategoryQuillen QCat StableAdams.SectionedFibrationClassification.Core CTest CET SimpWeak FunComplex

/-- **`IsCatEquivJ` gives the core test.** -/
theorem t3_of_isCatEquivJ {X Y : SSet.{u}} [X.Quasicategory] [Y.Quasicategory] (f : X ⟶ Y)
    (h : JInv.IsCatEquivJ f) : T3 f := by
  intro D _
  obtain ⟨g', ⟨A⟩, ⟨B⟩⟩ := h D
  have h1 := simpHom_of_J (coreJHom A)
  have h2 := simpHom_of_J (coreJHom B)
  rw [coreMap_comp, coreMap_id] at h1 h2
  exact (simplicial_homotopy_equivalence_weak (CoreRes.cr D f) (coreMap g') h1 h2).1

theorem t2_of_isCatEquivJ {X Y : SSet.{u}} [X.Quasicategory] [Y.Quasicategory] (f : X ⟶ Y)
    (h : JInv.IsCatEquivJ f) : T2 f :=
  t4_t2 f (t3_t4 f (t3_of_isCatEquivJ f h))

/-! ### Restriction over the base as a map of strict fibers of core fibrations -/

end CatLF

end StableAdams.SectionedFibrationClassification
