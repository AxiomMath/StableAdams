module

public import StableAdams.AlgebraicTopology.SimplicialSet.Realization.SmallSimplices.CechColumn
import Mathlib.SetTheory.ZFC.PSet
import Mathlib.Tactic.Lemma
import StableAdams.AlgebraicTopology.SimplicialSet.Realization.SmallSimplices.CompactlyGeneratedHausdorff
import StableAdams.AlgebraicTopology.SimplicialSet.Realization.SmallSimplices.CounitRetract
import StableAdams.AlgebraicTopology.SimplicialSet.Realization.Hausdorff
import StableAdams.AlgebraicTopology.SimplicialSet.Realization.Product.Homeomorph
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The small-simplex theorem and singular-form Čech descent

* **`isWeak_smallSub`**: for every space `Z` and every open cover `𝒰` of `Z`, the inclusion
  `Sing^𝒰 Z ⟶ Sing Z` of `𝒰`-small singular simplices is a weak equivalence. No separation or
  generation hypothesis on `Z`: `Z` is first replaced by the compactly generated Hausdorff space
  `|Sing Z|` (retract argument `isWeak_smallSub_of_counit`), where the open-cover Čech nerve is
  proper and CGWH (`isWeak_smallSub_of_cgT2`).
* `rowSub_eq_smallSub`: the row subcomplex of simplices with small image in `T` is the small
  subcomplex for the pulled-back family.
* **`isWeak_singAug_cechAug`**: for every continuous map `p : E → T` with local continuous
  sections, the singular augmentation `diag (Sing Č(p)) ⟶ Sing T` of the concrete Čech nerve is a
  weak equivalence. No hypothesis on `E` or `T`; in particular `E` may be non-Hausdorff.
-/

noncomputable section

universe u

open CategoryTheory Opposite Simplicial Set Topology

namespace StableAdams.EtaleHomotopyType

namespace SmallSimplices

open StableAdams.SimplicialSpaceRealization StableAdams.GammaSpaceHomotopyTheory.Bisimplicial SingDescent ConcreteCech

/-- **The small-simplex theorem.** -/
theorem isWeak_smallSub (Z : TopCat.{u}) (𝒰 : Set (Set Z)) (hopen : ∀ U ∈ 𝒰, IsOpen U)
    (hcov : ⋃₀ 𝒰 = univ) : StableAdams.GammaSpaceHomotopyTheory.SSetW.IsWeakEquivalence (smallSub 𝒰).ι := by
  refine isWeak_smallSub_of_counit Z 𝒰 ?_
  have hopen' : ∀ U ∈ pull Z 𝒰, IsOpen U := by
    rintro _ ⟨U, hU, rfl⟩
    exact (hopen U hU).preimage (c Z).hom.continuous
  have hcov' : ⋃₀ pull Z 𝒰 = univ := by
    refine eq_univ_of_forall fun x => ?_
    have : c Z x ∈ ⋃₀ 𝒰 := by rw [hcov]; trivial
    obtain ⟨U, hU, hx⟩ := this
    exact ⟨_, ⟨U, hU, rfl⟩, hx⟩
  exact isWeak_smallSub_of_cgT2 (X := X Z) (pull Z 𝒰) hopen' hcov'

variable {T : TopCat.{u}} {Z : SimplexCategoryᵒᵖ ⥤ TopCat.{u}}
  (ε : Z ⟶ (Functor.const SimplexCategoryᵒᵖ).obj T) (𝒱 : Set (Set T))

/-- The pulled-back family on the `m`-th level. -/
def pullε (m : SimplexCategoryᵒᵖ) : Set (Set (Z.obj m)) := (fun V => ε.app m ⁻¹' V) '' 𝒱

/-- **Small image is smallness for the pulled-back family.** -/
lemma rowSub_eq_smallSub (m : SimplexCategoryᵒᵖ) : rowSub 𝒱 ε m = smallSub (pullε ε 𝒱 m) := by
  refine Subfunctor.ext (funext fun n => ?_)
  ext σ
  constructor
  · rintro ⟨V, hV, h⟩
    exact ⟨_, ⟨V, hV, rfl⟩, fun x => h x⟩
  · rintro ⟨_, ⟨V, hV, rfl⟩, h⟩
    exact ⟨V, hV, fun x => h x⟩

/-- **The row inclusions are weak equivalences** for an open cover. -/
theorem isWeak_rowSub (hopen : ∀ V ∈ 𝒱, IsOpen V) (hcov : ⋃₀ 𝒱 = univ) (m : SimplexCategoryᵒᵖ) :
    StableAdams.GammaSpaceHomotopyTheory.SSetW.IsWeakEquivalence (rowSub 𝒱 ε m).ι := by
  rw [rowSub_eq_smallSub]
  refine isWeak_smallSub (Z.obj m) _ ?_ ?_
  · rintro _ ⟨V, hV, rfl⟩
    exact (hopen V hV).preimage (ε.app m).hom.continuous
  · refine eq_univ_of_forall fun x => ?_
    have : ε.app m x ∈ ⋃₀ 𝒱 := by rw [hcov]; trivial
    obtain ⟨V, hV, hx⟩ := this
    exact ⟨_, ⟨V, hV, rfl⟩, hx⟩

/-- **Singular-form Čech descent for a map with local sections.** -/
theorem isWeak_singAug_cechAug {E T : Type u} [TopologicalSpace E] [TopologicalSpace T]
    (p : C(E, T))
    (hloc : ∀ t : T, ∃ U : Set T, IsOpen U ∧ t ∈ U ∧ ∃ sc : C(U, E), ∀ x : U, p (sc x) = (x : T)) :
    StableAdams.GammaSpaceHomotopyTheory.SSetW.IsWeakEquivalence (singAug (εC p)) := by
  let 𝒱 : Set (Set (TopCat.of T)) := sectionsOf p
  have hsec : ∀ V ∈ 𝒱, ∃ sc : C(V, E), ∀ x, p (sc x) = (x : T) := fun V hV => hV.2
  have hopen : ∀ V ∈ 𝒱, IsOpen V := fun V hV => hV.1
  have hcov : ⋃₀ 𝒱 = univ := by
    refine eq_univ_of_forall fun t => ?_
    obtain ⟨U, hU, ht, sc, hs⟩ := hloc t
    exact ⟨U, ⟨hU, sc, hs⟩, ht⟩
  exact isWeak_singAug_cech_of_small hsec (isWeak_rowSub (εC p) 𝒱 hopen hcov)
    (isWeak_smallSub (TopCat.of T) 𝒱 hopen hcov)

end SmallSimplices

end StableAdams.EtaleHomotopyType
