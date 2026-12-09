module

public import StableAdams.AlgebraicTopology.KTheory.Connective.RankPi0
public import StableAdams.AlgebraicTopology.KTheory.Connective.GeneralLinearGammaSpace
import StableAdams.AlgebraicTopology.KTheory.Connective.UnitaryInclusionLevelwise
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The dimension of `BGL^top(ℂ)` and the unitary inclusion on `π₀`

For the independent May Γ-space `BGLnat` of `GL(ℂ)` with its actual dimension `dimHom`, and the actual unitary
inclusion `inclΓ : KGeom ⟶ BGLnat` (`incl_rank : inclΓ ≫ dimHom = rankHom`):

* `isPiZeroBij_inclΓ` (levelwise weak equivalence `isLevelWeakEquivalence_inclΓ`),
  **`isPiZeroBij_dimHom`**: the inclusion and the dimension are bijective on the connected
  components of every level.
-/

noncomputable section

open CategoryTheory Limits HomologicalComplex StableAdams.GammaSpaceHomotopyTheory

namespace StableAdams.ConnectiveComplexKTheory.HZ

open StableAdams.ConnectiveComplexKTheory.KGeom StableAdams.ConnectiveComplexKTheory.GammaConnectivity

theorem isPiZeroBij_inclΓ : IsPiZeroBij inclΓ := fun X =>
  (isLevelWeakEquivalence_inclΓ X).bijective_mapπ₀

/-- **The actual dimension is bijective on components of every `BGL(𝐧)`.** -/
theorem isPiZeroBij_dimHom : IsPiZeroBij dimHom := by
  intro X
  have hr := isPiZeroBij_rankHom X
  have hi := isPiZeroBij_inclΓ X
  have hc : SSet.mapπ₀ (PtSSet.toSSet.map (rankHom.hom.app X)) =
      SSet.mapπ₀ (PtSSet.toSSet.map (dimHom.hom.app X)) ∘ SSet.mapπ₀ (PtSSet.toSSet.map (inclΓ.hom.app X)) := by
    funext x
    rw [Function.comp_apply, ← SSet.mapπ₀_comp_apply, ← Functor.map_comp, ← incl_rank]
    rfl
  rw [hc] at hr
  exact (Function.Bijective.of_comp_iff _ hi).1 hr

end StableAdams.ConnectiveComplexKTheory.HZ
