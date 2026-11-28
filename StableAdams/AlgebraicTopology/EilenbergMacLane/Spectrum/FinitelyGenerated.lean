module

public import Mathlib.RingTheory.Noetherian.Defs
public import StableAdams.AlgebraicTopology.EilenbergMacLane.Spectrum.LoopModule
import Mathlib.RingTheory.RegularLocalRing.Defs
import StableAdams.AlgebraicTopology.EilenbergMacLane.Spectrum.LoopModuleHomology
import StableAdams.AlgebraicTopology.EilenbergMacLane.Spectrum.Suspension.StructureMapSplitMono
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The curried structure map of `HM` on homology, for finitely generated `M`

* `bijective_of_isSplitMono_noetherian`: a split monomorphism between two groups isomorphic to a Noetherian
  `ℤ`-module is bijective (a surjective endomorphism of a Noetherian module is injective);
* `bijective_homologyMap_curryMod_fg`: for `M` finitely generated, the curried structure map
  `curryMod M (k + 1)` is bijective on `H_{k+1}` of the normalized Moore complexes.
-/

noncomputable section

open CategoryTheory Limits Opposite Simplicial AlgebraicTopology HomologicalComplex

namespace StableAdams.ConnectiveComplexKTheory.HZ

open StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.MonoidGamma StableAdams.GammaSpaceHomotopyTheory.Spectrum StableAdams.ArithmeticFractureSquare.SimplicialModel

/-- **A split monomorphism between groups isomorphic to a Noetherian `ℤ`-module is bijective.** -/
theorem bijective_of_isSplitMono_noetherian {M : Type} [AddCommGroup M] [IsNoetherian ℤ M]
    {A B : ModuleCat.{0} ℤ} (f : A ⟶ B) [IsSplitMono f] (eA : A ≃+ M) (eB : B ≃+ M) :
    Function.Bijective f.hom := by
  let r := retraction f
  have hr : ∀ a, r.hom (f.hom a) = a := fun a => by
    change (f ≫ r).hom a = a
    rw [IsSplitMono.id]; rfl
  have hrs : Function.Surjective r.hom := fun a => ⟨f.hom a, hr a⟩
  let g : M →ₗ[ℤ] M := (eA.toAddMonoidHom.comp (r.hom.toAddMonoidHom.comp eB.symm.toAddMonoidHom)).toIntLinearMap
  have hgs : Function.Surjective g := by
    intro m
    obtain ⟨b, hb⟩ := hrs (eA.symm m)
    exact ⟨eB b, by simp [g, hb]⟩
  have hgi := IsNoetherian.injective_of_surjective_endomorphism g hgs
  have hri : Function.Injective r.hom := by
    intro b b' h
    have h1 : g (eB b) = g (eB b') := by simp [g, h]
    exact eB.injective (hgi h1)
  refine ⟨fun a a' h => by rw [← hr a, ← hr a', h], fun b => ⟨r.hom b, hri (hr (r.hom b))⟩⟩

variable (M : Type) [AddCommGroup M] [Module.Finite ℤ M]

/-- **`H_{k+1}(N(curryMod M (k+1)))` is bijective for finitely generated `M`.** -/
theorem bijective_homologyMap_curryMod_fg (k : ℕ) :
    Function.Bijective (homologyMap ((normalizedMooreComplex _).map (curryMod M (k + 1))) (k + 1)).hom :=
  bijective_of_isSplitMono_noetherian _ (mooreValueEquiv M (k + 1)) (loopValueEquiv M k)

end StableAdams.ConnectiveComplexKTheory.HZ
