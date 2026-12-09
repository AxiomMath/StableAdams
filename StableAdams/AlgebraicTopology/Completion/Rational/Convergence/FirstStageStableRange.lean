module

public import StableAdams.AlgebraicTopology.SimplicialModule.HomotopyGroup.HurewiczSurjective
public import StableAdams.AlgebraicTopology.Completion.StableRange.Kernel
public import StableAdams.AlgebraicTopology.Completion.StableRange.MiddleRangeCharZero
public import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Rational Hurewicz surjectivity in the stable range

`epi_homologyMap_jW_comp_stable`: let `W` be a simplicial set with a vertex `w₀`, `N` a simplicial
`ULift ℚ`-module with `H_k(N) = 0` for `k ≤ c`, and `ψ : KMod Qu W ⟶ N` a map that is surjective on
Moore homology in a degree `m` with `1 ≤ m ≤ 2c + 1`. Then `w ↦ ψ([w] - [w₀])`
(`jW W w₀ ≫ Umap ψ`) is onto on `H_m(−; ℚ)`.

This is a statement for `ULift ℚ` coefficients (characteristic zero).
-/

open CategoryTheory Limits Simplicial Opposite AlgebraicTopology HomotopicalAlgebra

universe u

noncomputable section

namespace StableAdams.ArithmeticFractureSquare.BKCompleteness.StageTwo

open SSet SSet.modelCategoryQuillen StableAdams.GammaSpaceHomotopyTheory StableAdams.ArithmeticFractureSquare.SimplicialModel
 StableAdams.ArithmeticFractureSquare.Reedy.AffineResolution StableAdams.ArithmeticFractureSquare.Affine
  StableAdams.ArithmeticFractureSquare.MonadResolution StableAdams.ArithmeticFractureSquare.BKRational StableAdams.ArithmeticFractureSquare.Totalization
  StableAdams.ArithmeticFractureSquare.SimplicialModel.AffineFree StableAdams.ArithmeticFractureSquare.SphereDegree StableAdams.ArithmeticFractureSquare.BKCompleteness
  StableAdams.ArithmeticFractureSquare.BKCompleteness.StableRange StableAdams.ArithmeticFractureSquare.BKCompleteness.ProConvergence
 StableAdams.ArithmeticFractureSquare.BKCompleteness.Base

/-- **Rational Hurewicz surjectivity in the stable range.** -/
theorem epi_homologyMap_jW_comp_stable (W : SSet.{u}) (w₀ : W _⦋0⦌)
    (N : SimplicialObject (ModuleCat.{u} Qu.{u})) (c : ℕ)
    (hN : ∀ k ≤ c, Subsingleton ((moore N).homology k))
    (ψ : KMod Qu.{u} W ⟶ N) (m : ℕ) (hm1 : 1 ≤ m) (hm : m ≤ 2 * c + 1)
    (hψ : Function.Surjective (HM ψ m)) :
    Epi (SSet.homologyMap (jW W w₀ ≫ Umap ψ) (ModuleCat.of Qu.{u} Qu.{u}) m) := by
  obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
  apply epi_homologyMap_of_epi_moore_V Qu.{u} (jW W w₀ ≫ Umap ψ) (zeroV N) (m' + 1) (by omega)
  rw [ModuleCat.epi_iff_surjective]
  have heps : Function.Injective (HM (eps N) (m' + 1)) :=
    eps_injective_of_succ N m' ((stableRange_Qu c N hN).2 (m' + 1) hm)
  have hcomp : ∀ x, HM (eps N) (m' + 1)
      (HM (Vmap Qu.{u} (jW W w₀ ≫ Umap ψ)) (m' + 1) x) =
      HM ψ (m' + 1) (HM (kvIso W).hom (m' + 1) x) := by
    intro x
    have := congrArg (fun f => (HomologicalComplex.homologyMap
      ((normalizedMooreComplex (ModuleCat.{u} Qu.{u})).map f) (m' + 1)).hom x)
      (eps_Vmap_jW W w₀ N ψ)
    simpa only [Functor.map_comp, HomologicalComplex.homologyMap_comp, ModuleCat.hom_comp,
      LinearMap.comp_apply] using this
  have hkv : Function.Bijective (HM (kvIso W).hom (m' + 1)) := by
    have : IsIso (HomologicalComplex.homologyMap
        ((normalizedMooreComplex (ModuleCat.{u} Qu.{u})).map (kvIso W).hom) (m' + 1)) :=
      inferInstance
    exact (ConcreteCategory.bijective_of_isIso _)
  intro t
  obtain ⟨s, hs⟩ := hψ (HM (eps N) (m' + 1) t)
  obtain ⟨s', rfl⟩ := hkv.2 s
  refine ⟨s', heps ?_⟩
  rw [hcomp, hs]

variable (Y : SSet.{u}) (y₀ : Y _⦋0⦌) {c : ℕ} (hc : 1 ≤ c)
  (hY : ∀ k ≤ c, Subsingleton ((moore (V Qu.{u} Y)).homology k))
include y₀ hc hY

end StableAdams.ArithmeticFractureSquare.BKCompleteness.StageTwo
