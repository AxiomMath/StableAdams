module

public import StableAdams.AlgebraicTopology.SimplicialSet.Homology.NormalizedChains.RelativePair
public import StableAdams.AlgebraicTopology.SerreSpectralSequence.FirstPage.SimplexTrivialization.Homology
import Mathlib.Tactic.Lemma
import StableAdams.AlgebraicTopology.SimplicialSet.Homology.NormalizedChains.RelativeHomotopy
import StableAdams.AlgebraicTopology.SerreSpectralSequence.FirstPage.RelativeSimplexProduct.Homology
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Homotopy invariance of normalized relative maps over a base

* `nPairMap_τ₃_congr`, `nPairMap_τ₃_comp`: the map `nPairMap` of normalized relative chains
  induced by a morphism of pairs depends only on the map of total spaces, and is compatible with
  composition.
* `homologyMap_nPairMap_eq_of_homotopy_over`: maps `f₀ f₁ : X ⟶ Y` over a base `Z` that are
  homotopic over `Z` induce the same map on the normalized relative homology of the pairs of
  inverse images of a subcomplex `C ≤ Z`.
* `contractFib F a : (F ⊗ Δ[a]) ⊗ Δ[1] ⟶ F ⊗ Δ[a]`: the contraction of `Δ[a]` onto the vertex `0`
  in the second factor, a homotopy from `(f, t) ↦ (f, 0)` to the identity (`ι₀_contractFib`,
  `ι₁_contractFib`).
-/

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory Simplicial
  HomotopicalAlgebra Opposite

universe u

namespace StableAdams.ArithmeticFractureSquare

namespace SimplicialModel

open SSet SSet.modelCategoryQuillen StableAdams.GammaSpaceHomotopyTheory.KanQuillen StableAdams.ArithmeticFractureSquare.SimplicialFiltration
  StableAdams.ArithmeticFractureSquare.FilteredSpectral

variable (R : Type u) [CommRing R]

/-! ### Generic facts on normalized relative maps -/

section Generic

lemma nPairMap_τ₃_congr {A X B Y : SSet.{u}} {i : A ⟶ X} {j : B ⟶ Y} {g g' : A ⟶ B}
    {f f' : X ⟶ Y} (w : g ≫ j = i ≫ f) (w' : g' ≫ j = i ≫ f') (h : f = f') :
    (nPairMap (R := R) i j g f w).τ₃ = (nPairMap (R := R) i j g' f' w').τ₃ := by
  subst h
  rfl

lemma nPairMap_τ₃_comp {A X B Y C Z : SSet.{u}} (i : A ⟶ X) (j : B ⟶ Y) (k : C ⟶ Z)
    (g : A ⟶ B) (f : X ⟶ Y) (w : g ≫ j = i ≫ f) (g' : B ⟶ C) (f' : Y ⟶ Z)
    (w' : g' ≫ k = j ≫ f') :
    (nPairMap (R := R) i j g f w).τ₃ ≫ (nPairMap (R := R) j k g' f' w').τ₃ =
      (nPairMap (R := R) i k (g ≫ g') (f ≫ f') (by rw [Category.assoc, w', reassoc_of% w])).τ₃ := by
  rw [← cancel_epi (nPairSC R i).g, π_nPairMap_τ₃_assoc, π_nPairMap_τ₃, π_nPairMap_τ₃,
    normalizedChainComplexMap_comp', Category.assoc]

/-- Homotopy invariance for maps over a base `Z`, on the pairs of inverse images of `C ≤ Z`. -/
lemma homologyMap_nPairMap_eq_of_homotopy_over {X Y Z : SSet.{u}} (qX : X ⟶ Z) (qY : Y ⟶ Z)
    (C : Z.Subcomplex) {f₀ f₁ : X ⟶ Y} (hf₀ : f₀ ≫ qY = qX) (hf₁ : f₁ ≫ qY = qX)
    (h : X ⊗ Δ[1] ⟶ Y) (h₀ : ι₀ ≫ h = f₀) (h₁ : ι₁ ≫ h = f₁) (hh : h ≫ qY = fst _ _ ≫ qX)
    (n : ℕ) :
    HomologicalComplex.homologyMap (nPairMap (R := R) (C.preimage qX).ι (C.preimage qY).ι
      (restrictHom f₀ _ _ (preimage_preimage_of_comp f₀ qY qX hf₀ C).ge) f₀
      (restrictHom_ι _ _ _ _)).τ₃ n =
    HomologicalComplex.homologyMap (nPairMap (R := R) (C.preimage qX).ι (C.preimage qY).ι
      (restrictHom f₁ _ _ (preimage_preimage_of_comp f₁ qY qX hf₁ C).ge) f₁
      (restrictHom_ι _ _ _ _)).τ₃ n := by
  have hle : (C.preimage qX).preimage (fst X Δ[1]) ≤ (C.preimage qY).preimage h :=
    le_of_eq ((preimage_preimage_of_comp _ qX _ rfl C).trans
      (preimage_preimage_of_comp h qY _ hh C).symm)
  refine homologyMap_nPairMap_eq_of_homotopy R _ _ _ _
    (restrictHomotopyMap h _ _ hle) ?_ ?_ h h₀ h₁ (restrictHomotopyMap_ι h _ _ hle).symm n
  · rw [← cancel_mono (C.preimage qY).ι, Category.assoc, restrictHomotopyMap_ι, ι₀_comp_assoc,
      h₀, restrictHom_ι]
  · rw [← cancel_mono (C.preimage qY).ι, Category.assoc, restrictHomotopyMap_ι, ι₁_comp_assoc,
      h₁, restrictHom_ι]

end Generic

variable {X X' Y : SSet.{u}} (p : X ⟶ Y) (p' : X' ⟶ Y) (φ : X ⟶ X') (hφ : φ ≫ p' = p)

/-! ### The contraction of `Δ[a]` onto `0` -/

section Contraction

variable (F : SSet.{u}) (a : ℕ)

/-- `(F × Δ[a]) × Δ[1] ⟶ F × Δ[a]`, `((f, t), s) ↦ (f, c(t, s))` for the contraction `c` of
`Δ[a]` onto `0`. -/
noncomputable def contractFib : (F ⊗ Δ[a]) ⊗ Δ[1] ⟶ F ⊗ Δ[a] :=
  (α_ F Δ[a] Δ[1]).hom ≫ F ◁ contractZero a

lemma ι₀_associator : (ι₀ : F ⊗ Δ[a] ⟶ _) ≫ (α_ F Δ[a] Δ[1]).hom = F ◁ ι₀ := by
  ext n ⟨f, t⟩ <;> rfl

lemma ι₁_associator : (ι₁ : F ⊗ Δ[a] ⟶ _) ≫ (α_ F Δ[a] Δ[1]).hom = F ◁ ι₁ := by
  ext n ⟨f, t⟩ <;> rfl

lemma ι₁_contractFib : ι₁ ≫ contractFib F a = 𝟙 _ := by
  rw [contractFib, reassoc_of% ι₁_associator, ← whiskerLeft_comp, ι₁_contractZero,
    MonoidalCategory.whiskerLeft_id]

lemma ι₀_contractFib : ι₀ ≫ contractFib F a = fst _ _ ≫ vtx F a (v0 a) := by
  rw [contractFib, reassoc_of% ι₀_associator, ← whiskerLeft_comp, ι₀_contractZero]
  ext : 1
  · rw [whiskerLeft_fst, Category.assoc, vtx_fst, Category.comp_id]
  · rw [whiskerLeft_snd, Category.assoc, vtx_snd, comp_const, comp_const]

end Contraction

variable [Fibration p] [Fibration p']

end SimplicialModel

end StableAdams.ArithmeticFractureSquare
