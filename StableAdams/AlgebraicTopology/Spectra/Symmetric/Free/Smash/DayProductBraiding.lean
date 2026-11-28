module

public import StableAdams.AlgebraicTopology.Spectra.Symmetric.Tensor.Basic
import Mathlib.Algebra.Order.Algebra
import Mathlib.Data.EReal.Operations
import Mathlib.Geometry.Convex.ConvexSpace.Defs
import Mathlib.Tactic.Lemma
import Mathlib.Topology.MetricSpace.Bounded
import StableAdams.AlgebraicTopology.Spectra.Symmetric.SuspensionSpectrum.Adjunction

@[expose] public section

/-!
# The symmetry of the Day product of free symmetric sequences

`freeTensorIso a b B K : F_a B ⊗ F_b K ≅ F_{a+b}(B ∧ K)` (Topology). The symmetry
`β : F_a B ⊗ F_b K ⟶ F_b K ⊗ F_a B` followed by `freeTensorIso b a K B` is computed on the generator:

* **`freeTensorHomEquiv_braid`**: its value on the generator is the label swap `β_{B,K}` followed by the
  generator of `F_{b+a}(K ∧ B)` moved by the block permutation `β_{𝔪 b, 𝔪 a} : b + a ⟶ a + b`
  (Day `η_app_comp_braiding_hom_natTrans_app`, naturality of `freeTensorIso`, `freeTensorIso_spec`).
-/

open CategoryTheory MonoidalCategory Limits

noncomputable section

namespace StableAdams.ConnectiveComplexKTheory.SymStab.FreeBraid

open StableAdams.AlgebraicPermutativeCategories.SimplicialSymmetricSpectra StableAdams.SectionedFibrationClassification.SymSp
open scoped DayFunctor MonoidalCategory.ExternalProduct

local notation "𝔪" => FiniteBijection.mk

/-- The generator of `F_n K`. -/
abbrev gen (n : ℕ) (K : PointedSSet.{0}) : K ⟶ ((seqFree n).obj K).functor.obj (𝔪 n) :=
  Sigma.ι (fun _ : 𝔪 n ⟶ 𝔪 n => K) (𝟙 _)

lemma homEquiv_id (n : ℕ) (K : PointedSSet.{0}) :
    (seqFreeCorep n K).homEquiv (𝟙 _) = gen n K := by
  change (seqFreeAdj n).homEquiv _ _ (𝟙 _) = _
  rw [Adjunction.homEquiv_unit, CategoryTheory.Functor.map_id, seqFreeAdj_unit_app]
  exact Category.comp_id _

/-- The generator through `freeTensorIso`. -/
lemma genPair_hom (a b : ℕ) (B K : PointedSSet.{0}) :
    genPair a b B K ≫ (DayFunctor.η _ _).app (𝔪 a, 𝔪 b) ≫
      (freeTensorIso a b B K).hom.natTrans.app (𝔪 a ⊗ 𝔪 b) = gen (a + b) (B ⊗ K) := by
  have h := freeTensorIso_spec a b B K
  rw [freeTensorHomEquiv_apply', homEquiv_id] at h
  exact h

lemma genPair_braid (a b : ℕ) (B K : PointedSSet.{0}) :
    genPair a b B K ≫ (β_ _ _).hom = (β_ B K).hom ≫ genPair b a K B :=
  BraidedCategory.braiding_naturality _ _

/-- **The symmetry of free sequences on the generator.** -/
theorem freeTensorHomEquiv_braid (a b : ℕ) (B K : PointedSSet.{0}) :
    freeTensorHomEquiv a b B K _ ((β_ (fX a B) (fY b K)).hom ≫ (freeTensorIso b a K B).hom) =
      (β_ B K).hom ≫ gen (b + a) (K ⊗ B) ≫
        ((seqFree (b + a)).obj (K ⊗ B)).functor.map (β_ (𝔪 b) (𝔪 a)).hom := by
  rw [freeTensorHomEquiv_apply']
  simp only [DayFunctor.comp_natTrans, NatTrans.comp_app]
  have hη := DayFunctor.η_app_comp_braiding_hom_natTrans_app (fX a B) (fY b K) (𝔪 a) (𝔪 b)
  have hn := (freeTensorIso b a K B).hom.natTrans.naturality (β_ (𝔪 b) (𝔪 a)).hom
  rw [reassoc_of% hη, hn, ← Category.assoc (genPair a b B K), genPair_braid, Category.assoc,
    reassoc_of% (genPair_hom b a K B)]

/-- The block-swap map `F_{a+b}(B ∧ K) ⟶ F_{b+a}(K ∧ B)`: the label swap, with the generator moved by the
block permutation `β_{𝔪 b, 𝔪 a}`. -/
def blockSwap (a b : ℕ) (B K : PointedSSet.{0}) :
    (seqFree (a + b)).obj (B ⊗ K) ⟶ (seqFree (b + a)).obj (K ⊗ B) :=
  ((seqFreeAdj (a + b)).homEquiv _ _).symm
    ((β_ B K).hom ≫ gen (b + a) (K ⊗ B) ≫
      ((seqFree (b + a)).obj (K ⊗ B)).functor.map (β_ (𝔪 b) (𝔪 a)).hom)

lemma gen_comp_app (n : ℕ) (K : PointedSSet.{0}) {H : SymmetricSequence.{0}} (ψ : (seqFree n).obj K ⟶ H) :
    gen n K ≫ ψ.natTrans.app (𝔪 n) = (seqFreeAdj n).homEquiv _ _ ψ := by
  rw [Adjunction.homEquiv_unit, seqFreeAdj_unit_app]
  rfl

/-- The block swap on the generator. -/
lemma gen_blockSwap (a b : ℕ) (B K : PointedSSet.{0}) :
    gen (a + b) (B ⊗ K) ≫ (blockSwap a b B K).natTrans.app (𝔪 (a + b)) =
      (β_ B K).hom ≫ gen (b + a) (K ⊗ B) ≫
        ((seqFree (b + a)).obj (K ⊗ B)).functor.map (β_ (𝔪 b) (𝔪 a)).hom := by
  rw [gen_comp_app, blockSwap, Equiv.apply_symm_apply]
  rfl

/-- **The symmetry of free sequences is the block swap.** -/
theorem braid_freeTensorIso (a b : ℕ) (B K : PointedSSet.{0}) :
    (β_ (fX a B) (fY b K)).hom ≫ (freeTensorIso b a K B).hom =
      (freeTensorIso a b B K).hom ≫ blockSwap a b B K := by
  apply (freeTensorCorep a b B K).homEquiv.injective
  change freeTensorHomEquiv a b B K _ _ = freeTensorHomEquiv a b B K _ _
  rw [freeTensorHomEquiv_braid, freeTensorHomEquiv_apply']
  simp only [DayFunctor.comp_natTrans, NatTrans.comp_app]
  rw [reassoc_of% (genPair_hom a b B K)]
  change _ = gen (a + b) (B ⊗ K) ≫ (blockSwap a b B K).natTrans.app (𝔪 (a + b))
  rw [gen_blockSwap]

end StableAdams.ConnectiveComplexKTheory.SymStab.FreeBraid
