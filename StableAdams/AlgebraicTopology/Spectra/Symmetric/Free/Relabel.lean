module

public import StableAdams.AlgebraicTopology.Spectra.Symmetric.Free.Smash.DayProductBraiding
public import StableAdams.AlgebraicTopology.Spectra.Symmetric.Free.Smash.Generator
import Mathlib.Tactic.Lemma
import StableAdams.AlgebraicTopology.Spectra.Symmetric.Free.SuspensionShift.WhiskerFreeSphere
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Relabelling maps of free symmetric sequences and the block swap

* `relabel σ K : F_n K ⟶ F_m K` for `σ : 𝔪 m ⟶ 𝔪 n`: the free map whose value on the generator is the
  generator of `F_m K` moved by `σ` (`gen_relabel`);
* **`blockSwap_eq`**: `blockSwap a b B K = F_{a+b}(β_{B,K}) ≫ relabel β_{𝔪 b,𝔪 a}`: the block swap
  is the label swap followed by the relabelling by the block permutation;
* **`homEquiv_relabel`**: for every map `g : F_m K ⟶ Z` of symmetric spectra, the adjunct of
  `𝕊⊙(relabel σ) ≫ g` is the adjunct of `g` followed by the action `Z(σ) : Z_m ⟶ Z_n`: restriction along a
  free relabelling is post-composition with the symmetric-group action of the target.
-/

open CategoryTheory MonoidalCategory Limits

noncomputable section

namespace StableAdams.ConnectiveComplexKTheory.SymStab.Relabel

open StableAdams.AlgebraicPermutativeCategories.SimplicialSymmetricSpectra StableAdams.SectionedFibrationClassification.SymSp StableAdams.ConnectiveComplexKTheory.SymStab
open StableAdams.ConnectiveComplexKTheory.SymStab.FreeBraid

local notation "𝔪" => FiniteBijection.mk
local notation "𝕊" => SymmetricSequence.sphere

/-- The relabelling map `F_n K ⟶ F_m K` along `σ : 𝔪 m ⟶ 𝔪 n`. -/
def relabel {m n : ℕ} (σ : 𝔪 m ⟶ 𝔪 n) (K : PointedSSet.{0}) :
    (seqFree n).obj K ⟶ (seqFree m).obj K :=
  ((seqFreeAdj n).homEquiv _ _).symm (gen m K ≫ ((seqFree m).obj K).functor.map σ)

lemma gen_relabel {m n : ℕ} (σ : 𝔪 m ⟶ 𝔪 n) (K : PointedSSet.{0}) :
    gen n K ≫ (relabel σ K).natTrans.app (𝔪 n) = gen m K ≫ ((seqFree m).obj K).functor.map σ := by
  rw [gen_comp_app, relabel, Equiv.apply_symm_apply]
  rfl

lemma gen_map (n : ℕ) {K K' : PointedSSet.{0}} (f : K ⟶ K') :
    gen n K ≫ ((seqFree n).map f).natTrans.app (𝔪 n) = f ≫ gen n K' := by
  have h := (seqFreeAdj n).unit.naturality f
  rw [seqFreeAdj_unit_app, seqFreeAdj_unit_app] at h
  exact h.symm

/-- **The block swap is the label swap followed by the block relabelling.** -/
theorem blockSwap_eq (a b : ℕ) (B K : PointedSSet.{0}) :
    blockSwap a b B K = (seqFree (a + b)).map (β_ B K).hom ≫ relabel (β_ (𝔪 b) (𝔪 a)).hom (K ⊗ B) := by
  apply ((seqFreeAdj (a + b)).homEquiv _ _).injective
  rw [← gen_comp_app, gen_blockSwap, ← gen_comp_app]
  refine Eq.trans ?_ ((Category.assoc _ _ _).symm.trans
    ((congrArg (· ≫ (relabel (β_ (𝔪 b) (𝔪 a)).hom (K ⊗ B)).natTrans.app (𝔪 (a + b)))
      (gen_map (a + b) (β_ B K).hom)).trans (Category.assoc _ _ _))).symm
  exact congrArg ((β_ B K).hom ≫ ·) (gen_relabel (β_ (𝔪 b) (𝔪 a)).hom (K ⊗ B)).symm

/-- The free generator of `F_n K` moves along the free relabelling by `σ`. -/
lemma fgen_relabel {m n : ℕ} (σ : 𝔪 m ⟶ 𝔪 n) (K : PointedSSet.{0}) :
    fgen n K ≫ ((freeModuleFunctor 𝕊).map (relabel σ K)).hom.natTrans.app (𝔪 n) =
      fgen m K ≫ ((freeSpectrum m).obj K).X.functor.map σ := by
  have hU := congrArg (fun φ => φ.natTrans.app (𝔪 n)) (fU_natural (relabel σ K))
  have hN := (GenFree.fU 𝕊 ((seqFree m).obj K)).natTrans.naturality σ
  rw [fgen_eq, fgen_eq]
  exact (Category.assoc _ _ _).trans ((congrArg (gen n K ≫ ·) hU).trans
    ((Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ (GenFree.fU 𝕊 ((seqFree m).obj K)).natTrans.app (𝔪 n)) (gen_relabel σ K)).trans
        ((Category.assoc _ _ _).trans ((congrArg (gen m K ≫ ·) hN).trans (Category.assoc _ _ _).symm)))))

/-- **Restriction along a free relabelling is post-composition with the symmetric-group action.** -/
theorem homEquiv_relabel {m n : ℕ} (σ : 𝔪 m ⟶ 𝔪 n) (K : PointedSSet.{0}) {Z : SymmetricSpectrum}
    (g : (freeSpectrum m).obj K ⟶ Z) :
    (freeSpectrumAdj n).homEquiv _ _ ((freeModuleFunctor 𝕊).map (relabel σ K) ≫ g) =
      (freeSpectrumAdj m).homEquiv _ _ g ≫ Z.X.functor.map σ := by
  rw [← fgen_comp_eq, ← fgen_comp_eq]
  have hc : ((freeModuleFunctor 𝕊).map (relabel σ K) ≫ g).hom.natTrans.app (𝔪 n) =
      ((freeModuleFunctor 𝕊).map (relabel σ K)).hom.natTrans.app (𝔪 n) ≫ g.hom.natTrans.app (𝔪 n) := rfl
  exact (congrArg (fgen n K ≫ ·) hc).trans ((Category.assoc _ _ _).symm.trans
    ((congrArg (· ≫ g.hom.natTrans.app (𝔪 n)) (fgen_relabel σ K)).trans ((Category.assoc _ _ _).trans
      ((congrArg (fgen m K ≫ ·) (g.hom.natTrans.naturality σ)).trans (Category.assoc _ _ _).symm))))

end StableAdams.ConnectiveComplexKTheory.SymStab.Relabel
