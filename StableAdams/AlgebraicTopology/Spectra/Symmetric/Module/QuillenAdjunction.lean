module

public import StableAdams.AlgebraicTopology.Spectra.Symmetric.StableEquivalence.OmegaSpectrumReplacement
public import StableAdams.AlgebraicTopology.Spectra.Symmetric.Module.Basic
import Mathlib.Tactic.Lemma
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The free/forgetful Quillen pair, rank one and coproducts

For an arbitrary monoid `K` in symmetric spectra with `modModel K`:

* **`free_llp`**, **`free_cofibration`**: the free functor `X ↦ K ⊗ X` carries `P.rlp.llp` to
  the left lifting closure of the free images of `P`, in particular projective (`genI`-)
  cofibrations of spectra to cofibrations of `K`-modules; the forgetful functor preserves fibrations
  and *all* weak equivalences
  (`forget_weak_iff`, `forget_fibration_iff`, by definition of the transferred classes);
* **`module_weak_iff_trueGroups`**: a map of `K`-modules is a weak equivalence iff its
  underlying map induces isomorphisms of all true stable groups `π_q(ωRep -)` (`WOmega_iff_piSeq_omegaRep`, no
  semistability);
* **`regularFreeIso`**: the free module on the sphere is the regular module `K` (`ρ_ K`), with
  `regularFreeIso_hom_hom`;
* **`forgetCoprodIso`**: the forgetful functor preserves coproducts (the underlying `∐` of
  modules is the `∐` of spectra), with the literal coprojections (`ι_forgetCoprodIso_inv`).
-/

open CategoryTheory Limits MonoidalCategory MorphismProperty HomotopicalAlgebra MonObj

noncomputable section

namespace StableAdams.ConnectiveComplexKTheory.ModStab

open StableAdams.AlgebraicPermutativeCategories.SimplicialSymmetricSpectra StableAdams.SectionedFibrationClassification.SymSp StableAdams.SectionedFibrationClassification.SymStab StableAdams.ConnectiveComplexKTheory.SymStab

variable (K : SymmetricSpectrum) [MonObj K]

/-- The free functor preserves left lifting properties against images of right lifting classes. -/
theorem free_llp (P : MorphismProperty SymmetricSpectrum) {X Y : SymmetricSpectrum} {f : X ⟶ Y}
    (hf : P.rlp.llp f) : (P.strictMap (frK K)).rlp.llp ((frK K).map f) := by
  intro M N p hp
  exact ((adjK K).hasLiftingProperty_iff f p).2 (hf _ ((rlp_strictMap_free_iff P p).1 hp))

/-- **The free functor preserves cofibrations.** -/
theorem free_cofibration {X Y : SymmetricSpectrum} {f : X ⟶ Y} (hf : genI.rlp.llp f) :
    (IK K).rlp.llp ((frK K).map f) :=
  free_llp K genI hf

theorem forget_weak_iff {M N : ModK K} (f : M ⟶ N) : WK K f ↔ WOmega ((fgK K).map f) := Iff.rfl

theorem forget_fibration_iff {M N : ModK K} (f : M ⟶ N) : FK K f ↔ J.rlp ((fgK K).map f) := Iff.rfl

/-- **Module weak equivalences are detected by the true stable groups of the underlying map.** -/
theorem module_weak_iff_trueGroups {M N : ModK K} (f : M ⟶ N) :
    WK K f ↔ ∀ q : ℤ, IsIso ((piSeq q).map (omegaRep.map ((fgK K).map f))) :=
  WOmega_iff_piSeq_omegaRep _

lemma regularFree_hom_linear :
    ModLim.sm K ((frK K).obj (𝟙_ SymmetricSpectrum)).X ≫ (ρ_ K).hom =
      K ◁ (ρ_ K).hom ≫ ModLim.sm K (Mod.regular K).X := by
  change ((α_ K K (𝟙_ _)).inv ≫ μ ▷ 𝟙_ _) ≫ (ρ_ K).hom = K ◁ (ρ_ K).hom ≫ μ
  rw [Category.assoc, rightUnitor_naturality, ← Category.assoc, ← whiskerLeft_rightUnitor]

lemma regularFree_inv_linear :
    ModLim.sm K (Mod.regular K).X ≫ (ρ_ K).inv =
      K ◁ (ρ_ K).inv ≫ ModLim.sm K ((frK K).obj (𝟙_ SymmetricSpectrum)).X := by
  change μ ≫ (ρ_ K).inv = K ◁ (ρ_ K).inv ≫ ((α_ K K (𝟙_ _)).inv ≫ μ ▷ 𝟙_ _)
  rw [whiskerLeft_rightUnitor_inv, Category.assoc, Iso.hom_inv_id_assoc, rightUnitor_inv_naturality]

/-- **Rank one**: the free `K`-module on the sphere is the regular module. -/
def regularFreeIso : (frK K).obj (𝟙_ SymmetricSpectrum) ≅ Mod.regular K where
  hom := ModLim.homMk K (ρ_ K).hom (regularFree_hom_linear K)
  inv := ModLim.homMk K (ρ_ K).inv (regularFree_inv_linear K)
  hom_inv_id := Mod.hom_ext _ _ (Iso.hom_inv_id _)
  inv_hom_id := Mod.hom_ext _ _ (Iso.inv_hom_id _)

theorem regularFreeIso_hom_hom : (regularFreeIso K).hom.hom = (ρ_ K).hom := rfl

/-- **The forgetful functor preserves coproducts.** -/
def forgetCoprodIso {I : Type} (M : I → ModK K) : (fgK K).obj (∐ M) ≅ ∐ fun i => (fgK K).obj (M i) :=
  PreservesCoproduct.iso (fgK K) M

theorem ι_forgetCoprodIso_inv {I : Type} (M : I → ModK K) (i : I) :
    Sigma.ι (fun i => (fgK K).obj (M i)) i ≫ (forgetCoprodIso K M).inv = (fgK K).map (Sigma.ι M i) := by
  rw [forgetCoprodIso, PreservesCoproduct.iso_inv]
  exact ι_comp_sigmaComparison (fgK K) M i

end StableAdams.ConnectiveComplexKTheory.ModStab
