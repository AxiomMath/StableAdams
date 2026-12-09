module

public import StableAdams.AlgebraicTopology.Spectra.Symmetric.SuspensionSpectrum.Adjunction
import Mathlib.Algebra.Order.Algebra
import Mathlib.CategoryTheory.ExtremalEpi
import Mathlib.Data.EReal.Operations
import Mathlib.Geometry.Convex.ConvexSpace.Defs
import Mathlib.Tactic.Lemma
import Mathlib.Topology.MetricSpace.Bounded

@[expose] public section

/-!
# `F₀ = freeSpectrum 0` is a strong symmetric monoidal functor

Model: the Tau Ceti
`SymmetricSpectrum = Mod SymmetricSequence.{0} sphere` (universe zero).

* `freeZeroOplax`: Mathlib's doctrinal oplax structure on the left adjoint of the lax braided
  `ev₀` (`Adjunction.leftAdjointOplaxMonoidal`); `freeZeroOplax_δ : δ = Φ⁻¹`,
  `freeZeroOplax_η : η = freeZeroUnitIso.hom` where `freeZeroUnitIso : F₀ S⁰ ≅ 𝕊`.
* `freeZeroMonoidal : (freeSpectrum 0).Monoidal` (`Functor.Monoidal.ofOplaxMonoidal`), with
  `μ = Φ.hom` (`freeZero_μ`) and `ε = freeZeroUnitIso.inv` (`freeZero_ε`); all coherence
  (associativity, unitality) is Mathlib's, derived from the lax monoidal laws of `ev₀`.
* `freeZeroBraided : (freeSpectrum 0).Braided`: the comparison commutes with the symmetries
  (`freeZero_map_braiding_Φ_inv`, checked on the free generators: block swap of the labels).
-/

open CategoryTheory MonoidalCategory Limits BraidedCategory

namespace StableAdams.SectionedFibrationClassification.SymSp

open StableAdams.AlgebraicPermutativeCategories.SimplicialSymmetricSpectra RelSmash ModLim
open scoped DayFunctor

local notation "𝔪" => FiniteBijection.mk
local notation "𝕊" => SymmetricSequence.sphere

/-- The oplax monoidal structure on `F₀` from the lax monoidal right adjoint `ev₀`. -/
@[instance_reducible]
noncomputable def freeZeroOplax : (freeSpectrum 0).OplaxMonoidal :=
  adj0.leftAdjointOplaxMonoidal

lemma freeZeroOplax_δ (A B : PointedSSet.{0}) :
    @Functor.OplaxMonoidal.δ _ _ _ _ _ _ (freeSpectrum 0) freeZeroOplax A B = (Φ A B).inv := by
  change (adj0.homEquiv _ _).symm _ = _
  rw [Equiv.symm_apply_eq, adj0_homEquiv_Φ_inv]

/-- The free module on the Day unit is the regular module. -/
noncomputable def freeUnitModIso :
    freeModule 𝕊 (𝟙_ SymmetricSequence.{0}) ≅ 𝟙_ SymmetricSpectrum :=
  rtModUnitIso 𝕊 (Mod.regular 𝕊)

/-- `F₀ S⁰ ≅ 𝕊`. -/
noncomputable def freeZeroUnitIso : (freeSpectrum 0).obj (𝟙_ PointedSSet.{0}) ≅ 𝟙_ SymmetricSpectrum :=
  (freeModuleFunctor 𝕊).mapIso unitSeqIso ≪≫ freeUnitModIso

lemma ι_unitSeqIso_hom :
    Sigma.ι (fun _ : 𝔪 0 ⟶ 𝔪 0 => 𝟙_ PointedSSet.{0}) (𝟙 _) ≫
      unitSeqIso.hom.natTrans.app (𝔪 0) = DayFunctor.ν FiniteBijection PointedSSet.{0} := by
  have h : unitSeqIso.hom = ((seqFreeAdj 0).homEquiv _ _).symm
      (DayFunctor.ν FiniteBijection PointedSSet.{0} ≫ 𝟙 _) := rfl
  have h2 := (seqFreeAdj 0).homEquiv_unit (𝟙_ PointedSSet.{0}) (𝟙_ SymmetricSequence.{0}) unitSeqIso.hom
  rw [h, Equiv.apply_symm_apply, seqFreeAdj_unit_app] at h2
  exact h2.symm.trans (Category.comp_id _)

lemma freeZeroUnitIso_hom_hom :
    freeZeroUnitIso.hom.hom = 𝕊 ◁ unitSeqIso.hom ≫ (ρ_ 𝕊).hom := rfl

lemma adj0_homEquiv_freeZeroUnitIso :
    adj0.homEquiv _ _ freeZeroUnitIso.hom = Functor.LaxMonoidal.ε ev0 := by
  rw [adj0_homEquiv, adj0_unit_app, ev0_ε, freeZeroUnitIso_hom_hom]
  have L : gU ((seqFree 0).obj (𝟙_ PointedSSet.{0})) ≫ 𝕊 ◁ unitSeqIso.hom ≫ (ρ_ 𝕊).hom =
      unitSeqIso.hom ≫ (MonObj.one : 𝟙_ SymmetricSequence.{0} ⟶ 𝕊) := by
    rw [reassoc_of% gU_naturality, gU_def, Category.assoc, rightUnitor_naturality,
      unitors_inv_equal, Iso.inv_hom_id_assoc]
  have L' := congrArg (fun φ => Sigma.ι (fun _ : 𝔪 0 ⟶ 𝔪 0 => 𝟙_ PointedSSet.{0}) (𝟙 _) ≫
    φ.natTrans.app (𝔪 0)) L
  refine (Category.assoc _ _ _).trans (L'.trans ?_)
  refine (Category.assoc _ _ _).symm.trans ?_
  exact congrArg (· ≫ _) ι_unitSeqIso_hom

lemma freeZeroOplax_η :
    @Functor.OplaxMonoidal.η _ _ _ _ _ _ (freeSpectrum 0) freeZeroOplax = freeZeroUnitIso.hom := by
  change (adj0.homEquiv _ _).symm _ = _
  rw [Equiv.symm_apply_eq, adj0_homEquiv_freeZeroUnitIso]

instance freeZeroOplax_isIso_δ (A B : PointedSSet.{0}) :
    IsIso (@Functor.OplaxMonoidal.δ _ _ _ _ _ _ (freeSpectrum 0) freeZeroOplax A B) := by
  rw [freeZeroOplax_δ]
  infer_instance

instance freeZeroOplax_isIso_η :
    IsIso (@Functor.OplaxMonoidal.η _ _ _ _ _ _ (freeSpectrum 0) freeZeroOplax) := by
  rw [freeZeroOplax_η]
  infer_instance

/-- **`F₀` is strong monoidal** (from the oplax structure of the left adjoint of `ev₀`). -/
noncomputable instance freeZeroMonoidal : (freeSpectrum 0).Monoidal :=
  @Functor.Monoidal.ofOplaxMonoidal _ _ _ _ _ _ (freeSpectrum 0) freeZeroOplax
    freeZeroOplax_isIso_η freeZeroOplax_isIso_δ

lemma freeZero_μ (A B : PointedSSet.{0}) :
    Functor.LaxMonoidal.μ (freeSpectrum 0) A B = (Φ A B).hom := by
  change inv (@Functor.OplaxMonoidal.δ _ _ _ _ _ _ (freeSpectrum 0) freeZeroOplax A B) = _
  rw [IsIso.inv_eq_of_hom_inv_id]
  rw [freeZeroOplax_δ, Iso.inv_hom_id]

lemma freeZero_δ (A B : PointedSSet.{0}) :
    Functor.OplaxMonoidal.δ (freeSpectrum 0) A B = (Φ A B).inv :=
  freeZeroOplax_δ A B

lemma freeZero_ε : Functor.LaxMonoidal.ε (freeSpectrum 0) = freeZeroUnitIso.inv := by
  change inv (@Functor.OplaxMonoidal.η _ _ _ _ _ _ (freeSpectrum 0) freeZeroOplax) = _
  rw [IsIso.inv_eq_of_hom_inv_id]
  rw [freeZeroOplax_η, Iso.hom_inv_id]

lemma freeZero_η : Functor.OplaxMonoidal.η (freeSpectrum 0) = freeZeroUnitIso.hom :=
  freeZeroOplax_η

/-- The Day braiding at level `0`. -/
lemma η_braiding_zero (X Y : SymmetricSequence.{0}) :
    (DayFunctor.η X Y).app (𝔪 0, 𝔪 0) ≫ (β_ X Y).hom.natTrans.app (𝔪 0) =
      (β_ _ _).hom ≫ (DayFunctor.η Y X).app (𝔪 0, 𝔪 0) := by
  have h := DayFunctor.η_app_comp_braiding_hom_natTrans_app X Y (𝔪 0) (𝔪 0)
  rw [finBij_zero_hom_eq_id (β_ (𝔪 0) (𝔪 0)).hom] at h
  erw [CategoryTheory.Functor.map_id, Category.comp_id] at h
  exact h

/-- Maps out of a free sequence are determined on the generator. -/
lemma seqFree_hom_ext (n : ℕ) {K : PointedSSet.{0}} {H : SymmetricSequence.{0}}
    {f g : (seqFree n).obj K ⟶ H}
    (h : Sigma.ι (fun _ : 𝔪 n ⟶ 𝔪 n => K) (𝟙 _) ≫ f.natTrans.app (𝔪 n) =
      Sigma.ι (fun _ : 𝔪 n ⟶ 𝔪 n => K) (𝟙 _) ≫ g.natTrans.app (𝔪 n)) : f = g := by
  apply ((seqFreeAdj n).homEquiv _ _).injective
  rw [Adjunction.homEquiv_unit, Adjunction.homEquiv_unit, seqFreeAdj_unit_app]
  exact h

/-- Maps out of a free module are determined on the generators. -/
lemma freeModule_hom_ext {Y : SymmetricSequence.{0}} {M : SymmetricSpectrum}
    {f g : freeModule 𝕊 Y ⟶ M} (h : gU Y ≫ f.hom = gU Y ≫ g.hom) : f = g := by
  apply (freeModuleHomEquiv Y M).injective
  change (λ_ Y).inv ≫ _ ≫ f.hom = (λ_ Y).inv ≫ _ ≫ g.hom
  rw [gU_def, Category.assoc, Category.assoc] at h
  exact h

lemma freeZero_hom_ext {K : PointedSSet.{0}} {M : SymmetricSpectrum}
    {f g : (freeSpectrum 0).obj K ⟶ M}
    (h : gU ((seqFree 0).obj K) ≫ f.hom = gU ((seqFree 0).obj K) ≫ g.hom) : f = g :=
  freeModule_hom_ext h

lemma freeTensorIso_inv_braiding (A B : PointedSSet.{0}) :
    (seqFree 0).map (β_ A B).hom ≫ (freeTensorIso 0 0 B A).inv =
      (freeTensorIso 0 0 A B).inv ≫ (β_ (fX 0 A) (fY 0 B)).hom := by
  apply seqFree_hom_ext
  simp only [DayFunctor.comp_natTrans, NatTrans.comp_app]
  have hL := (Category.assoc _ _ _).symm.trans
    ((congrArg (· ≫ (freeTensorIso 0 0 B A).inv.natTrans.app (𝔪 0))
      (ι_seqFree_map 0 (β_ A B).hom (𝔪 0) (𝟙 _))).trans
      ((Category.assoc _ _ _).trans (congrArg ((β_ A B).hom ≫ ·) (ι_freeTensorIso_inv B A))))
  have hR := (Category.assoc _ _ _).symm.trans
    ((congrArg (· ≫ (β_ (fX 0 A) (fY 0 B)).hom.natTrans.app (𝔪 0)) (ι_freeTensorIso_inv A B)).trans
      ((Category.assoc _ _ _).trans (congrArg (genPair 0 0 A B ≫ ·) (η_braiding_zero _ _))))
  refine hL.trans (Eq.trans ?_ hR.symm)
  exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _)
    (braiding_naturality (Sigma.ι (fun _ : 𝔪 0 ⟶ 𝔪 0 => A) (𝟙 _))
      (Sigma.ι (fun _ : 𝔪 0 ⟶ 𝔪 0 => B) (𝟙 _))).symm).trans (Category.assoc _ _ _))

lemma gU_naturality_assoc {Y Y' : SymmetricSequence.{0}} (f : Y ⟶ Y') {Z : SymmetricSequence.{0}}
    (h : 𝕊 ⊗ Y' ⟶ Z) : gU Y ≫ 𝕊 ◁ f ≫ h = f ≫ gU Y' ≫ h := by
  rw [← Category.assoc, gU_naturality, Category.assoc]

lemma freeSpectrum_zero_map_hom {A B : PointedSSet.{0}} (f : A ⟶ B) :
    ((freeSpectrum 0).map f).hom = 𝕊 ◁ (seqFree 0).map f := rfl

lemma braiding_freeModule_hom (A B : PointedSSet.{0}) :
    (β_ ((freeSpectrum 0).obj A) ((freeSpectrum 0).obj B)).hom.hom =
      (relBraidHom 𝕊 (freeModule 𝕊 ((seqFree 0).obj A)) (freeModule 𝕊 ((seqFree 0).obj B))).hom :=
  rfl

set_option maxHeartbeats 2000000 in
lemma freeZero_map_braiding_Φ_inv (A B : PointedSSet.{0}) :
    (freeSpectrum 0).map (β_ A B).hom ≫ (Φ B A).inv = (Φ A B).inv ≫ (β_ _ _).hom := by
  apply freeZero_hom_ext
  have L := (congrArg (gU ((seqFree 0).obj (A ⊗ B)) ≫ ·)
      (Mod.comp_hom' ((freeSpectrum 0).map (β_ A B).hom) (Φ B A).inv)).trans
    ((gU_naturality_assoc ((seqFree 0).map (β_ A B).hom) (Φ B A).inv.hom).trans
    ((congrArg ((seqFree 0).map (β_ A B).hom ≫ ·) (gU_Φ_inv B A)).trans
    ((Category.assoc _ _ _).symm.trans
    ((congrArg (· ≫ _) (freeTensorIso_inv_braiding A B)).trans (Category.assoc _ _ _)))))
  have h5 := relπ_relBraidHom 𝕊 (freeModule 𝕊 ((seqFree 0).obj A))
    (freeModule 𝕊 ((seqFree 0).obj B))
  rw [L]
  symm
  refine (congrArg (gU _ ≫ ·) (Mod.comp_hom' _ _)).trans ?_
  refine (Category.assoc _ _ _).symm.trans ?_
  refine (congrArg (_ ≫ ·) (braiding_freeModule_hom A B)).trans ?_
  refine (congrArg (· ≫ _) (gU_Φ_inv A B)).trans ?_
  refine (Category.assoc _ _ _).trans ?_
  refine congrArg ((freeTensorIso 0 0 A B).inv ≫ ·) ?_
  refine (Category.assoc _ _ _).trans ?_
  refine (congrArg (_ ≫ ·) h5).trans ?_
  exact braiding_naturality_assoc _ _ _


/-- **`F₀` is strong symmetric monoidal** (braided; both categories are symmetric). -/
noncomputable instance freeZeroBraided : (freeSpectrum 0).Braided :=
  { freeZeroMonoidal with
    braided := fun A B => by
      have h := freeZero_map_braiding_Φ_inv A B
      rw [freeZero_μ, freeZero_μ, ← cancel_epi (Φ A B).inv, Iso.inv_hom_id_assoc,
        ← Category.assoc, ← h, Category.assoc, Iso.inv_hom_id, Category.comp_id] }

lemma freeZero_braided (A B : PointedSSet.{0}) :
    Functor.LaxMonoidal.μ (freeSpectrum 0) A B ≫ (freeSpectrum 0).map (β_ A B).hom =
      (β_ _ _).hom ≫ Functor.LaxMonoidal.μ (freeSpectrum 0) B A :=
  Functor.LaxBraided.braided A B

end StableAdams.SectionedFibrationClassification.SymSp
