module

public import StableAdams.AlgebraicTopology.Spectra.Symmetric.SequentialComparison.DerivedUnit.SequentialColimit
public import StableAdams.AlgebraicTopology.Spectra.Symmetric.LoopShift.Tower.Iterate
public import StableAdams.AlgebraicTopology.Spectra.Symmetric.SequentialComparison.LeftAdjointFree
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar
import StableAdams.AlgebraicTopology.Spectra.Symmetric.LoopShift.Tower.ColimitOmegaSpectrum
import StableAdams.AlgebraicTopology.Spectra.Symmetric.LoopShift.Tower.ColimitUnitLevelEquivalence
import StableAdams.AlgebraicTopology.Spectra.Symmetric.LoopShift.Tower.ColimitStableHomotopyGroup
import StableAdams.AlgebraicTopology.Spectra.Symmetric.StableEquivalence.TwoOutOfThree
import StableAdams.AlgebraicTopology.Spectra.Symmetric.InjectiveLevelModel.ModelStructure
import StableAdams.AlgebraicTopology.Spectra.Symmetric.Basic
import StableAdams.AlgebraicTopology.Spectra.Symmetric.Free.Smash.LevelGenerator
import StableAdams.AlgebraicTopology.Spectra.Symmetric.StableModelStructure.Basic
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The free-zero derived unit

* `freeUnit_isIso`: the unit `K ⟶ (F_0 K)_0` of `F_0 ⊣ ev_0` is an isomorphism
  (`adj0_homEquiv_freeZeroUnitIso`, `sphere_one_restrict`, `unit_freeSmashIso_inv_levIso`);
* `adjN_unit_isIso`, `psi_f_zero_isIso`: level `0` of `psi A = η_{F̃_0 A} ≫ U (V F̃_0 A ≅ F_0 A)`
  is an isomorphism (`vSeqFreeIso_homEquiv`);
* `isIso_f_of_σ`: a map of sequential spectra with invertible structure maps on both sides and an
  isomorphism in level `0` is a level isomorphism;
* **`derivedUnit_freeZero`**: the derived unit of the actual adjunction `V ⊣ U` holds at every free
  sequential spectrum `F̃_0 A`, with the stable fibrant replacement
  `V F̃_0 A ≅ F_0 K ⟶ E ⟶ R^∞ E` (`E` an injective level replacement of `F_0 K`; `R^∞ E`
  `J`-fibrant, naive isomorphisms and `E ⟶ R^∞ E ∈ W_Ω`).
-/

open CategoryTheory MonoidalCategory Limits MorphismProperty

noncomputable section

namespace StableAdams.ConnectiveComplexKTheory.SymStab.FreeZeroUnit

open StableAdams.AlgebraicPermutativeCategories.SimplicialSymmetricSpectra StableAdams.SectionedFibrationClassification.SymSp StableAdams.SectionedFibrationClassification.SymSp.ProjLevel StableAdams.SectionedFibrationClassification.SymStab
open StableAdams.ConnectiveComplexKTheory.SymStab

instance epsEv0_isIso : IsIso (Functor.LaxMonoidal.ε ev0) := by
  have h : IsIso (DayFunctor.ν FiniteBijection PointedSSet.{0} ≫
      (MonObj.one : 𝟙_ SymmetricSequence.{0} ⟶ SymmetricSequence.sphere).natTrans.app (𝟙_ FiniteBijection)) := by
    rw [sphere_one_restrict]; infer_instance
  exact h

/-- The unit of an adjunction transported along a natural isomorphism of right adjoints (generic). -/
lemma ofNatIsoRight_unit {C D : Type*} [Category C] [Category D] {F : C ⥤ D} {G H : D ⥤ C}
    (adj : F ⊣ G) (iso : G ≅ H) (X : C) :
    (adj.ofNatIsoRight iso).unit.app X = adj.unit.app X ≫ iso.hom.app (F.obj X) := by
  rw [← Adjunction.homEquiv_id, Adjunction.homEquiv_ofNatIsoRight_apply, Adjunction.homEquiv_id]

lemma freeUnit_one_isIso : IsIso ((freeSpectrumAdj 0).unit.app (𝟙_ PointedSSet.{0})) := by
  have h : (freeSpectrumAdj 0).unit.app (𝟙_ PointedSSet.{0}) ≫
      (evSpectrum 0).map freeZeroUnitIso.hom = Functor.LaxMonoidal.ε ev0 :=
    (adj0_homEquiv _ _ _).symm.trans adj0_homEquiv_freeZeroUnitIso
  have : IsIso ((freeSpectrumAdj 0).unit.app (𝟙_ PointedSSet.{0}) ≫
      (evSpectrum 0).map freeZeroUnitIso.hom) := by rw [h]; exact epsEv0_isIso
  exact IsIso.of_isIso_comp_right _ ((evSpectrum 0).map freeZeroUnitIso.hom)

/-- **The unit `K ⟶ (F_0 K)_0` is an isomorphism.** -/
lemma freeUnit_isIso (K : PointedSSet.{0}) : IsIso ((freeSpectrumAdj 0).unit.app K) := by
  have := freeUnit_one_isIso
  have h := VEnr.unit_freeSmashIso_inv_levIso 0 (𝟙_ PointedSSet.{0}) K
  have : IsIso ((freeSpectrumAdj 0).unit.app (𝟙_ PointedSSet.{0} ⊗ K) ≫
      (evSpectrum 0).map (freeSmashIso 0 (𝟙_ PointedSSet.{0}) K).inv ≫
        (levIso 0 ((freeSpectrum 0).obj (𝟙_ PointedSSet.{0})) K).hom) := by rw [h]; infer_instance
  have h1 : IsIso ((freeSpectrumAdj 0).unit.app (𝟙_ PointedSSet.{0} ⊗ K)) :=
    IsIso.of_isIso_comp_right _ ((evSpectrum 0).map (freeSmashIso 0 (𝟙_ PointedSSet.{0}) K).inv ≫
        (levIso 0 ((freeSpectrum 0).obj (𝟙_ PointedSSet.{0})) K).hom)
  have hn := (freeSpectrumAdj 0).unit.naturality (λ_ K).hom
  have : IsIso ((𝟭 PointedSSet.{0}).map (λ_ K).hom ≫ (freeSpectrumAdj 0).unit.app K) := by
    rw [hn]; infer_instance
  exact IsIso.of_isIso_comp_left ((𝟭 PointedSSet.{0}).map (λ_ K).hom) _

lemma adjN_unit_isIso (A : StableAdams.GammaSpaceHomotopyTheory.PtSSet.{0}) : IsIso ((adjN 0).unit.app A) := by
  have := freeUnit_isIso (PointedSSet.fromSimplicialPointed.obj A)
  unfold adjN
  rw [ofNatIsoRight_unit, Adjunction.comp_unit_app]
  have i1 : IsIso (PointedSSet.simplicialPointedEquivalence.symm.toAdjunction.unit.app A) := inferInstance
  have i3 : IsIso (PointedSSet.simplicialPointedEquivalence.symm.inverse.map
      ((freeSpectrumAdj 0).unit.app (PointedSSet.simplicialPointedEquivalence.symm.functor.obj A))) :=
    @Functor.map_isIso _ _ _ _ _ _ _ _ (freeUnit_isIso _)
  have i13 := @IsIso.comp_isIso _ _ _ _ _ _ _ i1 i3
  exact @IsIso.comp_isIso _ _ _ _ _ _ _ i13 (NatIso.hom_app_isIso _ _)

attribute [-instance] CategoryTheory.catToReflQuiver

variable (A : StableAdams.GammaSpaceHomotopyTheory.PtSSet.{0})

/-- `η_{F̃_0 A} ≫ U (V F̃_0 A ≅ F_0 A)`. -/
abbrev psi : (seqFreeSpectrum 0).obj A ⟶ forgetSeq.obj ((Lfree 0).obj A) :=
  forgetSeqAdj.unit.app _ ≫ forgetSeq.map ((vSeqFreeIso 0).hom.app A)

lemma psi_f_zero_isIso : IsIso ((psi A).f 0) := by
  have := adjN_unit_isIso A
  have e := vSeqFreeIso_homEquiv 0 A
  unfold vSeqFreeAdj at e
  rw [Adjunction.homEquiv_ofNatIsoRight_apply, Adjunction.comp_homEquiv] at e
  change ((seqFreeSpectrumAdj 0).homEquiv _ _ (forgetSeqAdj.homEquiv _ _ _)) ≫ _ = _ at e
  rw [seqFreeSpectrumAdj_homEquiv, Adjunction.homEquiv_unit] at e
  rw [← e] at this
  have hg := ((forgetLevelIso 0).app ((Lfree 0).obj A)).isIso_hom
  have h2 := @IsIso.of_isIso_comp_right _ _ _ _ _
    (eqToHom (seqFreeSpectrum_level_self A 0).symm ≫ (psi A).f 0) ((forgetLevelIso 0).app ((Lfree 0).obj A)).hom hg this
  exact IsIso.of_isIso_comp_left (eqToHom (seqFreeSpectrum_level_self A 0).symm) _

/-- A map with invertible structure maps on both sides and an isomorphism in level `0` is a level
isomorphism (generic). -/
theorem isIso_f_of_σ {X Y : StableAdams.GammaSpaceHomotopyTheory.Spectrum.{0}} (f : X ⟶ Y) (hX : ∀ m, IsIso (X.σ m))
    (hY : ∀ m, IsIso (Y.σ m)) (h0 : IsIso (f.f 0)) : ∀ n, IsIso (f.f n)
  | 0 => h0
  | n + 1 => by
    have ih := isIso_f_of_σ f hX hY h0 n
    have hs : IsIso (StableAdams.GammaSpaceHomotopyTheory.PtSSet.smashMap (𝟙 StableAdams.GammaSpaceHomotopyTheory.ptCircle) (f.f n)) :=
      (smashMapIso (Iso.refl _) (asIso (f.f n))).isIso_hom
    have hc := f.comm n
    have : IsIso (X.σ n ≫ f.f (n + 1)) := by rw [hc]; infer_instance
    exact IsIso.of_isIso_comp_left (X.σ n) _

/-- **The unit at `F̃_0 A` composed with `U(V F̃_0 A ≅ F_0 A)` is a level isomorphism.** -/
theorem psi_levelIso (n : ℕ) : IsIso ((psi A).f n) :=
  isIso_f_of_σ (psi A) (fun _ => by change IsIso (𝟙 _); infer_instance)
    (fun m => forgetσ_freeZero_isIso _ m) (psi_f_zero_isIso A) n

lemma psi_stable : StableAdams.GammaSpaceHomotopyTheory.Spectrum.IsStableWeakEquivalence (psi A) :=
  StableAdams.GammaSpaceHomotopyTheory.Spectrum.isStableWeakEquivalence_of_isLevelWeakEquivalence fun n => by
    have := psi_levelIso A n
    exact StableAdams.GammaSpaceHomotopyTheory.SSetW.isWeakEquivalence_of_isIso _

variable {A} {E : SymmetricSpectrum} (e : (freeSpectrum 0).obj (PointedSSet.fromSimplicialPointed.obj A) ⟶ E)
  (he : levelW e) (hEK : IsLevelKan E)

include he hEK in
/-- The replacement `V F̃_0 A ≅ F_0 K ⟶ E ⟶ R^∞ E` is a stable equivalence. -/
lemma repl_WOmega : WOmega ((vSeqFreeIso 0).hom.app A ≫ e ≫ rInfι E) := by
  have hv : WOmega ((vSeqFreeIso 0).hom.app A) :=
    levelW_le_WOmega _ fun n => RInfOmega.lev_weak_of_isIso _ n
  have he' : WOmega e := levelW_le_WOmega _ he
  have hι : WOmega (rInfι E) := RInfPiSeq.rInfι_WOmega E _ e he hEK
  exact WOmega.comp_mem _ _ hv (WOmega.comp_mem _ _ he' hι)

include he hEK in
/-- `U (E ⟶ R^∞ E)` is a stable weak equivalence. -/
lemma U_rInfι_stable : StableAdams.GammaSpaceHomotopyTheory.Spectrum.IsStableWeakEquivalence (forgetSeq.map (rInfι E)) := fun q =>
  RInfPiSeq.piSeq_rInfι_iso E q _ e he hEK

include he hEK in
/-- The derived-unit composite for the replacement is a stable weak equivalence. -/
lemma unit_repl_stable : StableAdams.GammaSpaceHomotopyTheory.Spectrum.IsStableWeakEquivalence
    (forgetSeqAdj.unit.app ((seqFreeSpectrum 0).obj A) ≫
      forgetSeq.map ((vSeqFreeIso 0).hom.app A ≫ e ≫ rInfι E)) := by
  have h2 : StableAdams.GammaSpaceHomotopyTheory.Spectrum.IsStableWeakEquivalence (forgetSeq.map e) :=
    StableAdams.GammaSpaceHomotopyTheory.Spectrum.isStableWeakEquivalence_of_isLevelWeakEquivalence ((levelW_iff_forgetSeq e).1 he)
  have h4 := ((psi_stable A).comp h2).comp (U_rInfι_stable e he hEK)
  have eq : forgetSeqAdj.unit.app ((seqFreeSpectrum 0).obj A) ≫
      forgetSeq.map ((vSeqFreeIso 0).hom.app A ≫ e ≫ rInfι E) =
      (psi A ≫ forgetSeq.map e) ≫ forgetSeq.map (rInfι E) := by
    rw [Functor.map_comp, Functor.map_comp]
    exact (Category.assoc _ _ _).symm.trans (Category.assoc _ _ _).symm
  rw [eq]
  exact h4

variable (A) in
/-- **The free-zero derived unit.** -/
theorem derivedUnit_freeZero : UnitAsm.DerivedUnit ((seqFreeSpectrum 0).obj A) := by
  obtain ⟨E, e, -, he, hEf⟩ := Inj.injLevel_replacement ((freeSpectrum 0).obj (PointedSSet.fromSimplicialPointed.obj A))
  have hEK : IsLevelKan E := IsInjectiveFibrant.isLevelKan hEf
  exact ⟨RInf E, _, RInfFibrant.RInf_rlp_J E _ e he hEK, repl_WOmega e he hEK, unit_repl_stable e he hEK⟩

end StableAdams.ConnectiveComplexKTheory.SymStab.FreeZeroUnit
