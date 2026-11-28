module

public import StableAdams.AlgebraicTopology.Spectra.Symmetric.SequentialComparison.StableHomotopyGroup
public import StableAdams.AlgebraicTopology.Spectra.Symmetric.SequentialComparison.Cofiber
public import StableAdams.AlgebraicTopology.Spectra.Symmetric.MappingCone.CofiberAugmentation
public import StableAdams.AlgebraicTopology.Spectra.Homology.LongExactSequence.TensoredPuppeSequence
import Mathlib.Tactic.TypeStar
import StableAdams.AlgebraicTopology.Spectra.Homology.LongExactSequence.Exactness
import StableAdams.AlgebraicTopology.Spectra.Sequential.MappingCone.ExactSequence
import StableAdams.AlgebraicTopology.Spectra.Symmetric.MappingCone.HomotopyInvariance
import StableAdams.AlgebraicTopology.Spectra.Symmetric.SequentialComparison.DerivedUnit.CofibrantOfFree
import StableAdams.AlgebraicTopology.Spectra.Symmetric.StableModelStructure.Factorization
import StableAdams.AlgebraicTopology.Spectra.Symmetric.SequentialComparison.DerivedUnitCounit
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Exactness of the actual symmetric Puppe sequence at the target

Inputs: the `V ⊣ U` comparison (`VUGroups.unitGroupIso`, `VUEquiv.derivedCounit`,
`VUCofiber.V_kappa_WOmega`, `VUCofiber.V_cofiber_isPushout`), the sequential mapping-cone exactness
(`StableAdams.SequentialMappingCone.DerivedCofiber.exact_at_target`) and the internal-cocone invariance
(`attachedMap_weak`, `cofiberAugmentation_weak`).

* `tau X : π_q^{seq} X ≅ π_q^{true} (V X)` for strictly cofibrant `X` (the derived unit through `omegaRep`),
  natural (`tau_natural`);
* `seq_target`: exactness of `π_q A₀ → π_q B₀ → π_q (mappingCone j)` for a strict cofibration `j`;
* `V_target`: exactness of `π_q^{true}` along `V A₀ → V B₀ → C(V j)` (actual `attachedCone`);
* `present`: an actual sequential presentation `j : A₀ ⟶ B₀` of a map `h` of cofibrant symmetric spectra, through
  stable fibrant replacements and the derived counit;
* **`sym_target`**: `π_q^{true} A → π_q^{true} B → π_q^{true} C(h)` is exact for every map `h` of cofibrant
  symmetric spectra and every integer `q`;
* **`cofiberExactH_target`**: the first clause of `CofiberExactH`, unconditionally.
-/

open CategoryTheory Limits MonoidalCategory MorphismProperty HomotopicalAlgebra

set_option backward.isDefEq.respectTransparency false

attribute [-instance] CategoryTheory.catToReflQuiver

noncomputable section

namespace StableAdams.AlgebraicPermutativeCategories.CoefProduct.LesTarget

open StableAdams.GammaSpaceHomotopyTheory (Spectrum PtSSet)
open StableAdams.AlgebraicPermutativeCategories.SimplicialSymmetricSpectra StableAdams.SectionedFibrationClassification.SymSp StableAdams.SectionedFibrationClassification.SymStab StableAdams.ConnectiveComplexKTheory.SymStab
open StableAdams.SectionedFibrationClassification.CWedge StableAdams.IntervalObjectMappingCone StableAdams.SymmetricMonoidalLocalization.DerivedSymmetric
open StableAdams.MonoidalStableHomotopyCategory StableAdams.ConnectiveComplexKTheory.ModStab
open scoped ZeroObject

attribute [local instance] StableAdams.GammaSpaceHomotopyTheory.StrictSequentialSpectrumModel.StrictModel.categoryWithWeakEquivalences
  StableAdams.GammaSpaceHomotopyTheory.StrictSequentialSpectrumModel.StrictModel.categoryWithFibrations StableAdams.GammaSpaceHomotopyTheory.StrictSequentialSpectrumModel.StrictModel.categoryWithCofibrations
  StableAdams.GammaSpaceHomotopyTheory.StrictSequentialSpectrumModel.StrictModel.strictModel

/-! ### Exactness bookkeeping -/

theorem exact_postcomp {X Y Z Z' : Type*} [Zero Z] [Zero Z'] {f : X → Y} {g : Y → Z} (e : Z → Z')
    (he : Function.Injective e) (he0 : e 0 = 0) (h : Function.Exact f g) : Function.Exact f (e ∘ g) := by
  intro y
  rw [← h y]
  exact ⟨fun hy => he (hy.trans he0.symm), fun hy => by simp [hy, he0]⟩

theorem exact_of_postcomp {X Y Z Z' : Type*} [Zero Z] [Zero Z'] {f : X → Y} {g : Y → Z} (e : Z → Z')
    (he : Function.Injective e) (he0 : e 0 = 0) (h : Function.Exact f (e ∘ g)) : Function.Exact f g := by
  intro y
  rw [← h y]
  exact ⟨fun hy => by simp [hy, he0], fun hy => he (hy.trans he0.symm)⟩

theorem tg_bij {X Y : SymmetricSpectrum} (u : X ⟶ Y) (hu : WOmega u) (q : ℤ) :
    Function.Bijective ((trueGroups q).map u) := Hom.trueGroups_bij u hu q

/-! ### The group comparison `π_q X ≅ π_q^{true}(V X)` -/

/-- **`π_q^{seq} X ≅ π_q^{true} (V X)`** for strictly cofibrant `X` (derived unit through `omegaRep`). -/
def tau {X : Spectrum.{0}} (hX : Spectrum.IsStrictCofibration (initial.to X)) (q : ℤ) :
    X.stableHomotopyGroup q ≅ (trueGroups q).obj (forgetSeqLeft.obj X) :=
  VUGroups.unitGroupIso hX (omegaRep_rlp _) (omegaRepη.app _) (omegaRepη_WOmega _) q

theorem tau_natural {X X' : Spectrum.{0}} (hX : Spectrum.IsStrictCofibration (initial.to X))
    (hX' : Spectrum.IsStrictCofibration (initial.to X')) (f : X ⟶ X') (q : ℤ) :
    (tau hX q).hom ≫ (trueGroups q).map (forgetSeqLeft.map f) = Spectrum.stableHomotopyGroupMap f q ≫ (tau hX' q).hom :=
  VUGroups.unitGroupMap_natural f _ _ (omegaRep.map (forgetSeqLeft.map f)) (omegaRepη.naturality _).symm q

theorem tau_apply {X X' : Spectrum.{0}} (hX : Spectrum.IsStrictCofibration (initial.to X))
    (hX' : Spectrum.IsStrictCofibration (initial.to X')) (f : X ⟶ X') (q : ℤ) (x : X.stableHomotopyGroup q) :
    (trueGroups q).map (forgetSeqLeft.map f) ((tau hX q).hom x) = (tau hX' q).hom (Spectrum.stableHomotopyGroupMap f q x) :=
  ConcreteCategory.congr_hom (tau_natural hX hX' f q) x

theorem tau_bij {X : Spectrum.{0}} (hX : Spectrum.IsStrictCofibration (initial.to X)) (q : ℤ) :
    Function.Bijective (tau hX q).hom :=
  (ConcreteCategory.isIso_iff_bijective _).1 inferInstance

/-! ### The sequential and `V`-image target exactness -/

variable {A₀ B₀ : Spectrum.{0}} (j : A₀ ⟶ B₀)

theorem seq_target (hj : Spectrum.IsStrictCofibration j) (q : ℤ) :
    Function.Exact (Spectrum.stableHomotopyGroupMap j q)
      (Spectrum.stableHomotopyGroupMap (pushout.inl j (StableAdams.SequentialMappingCone.SequentialCone.inclusion A₀)) q) := by
  have : ∀ n, Mono (PtSSet.toSSet.map ((CategoryTheory.Arrow.mk j).hom.f n)) := fun n =>
    (StableAdams.GammaSpaceHomotopyTheory.DegreewiseHammockComparison.StrictDet.mono_toSSet_iff (j.f n)).2 (hj.mono_f n)
  exact StableAdams.SequentialMappingCone.DerivedCofiber.exact_at_target (CategoryTheory.Arrow.mk j) q

theorem vZero_isZero : IsZero (forgetSeqLeft.obj (Spectrum.zero : Spectrum.{0})) :=
  (isZero_zero SymmetricSpectrum).of_iso (VUEquiv.vZeroTerminal.uniqueUpToIso (isZero_zero _).isTerminal)

/-- `V` of the strict cofiber is the strict cofiber `pushout (V j) 0`. -/
theorem V_strict_isPushout :
    IsPushout (forgetSeqLeft.map j) (0 : forgetSeqLeft.obj A₀ ⟶ (0 : SymmetricSpectrum))
      (forgetSeqLeft.map (pushout.inl j (Spectrum.toZero A₀)))
      (0 : (0 : SymmetricSpectrum) ⟶ forgetSeqLeft.obj (VUCofiber.seqCofiber j)) :=
  (VUCofiber.V_cofiber_isPushout j).of_iso (Iso.refl _) (Iso.refl _) (vZero_isZero.isoZero) (Iso.refl _)
    (by simp) ((isZero_zero _).eq_of_tgt _ _) (by simp) (vZero_isZero.eq_of_src _ _)

/-- The comparison of the actual internal cone of `V j` with `V` of the strict cofiber. -/
def augV : attachedCone intervalSpectrum (intervalEnd 0) (intervalEnd 1) (forgetSeqLeft.map j) ⟶
    forgetSeqLeft.obj (VUCofiber.seqCofiber j) :=
  cofiberAugmentation (forgetSeqLeft.map j) ≫
    ((IsPushout.of_hasPushout (forgetSeqLeft.map j) (0 : forgetSeqLeft.obj A₀ ⟶ (0 : SymmetricSpectrum))).isoIsPushout
      _ _ (V_strict_isPushout j)).hom

theorem augV_base : attachedBase intervalSpectrum (intervalEnd 0) (intervalEnd 1) (forgetSeqLeft.map j) ≫ augV j =
    forgetSeqLeft.map (pushout.inl j (Spectrum.toZero A₀)) := by
  rw [augV, cofiberAugmentation_base_assoc]
  exact IsPushout.inl_isoIsPushout_hom _ _ _ _

theorem augV_weak (hA : Spectrum.IsStrictCofibration (initial.to A₀)) (hj : Spectrum.IsStrictCofibration j) :
    WOmega (augV j) := by
  have hA' := UnitAsm.isStrictCofibration_fromZero_of_initial A₀ hA
  have hB : genI.rlp.llp (initial.to (forgetSeqLeft.obj B₀)) := by
    rw [initial.hom_ext (initial.to (forgetSeqLeft.obj B₀)) (initial.to _ ≫ forgetSeqLeft.map j)]
    exact (genI.rlp.llp).comp_mem _ _ (VUCofiber.V_A_cof hA') (VUCofiber.V_i_cof j hj)
  exact WOmega.comp_mem _ _ (cofiberAugmentation_weak _ (VUCofiber.V_A_cof hA') hB (VUCofiber.V_i_cof j hj))
    (WOmega.of_iso _)

theorem V_target (hA : Spectrum.IsStrictCofibration (initial.to A₀)) (hj : Spectrum.IsStrictCofibration j)
    (q : ℤ) :
    Function.Exact ((trueGroups q).map (forgetSeqLeft.map j))
      ((trueGroups q).map (attachedBase intervalSpectrum (intervalEnd 0) (intervalEnd 1) (forgetSeqLeft.map j))) := by
  have hA' := UnitAsm.isStrictCofibration_fromZero_of_initial A₀ hA
  have hB : Spectrum.IsStrictCofibration (initial.to B₀) := by
    rw [initial.hom_ext (initial.to B₀) (initial.to A₀ ≫ j)]
    exact (cofibrations Spectrum.{0}).comp_mem _ _ hA hj
  have hC := VUCofiber.mappingCone_cof j hA' hj
  -- the `V`-row with third term `V (mappingCone j)`
  have e1 : Function.Exact ((trueGroups q).map (forgetSeqLeft.map j))
      ((trueGroups q).map (forgetSeqLeft.map (pushout.inl j (StableAdams.SequentialMappingCone.SequentialCone.inclusion A₀)))) :=
    CofBdry.exact_transfer _ _ _ (tau_bij hA q).2 (tau_bij hB q) (tau_bij hC q).1 (map_zero _)
      (fun x => tau_apply hA hB j q x) (fun y => tau_apply hB hC _ q y) (seq_target j hj q)
  -- through `V kappa` to `V (seqCofiber j)`
  have e2 := exact_postcomp _ (tg_bij _ (VUCofiber.V_kappa_WOmega j hA' hj) q).1 (map_zero _) e1
  have hk : forgetSeqLeft.map (pushout.inl j (StableAdams.SequentialMappingCone.SequentialCone.inclusion A₀)) ≫
      forgetSeqLeft.map (VUCofiber.kappa j) = forgetSeqLeft.map (pushout.inl j (Spectrum.toZero A₀)) := by
    rw [← Functor.map_comp, VUCofiber.inl_kappa]
  refine exact_of_postcomp _ (tg_bij _ (augV_weak j hA hj) q).1 (map_zero _) ?_
  convert e2 using 1
  funext y
  change ((trueGroups q).map _ ≫ (trueGroups q).map (augV j)) y = ((trueGroups q).map _ ≫ (trueGroups q).map _) y
  rw [← Functor.map_comp, ← Functor.map_comp, augV_base, hk]

/-! ### Sequential presentations of maps of cofibrant symmetric spectra -/

section Present

attribute [local instance] stableModelStructure

/-- An actual sequential presentation of `h : A ⟶ B`: stable fibrant replacements `RA`, `RB` with `Rh`, a strict
cofibration `j : A₀ ⟶ B₀` of strictly cofibrant sequential spectra, and the actual derived counits
`V A₀ ⟶ RA`, `V B₀ ⟶ RB` commuting with `V j` and `Rh`. -/
structure Pres {A B : SymmetricSpectrum} (h : A ⟶ B) where
  RA : SymmetricSpectrum
  RB : SymmetricSpectrum
  iA : A ⟶ RA
  iB : B ⟶ RB
  Rh : RA ⟶ RB
  w : h ≫ iB = iA ≫ Rh
  A₀ : Spectrum.{0}
  B₀ : Spectrum.{0}
  j : A₀ ⟶ B₀
  εA : forgetSeqLeft.obj A₀ ⟶ RA
  εB : forgetSeqLeft.obj B₀ ⟶ RB
  sq : forgetSeqLeft.map j ≫ εB = εA ≫ Rh
  hRA : IsCof RA
  hRB : IsCof RB
  hiA : WOmega iA
  hiB : WOmega iB
  hA₀ : Spectrum.IsStrictCofibration (initial.to A₀)
  hj : Spectrum.IsStrictCofibration j
  hεA : WOmega εA
  hεB : WOmega εB

theorem fibRepl (A : SymmetricSpectrum) (hA : IsCof A) :
    ∃ (R : SymmetricSpectrum) (i : A ⟶ R), IsCof R ∧ WOmega i ∧ J.rlp.llp i ∧ J.rlp (terminal.from R) := by
  let F := (trivialCofibrations SymmetricSpectrum).factorizationData (fibrations SymmetricSpectrum)
    (terminal.from A)
  have hi : genI.rlp.llp F.i ∧ WOmega F.i := F.hi
  have hp : J.rlp F.p := F.hp
  refine ⟨F.Z, F.i, ?_, hi.2, ?_, ?_⟩
  · change genI.rlp.llp (initial.to F.Z)
    rw [initial.hom_ext (initial.to F.Z) (initial.to A ≫ F.i)]
    exact (genI.rlp.llp).comp_mem _ _ hA hi.1
  · rw [llp_rlp_genJ_eq']
    exact hi
  · rw [show terminal.from F.Z = F.p from terminal.hom_ext _ _]
    exact hp

theorem present {A B : SymmetricSpectrum} (hA : IsCof A) (hB : IsCof B) (h : A ⟶ B) : Nonempty (Pres h) := by
  obtain ⟨RA, iA, hRA, hiA, hiA', hRAf⟩ := fibRepl A hA
  obtain ⟨RB, iB, hRB, hiB, -, hRBf⟩ := fibRepl B hB
  have csq : CommSq (h ≫ iB) iA (terminal.from RB) (terminal.from RA) := ⟨terminal.hom_ext _ _⟩
  have := hiA' _ hRBf
  let Rh := csq.lift
  have hw : h ≫ iB = iA ≫ Rh := csq.fac_left.symm
  obtain ⟨A₀, qA, hA₀, hqA⟩ := UnitAsm.cofibrantReplacement_exists (forgetSeq.obj RA)
  let F := StableAdams.GammaSpaceHomotopyTheory.StrictSequentialSpectrumModel.StrictModel.strictFact₁.factorizationData (qA ≫ forgetSeq.map Rh)
  have hj : Spectrum.IsStrictCofibration F.i := F.hi
  have hqB : seqLevelT F.p := UnitAsm.seqLevelT_of_trivialFibration _ F.hp
  have hB₀ : Spectrum.IsStrictCofibration (initial.to F.Z) := by
    rw [initial.hom_ext (initial.to F.Z) (initial.to A₀ ≫ F.i)]
    exact (cofibrations Spectrum.{0}).comp_mem _ _ hA₀ hj
  refine ⟨⟨RA, RB, iA, iB, Rh, hw, A₀, F.Z, F.i, (forgetSeqAdj.homEquiv _ _).symm qA,
    (forgetSeqAdj.homEquiv _ _).symm F.p, ?_, hRA, hRB, hiA, hiB, hA₀, hj,
    VUEquiv.derivedCounit hRAf qA hA₀ hqA, VUEquiv.derivedCounit hRBf F.p hB₀ hqB⟩⟩
  rw [← Adjunction.homEquiv_naturality_left_symm, F.fac, Adjunction.homEquiv_naturality_right_symm]

end Present

theorem V_cof_initial {X : Spectrum.{0}} (hX : Spectrum.IsStrictCofibration (initial.to X)) :
    IsCof (forgetSeqLeft.obj X) :=
  VUCofiber.V_A_cof (UnitAsm.isStrictCofibration_fromZero_of_initial X hX)

/-! ### The target exactness for symmetric spectra -/

theorem sym_target_of_pres {A B : SymmetricSpectrum} (hA : IsCof A) (hB : IsCof B) (h : A ⟶ B) (P : Pres h)
    (q : ℤ) :
    Function.Exact ((trueGroups q).map h)
      ((trueGroups q).map (attachedBase intervalSpectrum (intervalEnd 0) (intervalEnd 1) h)) := by
  have hB₀ : Spectrum.IsStrictCofibration (initial.to P.B₀) := by
    rw [initial.hom_ext (initial.to P.B₀) (initial.to P.A₀ ≫ P.j)]
    exact (cofibrations Spectrum.{0}).comp_mem _ _ P.hA₀ P.hj
  have eV := V_target P.j P.hA₀ P.hj q
  have hmV := attachedMap_weak (forgetSeqLeft.map P.j) P.Rh P.εA P.εB P.sq (V_cof_initial P.hA₀)
    (V_cof_initial hB₀) P.hRA P.hRB P.hεA P.hεB
  have eR : Function.Exact ((trueGroups q).map P.Rh)
      ((trueGroups q).map (attachedBase intervalSpectrum (intervalEnd 0) (intervalEnd 1) P.Rh)) := by
    refine CofBdry.exact_transfer _ _ _ (tg_bij _ P.hεA q).2 (tg_bij _ P.hεB q) (tg_bij _ hmV q).1 (map_zero _)
      (fun x => ?_) (fun y => ?_) eV
    · change ((trueGroups q).map P.εA ≫ (trueGroups q).map P.Rh) x =
        ((trueGroups q).map (forgetSeqLeft.map P.j) ≫ (trueGroups q).map P.εB) x
      rw [← Functor.map_comp, ← Functor.map_comp, P.sq]
    · change ((trueGroups q).map P.εB ≫ (trueGroups q).map _) y = ((trueGroups q).map _ ≫ (trueGroups q).map _) y
      rw [← Functor.map_comp, ← Functor.map_comp, attachedMap_base]
  have hmA := attachedMap_weak h P.Rh P.iA P.iB P.w hA hB P.hRA P.hRB P.hiA P.hiB
  refine CofBdry.exact_transfer' _ _ _ (tg_bij _ P.hiA q).2 (tg_bij _ P.hiB q) (tg_bij _ hmA q).1 (map_zero _)
    (fun x => ?_) (fun y => ?_) eR
  · change ((trueGroups q).map P.iA ≫ (trueGroups q).map P.Rh) x = ((trueGroups q).map h ≫ (trueGroups q).map P.iB) x
    rw [← Functor.map_comp, ← Functor.map_comp, P.w]
  · change ((trueGroups q).map P.iB ≫ (trueGroups q).map _) y = ((trueGroups q).map _ ≫ (trueGroups q).map _) y
    rw [← Functor.map_comp, ← Functor.map_comp, attachedMap_base]

/-- **Exactness of `π_q^{true} A → π_q^{true} B → π_q^{true} C(h)`** for every map `h` of cofibrant symmetric
spectra and every integer `q` (actual `attachedCone`, `attachedBase`). -/
theorem sym_target {A B : SymmetricSpectrum} (hA : IsCof A) (hB : IsCof B) (h : A ⟶ B) (q : ℤ) :
    Function.Exact ((trueGroups q).map h)
      ((trueGroups q).map (attachedBase intervalSpectrum (intervalEnd 0) (intervalEnd 1) h)) :=
  sym_target_of_pres hA hB h (present hA hB h).some q

open StableAdams.AlgebraicPermutativeCategories.CoefProduct.Ho in
/-- **The first clause of `CofiberExactH`, unconditionally.** -/
theorem cofiberExactH_target (A B : CofSp) (h : A.obj ⟶ B.obj) (q : ℤ) :
    Function.Exact (pmap q (cofibrantToMonoidalHo.map (cofHom (X := A) (Y := B) h)))
      (pmap q (cofibrantToMonoidalHo.map (CofBdry.baseC h))) := by
  refine CofBdry.exact_transfer' (Φ0 q A) (Φ0 q B) (Φ0 q (CofBdry.cofC h)) (Φ0 q A).surjective
    (Φ0 q B).bijective (Φ0 q _).injective (map_zero _) (fun x => ?_) (fun y => ?_)
    (sym_target A.property B.property h q)
  · rw [Φ0_natural, Hom.cofHom_hom]
  · rw [Φ0_natural]
    rfl

end StableAdams.AlgebraicPermutativeCategories.CoefProduct.LesTarget
