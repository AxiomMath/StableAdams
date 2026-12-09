module

public import StableAdams.AlgebraicTopology.Spectra.Homology.LongExactSequence.BoundaryNaturality
public import StableAdams.AlgebraicTopology.Spectra.Homology.LongExactSequence.PuppeExactAtTarget
import StableAdams.AlgebraicTopology.Spectra.Homology.LongExactSequence.SequentialConeComparison
import StableAdams.AlgebraicTopology.Spectra.Homology.LongExactSequence.Exactness
import StableAdams.AlgebraicTopology.Spectra.Sequential.MappingCone.BoundaryFormula
import StableAdams.AlgebraicTopology.Spectra.Symmetric.MonoidAxiom.Stable
import StableAdams.AlgebraicTopology.Spectra.Symmetric.MappingCone.HomotopyInvariance
import StableAdams.AlgebraicTopology.Spectra.Sequential.CofiberSequence.Rotation
import StableAdams.AlgebraicTopology.Spectra.Symmetric.SequentialComparison.DerivedUnit.CofibrantOfFree
import StableAdams.AlgebraicTopology.Spectra.Symmetric.StableModelStructure.Factorization
import StableAdams.AlgebraicTopology.Spectra.Symmetric.SequentialComparison.DerivedUnit.Truncation
import StableAdams.AlgebraicTopology.Spectra.Symmetric.StableEquivalence.CofibrantDetection
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Exactness of the actual symmetric Puppe sequence at the cone and at the suspension

Inputs: the sequential exactness `StableAdams.SequentialMappingCone.DerivedCofiber.exact_at_cone`,
`exact_at_source` with the boundary identification `boundary_quotient_formula` (the Mayer–Vietoris
boundary is the actual `mappingConeCollapse` followed by `OrderedStableSuspension.Positive.sIso.inv`) and its
naturality `sIso_inv_natural`; the cross-model squares `ConeV.κC_base`, `κC_collapse`, `κS_natural`.

* `seq_cone`, `seq_susp`: `π_q B → π_q C(j) → π_q ΣA → π_q ΣB` (actual sequential inclusion, collapse, suspension)
  is exact at `C(j)` and at `ΣA`;
* `V_cone`, `V_susp`: the same for the internal cone, collapse and suspension of `V j` on `π^{true}`;
* **`sym_cone`**, **`sym_susp`**: for every map `h` of cofibrant symmetric spectra and every integer `q`,
  `π_q^{true} B → π_q^{true} C(h) → π_q^{true} ΣA → π_q^{true} ΣB` is exact at `C(h)` and at `ΣA`.
-/

open CategoryTheory Limits MonoidalCategory MorphismProperty HomotopicalAlgebra

set_option backward.isDefEq.respectTransparency false

attribute [-instance] CategoryTheory.catToReflQuiver

noncomputable section

namespace StableAdams.AlgebraicPermutativeCategories.CoefProduct.LesCone

open StableAdams.GammaSpaceHomotopyTheory (Spectrum PtSSet)
open StableAdams.AlgebraicPermutativeCategories.SimplicialSymmetricSpectra StableAdams.SectionedFibrationClassification.SymSp StableAdams.SectionedFibrationClassification.SymStab StableAdams.ConnectiveComplexKTheory.SymStab
open StableAdams.SectionedFibrationClassification.CWedge StableAdams.IntervalObjectMappingCone StableAdams.SymmetricMonoidalLocalization.DerivedSymmetric
open StableAdams.AlgebraicPermutativeCategories.CoefProduct.LesTarget StableAdams.AlgebraicPermutativeCategories.CoefProduct.ConeV
open scoped ZeroObject

attribute [local instance] StableAdams.GammaSpaceHomotopyTheory.StrictSequentialSpectrumModel.StrictModel.categoryWithWeakEquivalences
  StableAdams.GammaSpaceHomotopyTheory.StrictSequentialSpectrumModel.StrictModel.categoryWithFibrations StableAdams.GammaSpaceHomotopyTheory.StrictSequentialSpectrumModel.StrictModel.categoryWithCofibrations
  StableAdams.GammaSpaceHomotopyTheory.StrictSequentialSpectrumModel.StrictModel.strictModel

variable {A₀ B₀ : Spectrum.{0}} (j : A₀ ⟶ B₀)

/-! ### The sequential row -/

theorem seq_cone (hj : Spectrum.IsStrictCofibration j) (q : ℤ) :
    Function.Exact (Spectrum.stableHomotopyGroupMap (pushout.inl j (StableAdams.SequentialMappingCone.SequentialCone.inclusion A₀)) q)
      (Spectrum.stableHomotopyGroupMap (StableAdams.SequentialMappingCone.SequentialCone.mappingConeCollapse j) q) := by
  have : ∀ n, Mono (PtSSet.toSSet.map ((CategoryTheory.Arrow.mk j).hom.f n)) := fun n =>
    (StableAdams.GammaSpaceHomotopyTheory.DegreewiseHammockComparison.StrictDet.mono_toSSet_iff (j.f n)).2 (hj.mono_f n)
  have h := StableAdams.SequentialMappingCone.DerivedCofiber.exact_at_cone (CategoryTheory.Arrow.mk j) q
  rw [StableAdams.SequentialMappingCone.DerivedCofiber.boundary_quotient_formula] at h
  refine exact_of_postcomp ((StableAdams.SequentialMappingCone.OrderedStableSuspension.Positive.sIso A₀ q).inv)
    ((ConcreteCategory.isIso_iff_bijective _).1 inferInstance).1 (map_zero _) ?_
  exact h

theorem seq_susp (hj : Spectrum.IsStrictCofibration j) (q : ℤ) :
    Function.Exact (Spectrum.stableHomotopyGroupMap (StableAdams.SequentialMappingCone.SequentialCone.mappingConeCollapse j) q)
      (Spectrum.stableHomotopyGroupMap (StableAdams.SequentialMappingCone.SequentialCone.suspensionFunctor.map j) q) := by
  have : ∀ n, Mono (PtSSet.toSSet.map ((CategoryTheory.Arrow.mk j).hom.f n)) := fun n =>
    (StableAdams.GammaSpaceHomotopyTheory.DegreewiseHammockComparison.StrictDet.mono_toSSet_iff (j.f n)).2 (hj.mono_f n)
  have h := StableAdams.SequentialMappingCone.DerivedCofiber.exact_at_source (CategoryTheory.Arrow.mk j) q
  rw [StableAdams.SequentialMappingCone.DerivedCofiber.boundary_quotient_formula] at h
  have hA := (ConcreteCategory.isIso_iff_bijective
    (StableAdams.SequentialMappingCone.OrderedStableSuspension.Positive.sIso A₀ q).inv).1 inferInstance
  have hB := (ConcreteCategory.isIso_iff_bijective
    (StableAdams.SequentialMappingCone.OrderedStableSuspension.Positive.sIso B₀ q).inv).1 inferInstance
  refine CofBdry.exact_transfer' id (StableAdams.SequentialMappingCone.OrderedStableSuspension.Positive.sIso A₀ q).inv
    (StableAdams.SequentialMappingCone.OrderedStableSuspension.Positive.sIso B₀ q).inv Function.surjective_id hA hB.1 (map_zero _)
    (fun x => rfl) (fun y => ?_) h
  have e := ConcreteCategory.congr_hom
    (StableAdams.SequentialMappingCone.OrderedStableSuspension.Positive.sIso_inv_natural j q) y
  exact e.symm

/-! ### Strict cofibrancy -/

theorem susp_cof {X : Spectrum.{0}} (hX : Spectrum.IsStrictCofibration (initial.to X)) :
    Spectrum.IsStrictCofibration (initial.to (StableAdams.SequentialMappingCone.SequentialCone.suspension X)) := by
  have hX' := UnitAsm.isStrictCofibration_fromZero_of_initial X hX
  have hi := StableAdams.SequentialMappingCone.SequentialCone.inclusion_strict_cofibration X hX'
  have h0 : Spectrum.IsStrictCofibration (Spectrum.fromZero (StableAdams.SequentialMappingCone.SequentialCone.suspension X)) :=
    (cofibrations Spectrum.{0}).of_isPushout (StableAdams.ConnectiveComplexKTheory.CovExact.suspension_isPushout X).flip hi
  exact Trunc.isStrictCofibration_initial_of_fromZero _ h0

/-! ### The `V`-image row -/

theorem V_cone (hA : Spectrum.IsStrictCofibration (initial.to A₀)) (hj : Spectrum.IsStrictCofibration j) (q : ℤ) :
    Function.Exact ((trueGroups q).map (attachedBase intervalSpectrum (intervalEnd 0) (intervalEnd 1) (forgetSeqLeft.map j)))
      ((trueGroups q).map (attachedCollapse intervalSpectrum (intervalEnd 0) (intervalEnd 1) (forgetSeqLeft.map j))) := by
  have hA' := UnitAsm.isStrictCofibration_fromZero_of_initial A₀ hA
  have hB : Spectrum.IsStrictCofibration (initial.to B₀) := by
    rw [initial.hom_ext (initial.to B₀) (initial.to A₀ ≫ j)]
    exact (cofibrations Spectrum.{0}).comp_mem _ _ hA hj
  have hC := VUCofiber.mappingCone_cof j hA' hj
  have hS := susp_cof hA
  refine CofBdry.exact_transfer (tau hB q).hom (fun y => (trueGroups q).map (κC j).hom ((tau hC q).hom y))
    (fun z => (trueGroups q).map (κS A₀).hom ((tau hS q).hom z)) (tau_bij hB q).2
    ((tg_bij _ (WOmega.of_iso (κC j)) q).comp (tau_bij hC q))
    ((tg_bij _ (WOmega.of_iso (κS A₀)) q).comp (tau_bij hS q)).1 (by simp) (fun x => ?_) (fun y => ?_)
    (seq_cone j hj q)
  · have e1 := tau_apply hB hC (pushout.inl j (StableAdams.SequentialMappingCone.SequentialCone.inclusion A₀)) q x
    have e2 := ConcreteCategory.congr_hom (congrArg (trueGroups q).map (κC_base j)) ((tau hB q).hom x)
    rw [Functor.map_comp, ConcreteCategory.comp_apply] at e2
    exact e2.symm.trans (congrArg _ e1)
  · have e1 := tau_apply hC hS (StableAdams.SequentialMappingCone.SequentialCone.mappingConeCollapse j) q y
    have e2 := ConcreteCategory.congr_hom (congrArg (trueGroups q).map (κC_collapse j)) ((tau hC q).hom y)
    rw [Functor.map_comp, ConcreteCategory.comp_apply, Functor.map_comp, ConcreteCategory.comp_apply] at e2
    exact e2.symm.trans (congrArg _ e1)

theorem V_susp (hA : Spectrum.IsStrictCofibration (initial.to A₀)) (hj : Spectrum.IsStrictCofibration j) (q : ℤ) :
    Function.Exact ((trueGroups q).map (attachedCollapse intervalSpectrum (intervalEnd 0) (intervalEnd 1) (forgetSeqLeft.map j)))
      ((trueGroups q).map (CofBdry.suspMap (forgetSeqLeft.map j))) := by
  have hA' := UnitAsm.isStrictCofibration_fromZero_of_initial A₀ hA
  have hB : Spectrum.IsStrictCofibration (initial.to B₀) := by
    rw [initial.hom_ext (initial.to B₀) (initial.to A₀ ≫ j)]
    exact (cofibrations Spectrum.{0}).comp_mem _ _ hA hj
  have hC := VUCofiber.mappingCone_cof j hA' hj
  have hSA := susp_cof hA
  have hSB := susp_cof hB
  refine CofBdry.exact_transfer (fun y => (trueGroups q).map (κC j).hom ((tau hC q).hom y))
    (fun z => (trueGroups q).map (κS A₀).hom ((tau hSA q).hom z))
    (fun z => (trueGroups q).map (κS B₀).hom ((tau hSB q).hom z))
    ((tg_bij _ (WOmega.of_iso (κC j)) q).comp (tau_bij hC q)).2
    ((tg_bij _ (WOmega.of_iso (κS A₀)) q).comp (tau_bij hSA q))
    ((tg_bij _ (WOmega.of_iso (κS B₀)) q).comp (tau_bij hSB q)).1 (by simp) (fun x => ?_) (fun y => ?_)
    (seq_susp j hj q)
  · have e1 := tau_apply hC hSA (StableAdams.SequentialMappingCone.SequentialCone.mappingConeCollapse j) q x
    have e2 := ConcreteCategory.congr_hom (congrArg (trueGroups q).map (κC_collapse j)) ((tau hC q).hom x)
    rw [Functor.map_comp, ConcreteCategory.comp_apply, Functor.map_comp, ConcreteCategory.comp_apply] at e2
    exact e2.symm.trans (congrArg _ e1)
  · have e1 := tau_apply hSA hSB (StableAdams.SequentialMappingCone.SequentialCone.suspensionFunctor.map j) q y
    have e2 := ConcreteCategory.congr_hom (congrArg (trueGroups q).map (κS_natural j)) ((tau hSA q).hom y)
    rw [Functor.map_comp, ConcreteCategory.comp_apply, Functor.map_comp, ConcreteCategory.comp_apply] at e2
    exact e2.symm.trans (congrArg _ e1)

/-! ### Suspension maps -/

theorem suspMap_eq {X Y : SymmetricSpectrum} (f : X ⟶ Y) :
    CofBdry.suspMap f = (CofBdry.suspTensorIso X).hom ≫ f ▷ (freeSpectrum 0).obj PointedSSet.circle ≫
      (CofBdry.suspTensorIso Y).inv := by
  rw [← Category.assoc, ← CofBdry.suspTensorIso_natural, Category.assoc, Iso.hom_inv_id, Category.comp_id]

theorem suspMap_comp {X Y Z : SymmetricSpectrum} (f : X ⟶ Y) (g : Y ⟶ Z) :
    CofBdry.suspMap f ≫ CofBdry.suspMap g = CofBdry.suspMap (f ≫ g) := by
  rw [suspMap_eq, suspMap_eq, suspMap_eq, comp_whiskerRight]
  simp only [Category.assoc, Iso.inv_hom_id_assoc]

theorem suspMap_weak {X Y : SymmetricSpectrum} (f : X ⟶ Y) (hX : IsCof X) (hY : IsCof Y) (hf : WOmega f) :
    WOmega (CofBdry.suspMap f) := by
  rw [suspMap_eq]
  refine WOmega.comp_mem _ _ (WOmega.of_iso _) (WOmega.comp_mem _ _ ?_ (WOmega.of_iso (CofBdry.suspTensorIso Y).symm))
  exact whiskerRight_WOmega_of_cof (StableAdams.SymmetricMonoidalLocalization.StableMonoid.free_genI_cof 0 PointedSSet.circle)
    f hX hY hf

/-! ### The symmetric rows -/

theorem sym_cone_of_pres {A B : SymmetricSpectrum} (hA : IsCof A) (hB : IsCof B) (h : A ⟶ B) (P : Pres h) (q : ℤ) :
    Function.Exact ((trueGroups q).map (attachedBase intervalSpectrum (intervalEnd 0) (intervalEnd 1) h))
      ((trueGroups q).map (attachedCollapse intervalSpectrum (intervalEnd 0) (intervalEnd 1) h)) := by
  have hB₀ : Spectrum.IsStrictCofibration (initial.to P.B₀) := by
    rw [initial.hom_ext (initial.to P.B₀) (initial.to P.A₀ ≫ P.j)]
    exact (cofibrations Spectrum.{0}).comp_mem _ _ P.hA₀ P.hj
  have hmV := attachedMap_weak (forgetSeqLeft.map P.j) P.Rh P.εA P.εB P.sq (V_cof_initial P.hA₀)
    (V_cof_initial hB₀) P.hRA P.hRB P.hεA P.hεB
  have hsV := suspMap_weak P.εA (V_cof_initial P.hA₀) P.hRA P.hεA
  have eR : Function.Exact ((trueGroups q).map (attachedBase intervalSpectrum (intervalEnd 0) (intervalEnd 1) P.Rh))
      ((trueGroups q).map (attachedCollapse intervalSpectrum (intervalEnd 0) (intervalEnd 1) P.Rh)) := by
    refine CofBdry.exact_transfer _ _ _ (tg_bij _ P.hεB q).2 (tg_bij _ hmV q) (tg_bij _ hsV q).1 (map_zero _)
      (fun x => ?_) (fun y => ?_) (V_cone P.j P.hA₀ P.hj q)
    · change ((trueGroups q).map P.εB ≫ (trueGroups q).map _) x = ((trueGroups q).map _ ≫ (trueGroups q).map _) x
      rw [← Functor.map_comp, ← Functor.map_comp, attachedMap_base]
    · change ((trueGroups q).map _ ≫ (trueGroups q).map _) y = ((trueGroups q).map _ ≫ (trueGroups q).map _) y
      rw [← Functor.map_comp, ← Functor.map_comp, attachedCollapse_natural]
  have hmA := attachedMap_weak h P.Rh P.iA P.iB P.w hA hB P.hRA P.hRB P.hiA P.hiB
  have hsA := suspMap_weak P.iA hA P.hRA P.hiA
  refine CofBdry.exact_transfer' _ _ _ (tg_bij _ P.hiB q).2 (tg_bij _ hmA q) (tg_bij _ hsA q).1 (map_zero _)
    (fun x => ?_) (fun y => ?_) eR
  · change ((trueGroups q).map P.iB ≫ (trueGroups q).map _) x = ((trueGroups q).map _ ≫ (trueGroups q).map _) x
    rw [← Functor.map_comp, ← Functor.map_comp, attachedMap_base]
  · change ((trueGroups q).map _ ≫ (trueGroups q).map _) y = ((trueGroups q).map _ ≫ (trueGroups q).map _) y
    rw [← Functor.map_comp, ← Functor.map_comp, attachedCollapse_natural]

theorem sym_susp_of_pres {A B : SymmetricSpectrum} (hA : IsCof A) (hB : IsCof B) (h : A ⟶ B) (P : Pres h) (q : ℤ) :
    Function.Exact ((trueGroups q).map (attachedCollapse intervalSpectrum (intervalEnd 0) (intervalEnd 1) h))
      ((trueGroups q).map (CofBdry.suspMap h)) := by
  have hB₀ : Spectrum.IsStrictCofibration (initial.to P.B₀) := by
    rw [initial.hom_ext (initial.to P.B₀) (initial.to P.A₀ ≫ P.j)]
    exact (cofibrations Spectrum.{0}).comp_mem _ _ P.hA₀ P.hj
  have hmV := attachedMap_weak (forgetSeqLeft.map P.j) P.Rh P.εA P.εB P.sq (V_cof_initial P.hA₀)
    (V_cof_initial hB₀) P.hRA P.hRB P.hεA P.hεB
  have hsA := suspMap_weak P.εA (V_cof_initial P.hA₀) P.hRA P.hεA
  have hsB := suspMap_weak P.εB (V_cof_initial hB₀) P.hRB P.hεB
  have eR : Function.Exact ((trueGroups q).map (attachedCollapse intervalSpectrum (intervalEnd 0) (intervalEnd 1) P.Rh))
      ((trueGroups q).map (CofBdry.suspMap P.Rh)) := by
    refine CofBdry.exact_transfer _ _ _ (tg_bij _ hmV q).2 (tg_bij _ hsA q) (tg_bij _ hsB q).1 (map_zero _)
      (fun x => ?_) (fun y => ?_) (V_susp P.j P.hA₀ P.hj q)
    · change ((trueGroups q).map _ ≫ (trueGroups q).map _) x = ((trueGroups q).map _ ≫ (trueGroups q).map _) x
      rw [← Functor.map_comp, ← Functor.map_comp, attachedCollapse_natural]
    · change ((trueGroups q).map _ ≫ (trueGroups q).map _) y = ((trueGroups q).map _ ≫ (trueGroups q).map _) y
      rw [← Functor.map_comp, ← Functor.map_comp, suspMap_comp, suspMap_comp, P.sq]
  have hmA := attachedMap_weak h P.Rh P.iA P.iB P.w hA hB P.hRA P.hRB P.hiA P.hiB
  have hsA' := suspMap_weak P.iA hA P.hRA P.hiA
  have hsB' := suspMap_weak P.iB hB P.hRB P.hiB
  refine CofBdry.exact_transfer' _ _ _ (tg_bij _ hmA q).2 (tg_bij _ hsA' q) (tg_bij _ hsB' q).1 (map_zero _)
    (fun x => ?_) (fun y => ?_) eR
  · change ((trueGroups q).map _ ≫ (trueGroups q).map _) x = ((trueGroups q).map _ ≫ (trueGroups q).map _) x
    rw [← Functor.map_comp, ← Functor.map_comp, attachedCollapse_natural]
  · change ((trueGroups q).map _ ≫ (trueGroups q).map _) y = ((trueGroups q).map _ ≫ (trueGroups q).map _) y
    rw [← Functor.map_comp, ← Functor.map_comp, suspMap_comp, suspMap_comp, P.w]

/-- **Exactness at `C(h)`**: `π_q^{true} B → π_q^{true} C(h) → π_q^{true} ΣA` (actual base and collapse). -/
theorem sym_cone {A B : SymmetricSpectrum} (hA : IsCof A) (hB : IsCof B) (h : A ⟶ B) (q : ℤ) :
    Function.Exact ((trueGroups q).map (attachedBase intervalSpectrum (intervalEnd 0) (intervalEnd 1) h))
      ((trueGroups q).map (attachedCollapse intervalSpectrum (intervalEnd 0) (intervalEnd 1) h)) :=
  sym_cone_of_pres hA hB h (present hA hB h).some q

/-- **Exactness at `ΣA`**: `π_q^{true} C(h) → π_q^{true} ΣA → π_q^{true} ΣB` (actual collapse and suspension). -/
theorem sym_susp {A B : SymmetricSpectrum} (hA : IsCof A) (hB : IsCof B) (h : A ⟶ B) (q : ℤ) :
    Function.Exact ((trueGroups q).map (attachedCollapse intervalSpectrum (intervalEnd 0) (intervalEnd 1) h))
      ((trueGroups q).map (CofBdry.suspMap h)) :=
  sym_susp_of_pres hA hB h (present hA hB h).some q

end StableAdams.AlgebraicPermutativeCategories.CoefProduct.LesCone
