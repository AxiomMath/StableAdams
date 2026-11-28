module

public import StableAdams.AlgebraicTopology.Spectra.Sequential.StableHomotopyGroup.Basic
import StableAdams.Topology.Homotopy.HomotopyGroup.LoopMapWeakEquivalence
import StableAdams.AlgebraicTopology.Spectra.Sequential.OmegaSpectrum.StableIffLevelEquivalence
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory Limits Simplicial
open StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.Spectrum StableAdams.GammaSpaceHomotopyTheory.PtSSet StableAdams.GammaSpaceHomotopyTheory.RealizationPiZero

noncomputable section
universe u

namespace StableAdams.EvenPicardSpectrum

private def pointClass {X : Type u} [TopologicalSpace X] {base : X} (x : X) :
    HomotopyGroup (Fin 0) X base :=
  Quotient.mk _ ⟨ContinuousMap.const _ x, fun _ ⟨i, _⟩ => i.elim0⟩

private theorem pointClass_surjective {X : Type u} [TopologicalSpace X] (base : X) :
    Function.Surjective (pointClass (base := base)) := by
  intro a
  induction a using Quotient.inductionOn with
  | h cube =>
    exact ⟨cube (fun i => i.elim0), congrArg (Quotient.mk _) (Subtype.ext
      (ContinuousMap.ext fun y => congrArg cube.1 (Subsingleton.elim _ _)))⟩

private theorem suspZero_bijective (E : Spectrum.{u}) (hE : E.IsOmegaSpectrum) :
    Function.Bijective (E.suspMap 0 0) := by
  have eq : E.suspMap 0 0 =
      (RelativeCategoryHammocks.LoopWeak.unitFinEquiv _ ∘ RelativeCategoryHammocks.LoopWeak.pathComponentsEquiv _) ∘
        zerothMap (E.realAdjoint 0) ∘ HomotopyGroup.pi0EquivZerothHomotopy := by
    funext a
    obtain ⟨x, rfl⟩ := pointClass_surjective (E.rb 0) a
    apply congrArg (Quotient.mk _)
    apply Subtype.ext
    apply ContinuousMap.ext
    intro _
    rfl
  rw [eq]
  exact ((RelativeCategoryHammocks.LoopWeak.unitFinEquiv _).bijective.comp
    (RelativeCategoryHammocks.LoopWeak.pathComponentsEquiv _).bijective).comp
    ((hE 0).1.comp HomotopyGroup.pi0EquivZerothHomotopy.bijective)

private def stableClass (E : Spectrum.{u})
    (a : HomotopyGroup (Fin 0) (SSet.toTop.obj (toSSet.obj (E.E 0))) (E.rb 0)) :
    E.stableHomotopyGroup 0 :=
  (colimit.ι (E.stableDiagram 0) 0).hom (Additive.ofMul (E.suspMap 1 1 (E.suspMap 0 0 a)))

private theorem stableClass_bijective (E : Spectrum.{u}) (hE : E.IsOmegaSpectrum) :
    Function.Bijective (stableClass E) := by
  have hι : Function.Bijective (colimit.ι (E.stableDiagram 0) 0) := by
    apply RelativeCategoryHammocks.bijective_colimit_ι
    apply RelativeCategoryHammocks.bijective_map_of_succ
    intro k
    rw [stableDiagram_map_succ]
    exact (Additive.ofMul.bijective.comp (RelativeCategoryHammocks.bijective_suspMap hE _ _)).comp
      Additive.toMul.bijective
  exact hι.comp (Additive.ofMul.bijective.comp
    ((RelativeCategoryHammocks.bijective_suspMap hE 1 0).comp (suspZero_bijective E hE)))

private theorem stableClass_natural {E F : Spectrum.{u}} (f : E ⟶ F)
    (a : HomotopyGroup (Fin 0) (SSet.toTop.obj (toSSet.obj (E.E 0))) (E.rb 0)) :
    stableHomotopyGroupMap f 0 (stableClass E a) = stableClass F (RelativeCategoryHammocks.lev f 0 0 a) := by
  have eq := (ConcreteCategory.congr_hom (ι_colimMap (stableDiagramMap f 0) 0)
    (Additive.ofMul (E.suspMap 1 1 (E.suspMap 0 0 a))))
  refine eq.trans ?_
  change (colimit.ι (F.stableDiagram 0) 0).hom
    (Additive.ofMul (RelativeCategoryHammocks.lev f 2 2 (E.suspMap 1 1 (E.suspMap 0 0 a)))) = _
  unfold stableClass
  exact congrArg (fun z => (colimit.ι (F.stableDiagram 0) 0).hom (Additive.ofMul z))
    ((congrFun (RelativeCategoryHammocks.suspMap_naturality f 1 1) (E.suspMap 0 0 a)).symm.trans
      (congrArg (F.suspMap 1 1) (congrFun (RelativeCategoryHammocks.suspMap_naturality f 0 0) a).symm))

private theorem piZero_natural {E F : Spectrum.{u}} (f : E ⟶ F)
    (a : HomotopyGroup (Fin 0) (SSet.toTop.obj (toSSet.obj (E.E 0))) (E.rb 0)) :
    piZeroRealizationEquiv _ (HomotopyGroup.pi0EquivZerothHomotopy (RelativeCategoryHammocks.lev f 0 0 a)) =
      SSet.mapπ₀ (toSSet.map (f.f 0)) (piZeroRealizationEquiv _
        (HomotopyGroup.pi0EquivZerothHomotopy a)) := by
  have e := piZeroRealizationEquiv_symm_naturality (toSSet.map (f.f 0))
    (piZeroRealizationEquiv _ (HomotopyGroup.pi0EquivZerothHomotopy a))
  apply (piZeroRealizationEquiv _).symm.injective
  rw [Equiv.symm_apply_apply, e, Equiv.symm_apply_apply]
  obtain ⟨x, rfl⟩ := pointClass_surjective (E.rb 0) a
  rfl

/-- The stable class of a component of the level-zero simplicial set of an Ω-spectrum. -/
def stableZeroComponents (E : Spectrum.{u}) (hE : E.IsOmegaSpectrum) :
    (toSSet.obj (E.E 0)).π₀ ≃ E.stableHomotopyGroup 0 :=
  (piZeroRealizationEquiv _).symm.trans
    ((HomotopyGroup.pi0EquivZerothHomotopy (x := E.rb 0)).symm.trans
      (Equiv.ofBijective _ (stableClass_bijective E hE)))

/-- A map of Ω-spectra carries the stable class of a level-zero component
to the stable class of its image. -/
theorem stableZeroComponents_natural {E F : Spectrum.{u}}
    (hE : E.IsOmegaSpectrum) (hF : F.IsOmegaSpectrum) (f : E ⟶ F)
    (a : (toSSet.obj (E.E 0)).π₀) :
    stableHomotopyGroupMap f 0 (stableZeroComponents E hE a) =
      stableZeroComponents F hF (SSet.mapπ₀ (toSSet.map (f.f 0)) a) := by
  let e := (HomotopyGroup.pi0EquivZerothHomotopy (x := E.rb 0)).trans
    (piZeroRealizationEquiv (toSSet.obj (E.E 0)))
  let d := (HomotopyGroup.pi0EquivZerothHomotopy (x := F.rb 0)).trans
    (piZeroRealizationEquiv (toSSet.obj (F.E 0)))
  have h := piZero_natural f (e.symm a)
  change d (RelativeCategoryHammocks.lev f 0 0 (e.symm a)) =
    SSet.mapπ₀ (toSSet.map (f.f 0)) (e (e.symm a)) at h
  rw [Equiv.apply_symm_apply] at h
  exact (stableClass_natural f (e.symm a)).trans
    (congrArg (stableClass F) ((d.symm_apply_apply _).symm.trans (congrArg d.symm h)))

/-- For actual Ω-spectra, stable degree zero detects exactly the components of the level-zero map. -/
theorem stableHomotopyGroupMap_zero_bijective_iff_components {E F : Spectrum.{u}}
    (hE : E.IsOmegaSpectrum) (hF : F.IsOmegaSpectrum) (f : E ⟶ F) :
    Function.Bijective (stableHomotopyGroupMap f 0) ↔ Function.Bijective (SSet.mapπ₀ (toSSet.map (f.f 0))) := by
  let src := (HomotopyGroup.pi0EquivZerothHomotopy (x := E.rb 0)).trans
    (piZeroRealizationEquiv (toSSet.obj (E.E 0)))
  let tgt := (HomotopyGroup.pi0EquivZerothHomotopy (x := F.rb 0)).trans
    (piZeroRealizationEquiv (toSSet.obj (F.E 0)))
  have eq₁ : ⇑(stableHomotopyGroupMap f 0) ∘ stableClass E = stableClass F ∘ RelativeCategoryHammocks.lev f 0 0 :=
    funext (stableClass_natural f)
  have eq₂ : tgt ∘ RelativeCategoryHammocks.lev f 0 0 = SSet.mapπ₀ (toSSet.map (f.f 0)) ∘ src :=
    funext (piZero_natural f)
  rw [← Function.Bijective.of_comp_iff (stableHomotopyGroupMap f 0) (stableClass_bijective E hE),
    eq₁, Function.Bijective.of_comp_iff' (stableClass_bijective F hF),
    ← Function.Bijective.of_comp_iff' tgt.bijective, eq₂,
    Function.Bijective.of_comp_iff _ src.bijective]

end StableAdams.EvenPicardSpectrum
