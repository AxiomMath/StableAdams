module

public import StableAdams.AlgebraicTopology.Spectra.Symmetric.Module.Basic
public import StableAdams.AlgebraicTopology.Spectra.Symmetric.StableModelStructure.Monoidal.MonoidAxiom
import Mathlib.Tactic.TypeStar
import StableAdams.AlgebraicTopology.Spectra.Symmetric.StableEquivalence.Retracts
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Acyclicity of the transferred generating trivial cofibrations (monoid axiom)

* `colimitsOfShape_strictMap_le`: for a functor `F` preserving coproducts of shape `J` and a class `P` stable
  under such coproducts, coproducts of `F`-images of `P`-maps are (isomorphic to) `F`-images of `P`-maps;
* `coproducts_JK_le`: coproducts of `JK`-maps are isomorphic to free maps `K ⊗ g` with `g` a `J`-cofibration;
* **`llp_rlp_JK_le_WK`**: every `JK`-cofibration of `K`-modules is an underlying stable equivalence. The
  forgetful functor creates pushouts and transfinite compositions, so it carries relative `JK`-cell complexes to
  transfinite compositions of pushouts of maps `K ◁ g`, `g` a `J`-cofibration; the monoid axiom
  (`stable_monoid_axiom`) concludes, and retracts are absorbed by `WOmega`.
-/

open CategoryTheory Limits MonoidalCategory MorphismProperty HomotopicalAlgebra MonObj

noncomputable section

namespace StableAdams.ConnectiveComplexKTheory.ModStab

open StableAdams.AlgebraicPermutativeCategories.SimplicialSymmetricSpectra StableAdams.SectionedFibrationClassification.SymSp StableAdams.SectionedFibrationClassification.SymStab StableAdams.ConnectiveComplexKTheory.SymStab

/-- Coproducts of `F`-images of `P`-maps are isomorphic to `F`-images of `P`-maps. -/
theorem colimitsOfShape_strictMap_le {C D : Type*} [Category C] [Category D] (F : C ⥤ D) (I : Type*)
    [HasColimitsOfShape (Discrete I) C] [PreservesColimitsOfShape (Discrete I) F]
    (P : MorphismProperty C) [P.IsStableUnderCoproductsOfShape I] :
    (P.strictMap F).colimitsOfShape (Discrete I) ≤ P.map F := by
  rintro _ _ _ ⟨X₁, X₂, c₁, c₂, h₁, h₂, f, hf⟩
  have key : ∀ {X Y : D} (u : X ⟶ Y), P.strictMap F u →
      ∃ (A B : C) (g : A ⟶ B), P g ∧
        Nonempty (CategoryTheory.Arrow.mk u ≅ CategoryTheory.Arrow.mk (F.map g)) := by
    rintro _ _ _ ⟨hg⟩
    exact ⟨_, _, _, hg, ⟨Iso.refl _⟩⟩
  choose A B g hg e using fun j : Discrete I => key (f.app j) (hf j)
  let Y₁ : Discrete I ⥤ C := Discrete.functor fun j => A ⟨j⟩
  let Y₂ : Discrete I ⥤ C := Discrete.functor fun j => B ⟨j⟩
  let gC : Y₁ ⟶ Y₂ := Discrete.natTrans fun j => g j
  let e₁ : X₁ ≅ Y₁ ⋙ F := Discrete.natIso fun j => CategoryTheory.Arrow.leftFunc.mapIso (e j).some
  let e₂ : X₂ ≅ Y₂ ⋙ F := Discrete.natIso fun j => CategoryTheory.Arrow.rightFunc.mapIso (e j).some
  have hwj : ∀ j, f.app j ≫ e₂.hom.app j = e₁.hom.app j ≫ F.map (g j) := fun j =>
    ((e j).some.hom.w).symm
  have hP : P (colimMap gC) := by
    apply MorphismProperty.colimitsOfShape_le (W := P) (J := Discrete I)
    exact colimitsOfShape_colimMap gC (fun j => hg j)
  let d₁ := isColimitOfPreserves F (colimit.isColimit Y₁)
  let d₂ := isColimitOfPreserves F (colimit.isColimit Y₂)
  let i₁ : c₁.pt ≅ F.obj (colimit Y₁) := h₁.coconePointsIsoOfNatIso d₁ e₁
  let i₂ : c₂.pt ≅ F.obj (colimit Y₂) := h₂.coconePointsIsoOfNatIso d₂ e₂
  have hsq : h₁.desc (Cocone.mk _ (f ≫ c₂.ι)) ≫ i₂.hom = i₁.hom ≫ F.map (colimMap gC) := by
    apply h₁.hom_ext
    intro j
    have l1 : c₁.ι.app j ≫ h₁.desc (Cocone.mk _ (f ≫ c₂.ι)) = f.app j ≫ c₂.ι.app j := h₁.fac _ j
    have l2 : c₂.ι.app j ≫ i₂.hom = e₂.hom.app j ≫ F.map (colimit.ι Y₂ j) :=
      IsColimit.comp_coconePointsIsoOfNatIso_hom _ _ _ _
    have l3 : c₁.ι.app j ≫ i₁.hom = e₁.hom.app j ≫ F.map (colimit.ι Y₁ j) :=
      IsColimit.comp_coconePointsIsoOfNatIso_hom _ _ _ _
    rw [← Category.assoc, l1, Category.assoc, l2, ← Category.assoc, hwj, ← Category.assoc (c₁.ι.app j), l3,
      Category.assoc, Category.assoc, ← Functor.map_comp, ← Functor.map_comp, ι_colimMap]
    rfl
  exact ((P.map F).arrow_mk_iso_iff (CategoryTheory.Arrow.isoMk i₁ i₂ hsq.symm)).2 (P.map_mem_map F _ hP)

variable (K : SymmetricSpectrum) [MonObj K]

instance (I : Type) : PreservesColimitsOfShape (Discrete I) (frK K) :=
  (adjK K).leftAdjoint_preservesColimits.preservesColimitsOfShape

/-- Coproducts of `JK`-maps are isomorphic to free maps on `J`-cofibrations. -/
theorem coproducts_JK_le : coproducts.{0} (JK K) ≤ (J.rlp.llp).map (frK K) := by
  intro X Y f hf
  obtain ⟨I, hI⟩ := (coproducts_iff _ f).1 hf
  exact colimitsOfShape_strictMap_le (frK K) I (J.rlp.llp) f
    (colimitsOfShape_monotone (monotone_strictMap _ (le_llp_rlp J)) (Discrete I) f hI)

/-- Maps isomorphic to free maps `K ⊗ g`, `g` a `J`-cofibration, lie over the monoid-axiom class. -/
theorem free_map_le_smash : (J.rlp.llp).map (frK K) ≤ (smashClass J.rlp.llp).inverseImage (fgK K) := by
  rintro X Y f ⟨A, B, g, hg, ⟨e⟩⟩
  exact ⟨K, A, B, g, hg, ⟨((fgK K).mapArrow.mapIso e).symm⟩⟩

theorem WK_of_retract {X Y X' Y' : ModK K} {f : X ⟶ Y} {f' : X' ⟶ Y'} (h : RetractArrow f f')
    (hf' : WK K f') : WK K f :=
  WOmega.of_retract (h.map (fgK K)) hf'

/-- **`JK`-cofibrations are underlying stable equivalences.** -/
theorem llp_rlp_JK_le_WK : (JK K).rlp.llp ≤ WK K := by
  intro X Y f hf
  rw [llp_rlp_of_hasSmallObjectArgument.{0} (JK K)] at hf
  obtain ⟨X', Y', f', hr, hf'⟩ := hf
  refine WK_of_retract K hr ?_
  have h1 : (coproducts.{0} (JK K)).pushouts ≤ ((smashClass J.rlp.llp).pushouts).inverseImage (fgK K) := by
    rintro _ _ _ ⟨A, B, q, b, k, hq, hP⟩
    exact ⟨_, _, _, _, _, free_map_le_smash K _ (coproducts_JK_le K _ hq), hP.map (fgK K)⟩
  obtain ⟨T, _, _, _, _, hT⟩ := (transfiniteCompositions_iff _ f').1 hf'
  haveI : PreservesWellOrderContinuousOfShape T (fgK K) := ⟨fun _ _ => inferInstance⟩
  have h2 := transfiniteCompositionsOfShape_map_of_preserves T (fgK K) f'
    (transfiniteCompositionsOfShape_monotone T h1 _ hT)
  have hmono := stable_monoid_axiom.{0}
  have hTC : (letI := stableModelStructure; trivialCofibrations SymmetricSpectrum) = J.rlp.llp :=
    llp_rlp_genJ_eq'.symm
  rw [hTC] at hmono
  exact hmono _ (transfiniteCompositionsOfShape_le_transfiniteCompositions _ _ _ h2)

end StableAdams.ConnectiveComplexKTheory.ModStab
