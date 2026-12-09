module

public import StableAdams.AlgebraicTopology.SimplicialNerve.Prism.Cylinder
public import StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.ActionHomotopy.SubdivisionVertexEdge
import all StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.ActionHomotopy.Prism
import Batteries.Tactic.OpenPrivate

@[expose] public section

open CategoryTheory MonoidalCategory Opposite Simplicial SSet
open StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.BifibrantComparisonStrings StableAdams.GammaSpaceHomotopyTheory.StandardLocalizationComparison.CohNerve StableAdams.SmashingLocalization
open StableAdams.SectionedFibrationClassification StableAdams.SectionedFibrationClassification.Binerve

noncomputable section

namespace StableAdams.EvenPicardSpectrum.MayRectification

open private X K ordinary action from StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.ActionHomotopy.Prism

attribute [local instance] symSimplicial

universe u v

/-- The one-simplex extensionality argument also applies when the object
universe is higher than the simplicial enrichment universe. -/
private theorem coherentEdge_ext {C : Type u} [EnrichedCategory SSet.{v} C]
    (F G : EnrichedFunctor SSet.{v} (SimplicialThickening (ULift.{v} (Fin 2))) C)
    (objects : F.obj = G.obj)
    (arrow : HEq ((F.map t0 t1).app (op ⦋0⦌) p01) ((G.map t0 t1).app (op ⦋0⦌) p01)) :
    F = G := by
  obtain ⟨fo, fm, fi, fc⟩ := F
  obtain ⟨go, gm, gi, gc⟩ := G
  change fo = go at objects
  subst go
  have maps : fm = gm := by
    funext i j
    by_cases h : i.as ≤ j.as
    · let : Subsingleton (i ⟶ j) := fin2_path_subsingleton i j
      obtain ⟨⟨i⟩⟩ := i
      obtain ⟨⟨j⟩⟩ := j
      fin_cases i <;> fin_cases j
      · let := fin2_path_subsingleton t0 t0
        apply nerve_map_ext (fun a b f g => thick_hom_thin a b f g) _ _
          ((eId SSet.{v} t0).app (op ⦋0⦌) PUnit.unit)
        exact (ConcreteCategory.congr_hom (NatTrans.congr_app (fi t0) (op ⦋0⦌)) PUnit.unit).trans
          (ConcreteCategory.congr_hom (NatTrans.congr_app (gi t0) (op ⦋0⦌)) PUnit.unit).symm
      · exact nerve_map_ext (fun a b f g => thick_hom_thin a b f g) _ _ p01 (eq_of_heq arrow)
      · exact (by decide : ¬ (1 : Fin 2) ≤ 0).elim h
      · let := fin2_path_subsingleton t1 t1
        apply nerve_map_ext (fun a b f g => thick_hom_thin a b f g) _ _
          ((eId SSet.{v} t1).app (op ⦋0⦌) PUnit.unit)
        exact (ConcreteCategory.congr_hom (NatTrans.congr_app (fi t1) (op ⦋0⦌)) PUnit.unit).trans
          (ConcreteCategory.congr_hom (NatTrans.congr_app (gi t1) (op ⦋0⦌)) PUnit.unit).symm
    · exact hom_ext_empty h _ _
  subst gm
  rfl

variable (p : ℕ) [Fact p.Prime] (m : ℕ)

private abbrev mark := selfEqRankBarSubdivisionVertex p (m + 1)
private abbrev onMark :=
  (K p m).map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op (mark p m)
private abbrev t : (Δ[1] : SSet.{1}) _⦋1⦌ := DerPB.ι1
private abbrev source := ordinary p m ≫ MappingComplexComponents.nerveToCoherent NativeCofSpectrum

variable (D : MayMixedCylinderMaps (source p m) (action p m))

private theorem mark_objects :
    (prismVerticalEdge D.toPrism (mark p m)).obj = (originalMayMarkedCotensorRawEdge p m).obj := by
  funext i
  obtain ⟨⟨i⟩⟩ := i
  fin_cases i
  · have known := NatTrans.naturality_apply (ordinary p m)
      (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op (mark p m)
    exact congrArg (fun c : ComposableArrows NativeCofSpectrum 1 => c.obj 0) known
  · rfl

private theorem ordinaryCoherentEdge_atPath_aux {C : Type 1} [Category.{0} C] [SimplicialCategory C]
    {A B : C} (f : A ⟶ B) :
    (((MappingComplexComponents.nerveToCoherent C).app (op ⦋1⦌)
        (ComposableArrows.mk₁ f)).map t0 t1).app (op ⦋0⦌) p01 =
      (eHomEquiv SSet.{0} f).app (op ⦋0⦌) PUnit.unit := by
  rw [MappingComplexComponents.nerveToCoherent_map _
    (show (ULift.up 0 : ULift.{0} (Fin 2)) ≤ ULift.up 1 from by decide)]
  rfl

/-- The unique path vertex of a strict ordinary coherent edge carries
the enriched image of the original arrow. -/
theorem nativeMayOrdinaryCoherentEdge_atPath {A B : NativeCofSpectrum} (f : A ⟶ B) :
    (((MappingComplexComponents.nerveToCoherent NativeCofSpectrum).app (op ⦋1⦌)
        (ComposableArrows.mk₁ f)).map t0 t1).app (op ⦋0⦌) p01 =
      (eHomEquiv SSet.{0} f).app (op ⦋0⦌) PUnit.unit :=
  ordinaryCoherentEdge_atPath_aux f

private theorem prismVertical_crossing_app {C : Type 1} [EnrichedCategory SSet.{0} C] {K : SSet.{1}}
    {source target : K ⟶ hcNerve.{0, 1} C} (D : MayMixedCylinderMaps source target) (x : K _⦋0⦌)
    (y : K _⦋1⦌) (hy : y = K.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op x) :
    HEq (((prismVerticalEdge D.toPrism x).map t0 t1).app (op ⦋0⦌) p01)
      (((D.simplex (op ⦋1⦌) y t).crossing (ULift.up 0) (ULift.up 1) rfl (by decide)).app
        (op ⦋0⦌) p01) := by
  subst hy
  exact (congrArg (fun f => f.app (op ⦋0⦌) p01) (eq_of_heq (D.toPrism_vertical_crossing x))).heq

private theorem coherentEdge_ext_nerve {C : Type 1} [EnrichedCategory SSet.{0} C]
    (F G : (hcNerve.{0, 1} C) _⦋1⦌) (objects : F.obj = G.obj)
    (arrow : HEq ((F.map t0 t1).app (op ⦋0⦌) p01) ((G.map t0 t1).app (op ⦋0⦌) p01)) : F = G :=
  coherentEdge_ext F G objects arrow

/-- The marked cylinder is determined by its single nonidentity enriched
hom value. Its endpoints are already the prescribed ordinary and pure ones. -/
theorem originalMayMarkedRawMixedPrism_of_cylinder
    (crossing : HEq
      (((D.simplex (op ⦋1⦌) (onMark p m) t).crossing (ULift.up 0) (ULift.up 1)
        rfl (by decide)).app (op ⦋0⦌) p01)
      (((originalMayMarkedCotensorRawEdge p m).map t0 t1).app (op ⦋0⦌) p01)) :
    OriginalMayMarkedRawMixedPrism p m := by
  apply originalMayMarkedRawMixedPrism_of_cotensorEvaluation p m
    D.toPrism D.toPrism_source D.toPrism_target
  apply coherentEdge_ext_nerve _ _ (mark_objects p m D)
  exact (prismVertical_crossing_app D (mark p m) (onMark p m) rfl).trans crossing

end StableAdams.EvenPicardSpectrum.MayRectification
