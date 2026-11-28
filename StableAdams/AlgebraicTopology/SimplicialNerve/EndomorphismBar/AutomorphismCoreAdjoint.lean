module

public import StableAdams.AlgebraicTopology.SimplicialNerve.EndomorphismBar.Automorphisms
public import StableAdams.AlgebraicTopology.SimplicialNerve.EndomorphismBar.SuspensionAdjoint
public import StableAdams.AlgebraicTopology.SimplicialNerve.EndomorphismBar.OneObject
public import StableAdams.AlgebraicTopology.SimplicialNerve.EndomorphismBar.AutomorphismCore
public import StableAdams.AlgebraicTopology.SimplicialNerve.EndomorphismBar.ClassifyingMapAdjoint
public import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory MonoidalCategory Simplicial Opposite SSet
open StableAdams.SectionedFibrationClassification StableAdams.SectionedFibrationClassification.Binerve StableAdams.SectionedFibrationClassification.FreeChain StableAdams.SectionedFibrationClassification.StrPrism
open StableAdams.SectionedFibrationClassification.Core StableAdams.SectionedFibrationClassification.MappingSpace StableAdams.SectionedFibrationClassification.CoherentMapRes

noncomputable section

namespace StableAdams.PLocalStableAdamsConjecture.CoherentEndBar

universe u

variable {O : Type u} [EnrichedCategory SSet.{u} O] (Y : O)
  [KanComplex (Hm Y Y)] [(hcNerve.{u, u} O).Quasicategory]

private abbrev A := endAutObj Y
private abbrev j := endAutBarToCore Y
private abbrev I := (core (hcNerve.{u, u} O)).ι
private abbrev z := (j Y).app (op ⦋0⦌) (endBarVertex (A Y))
private abbrev x : (hcNerve.{u, u} O) _⦋0⦌ := constSimplex Y 0

theorem endAutBarToCore_ambient_vertex : (I (O := O)).app (op ⦋0⦌) (z Y) = x Y :=
  congrArg Subtype.val (endAutBarToCore_vertex Y)

private theorem endAutCore_prism :
    ((endHomIsoOneString (A Y)).hom ▷ Δ[1]) ≫ endSusp (A Y) ≫ j Y ≫ I (O := O) =
      (((endAutSub Y).ι ≫ (endHomIsoOneString Y).hom) ▷ Δ[1]) ≫ endSusp Y ≫ endBarMap Y := by
  let B : endBar (A Y) ⟶ endBar Y := endBarFunctor (A Y) (endAutIncl Y)
  let M : AStr (cst (A Y) 1) ⟶ AStr (cst Y 1) := AMap (endAutIncl Y) (cst (A Y) 1)
  have proj : j Y ≫ I (O := O) = B ≫ endBarMap Y := endAutBarToCore_ι Y
  have susp : endSusp (A Y) ≫ B = (M ▷ Δ[1]) ≫ endSusp Y :=
    endSusp_natural (A Y) (endAutIncl Y)
  have labels : (endHomIsoOneString (A Y)).hom ≫ M =
      (endAutSub Y).ι ≫ (endHomIsoOneString Y).hom := rfl
  rw [proj, ← Category.assoc (endSusp (A Y)), susp, Category.assoc,
    ← Category.assoc ((endHomIsoOneString (A Y)).hom ▷ Δ[1]), ← comp_whiskerRight, labels]

private theorem mapping_cast_val {N : SSet.{u}} {v v' : N _⦋0⦌} (h : v = v')
    {U : SimplexCategoryᵒᵖ} (a : (FMap v v).obj U) :
    ((eqToHom (congrArg (fun t => FMap t t) h)).app U a).1 = a.1 := by
  subst h
  rw [eqToHom_refl]
  rfl

/-- The adjoint of the literal unit bar in the actual ambient core, at the
original marked spectrum, reads the ambient coherent mapping comparison
precomposed with the genuine inclusion of invertible mapping components. -/
theorem endAutCoreMap_fmap :
    (endHomIsoOneString (A Y)).hom ≫ endSuspAdj (A Y) (j Y) ≫
      fmapPost (I (O := O)) (z Y) (z Y) ≫
      eqToHom (congrArg (fun t => FMap t t) (endAutBarToCore_ambient_vertex Y)) =
    (endAutSub Y).ι ≫ cMap (x Y) (x Y) := by
  rw [← endSuspAdj_endBarMap_eq_cMap Y]
  refine NatTrans.ext (funext fun U => ConcreteCategory.hom_ext _ _ fun f => Subtype.ext ?_)
  let a := (endHomIsoOneString (A Y)).hom.app U f
  let b := (endHomIsoOneString Y).hom.app U ((endAutSub Y).ι.app U f)
  change ((eqToHom (congrArg (fun t => FMap t t) (endAutBarToCore_ambient_vertex Y))).app U
      ((fmapPost (I (O := O)) (z Y) (z Y)).app U ((endSuspAdj (A Y) (j Y)).app U a))).1 =
    ((eqToHom (congrArg (fun t => FMap t t) (endBarMap_vertex Y))).app U
      ((endSuspAdj Y (endBarMap Y)).app U b)).1
  rw [mapping_cast_val (endAutBarToCore_ambient_vertex Y), mapping_cast_val (endBarMap_vertex Y)]
  change ((endSuspAdj (A Y) (j Y)).app U a).1 ≫ I (O := O) =
    ((endSuspAdj Y (endBarMap Y)).app U b).1
  rw [endSuspAdj_app, endSuspAdj_app]
  dsimp only [a, b]
  rw [← SSet.yonedaEquiv_symm_comp, ← SSet.yonedaEquiv_symm_comp, ← SSet.yonedaEquiv_symm_comp,
    comp_whiskerRight, comp_whiskerRight]
  simp only [Category.assoc]
  exact congrArg (fun g => (SSet.yonedaEquiv.symm f ▷ Δ[1]) ≫ g) (endAutCore_prism Y)

end StableAdams.PLocalStableAdamsConjecture.CoherentEndBar
