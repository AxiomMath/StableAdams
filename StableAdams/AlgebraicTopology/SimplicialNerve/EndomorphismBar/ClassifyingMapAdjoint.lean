module

public import StableAdams.AlgebraicTopology.SimplicialNerve.EndomorphismBar.SuspensionAdjoint
public import StableAdams.AlgebraicTopology.SimplicialNerve.EndomorphismBar.OneObject
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory MonoidalCategory Simplicial Opposite SSet
open StableAdams.SectionedFibrationClassification.Binerve StableAdams.SectionedFibrationClassification.FreeChain StableAdams.SectionedFibrationClassification.StrPrism StableAdams.SectionedFibrationClassification.CoherentMapRes
open StableAdams.SectionedFibrationClassification.MappingSpace StableAdams.SectionedFibrationClassification.Univ.CohCmpU StableAdams.SectionedFibrationClassification.Univ.CoherentCmpU

noncomputable section

namespace StableAdams.PLocalStableAdamsConjecture.CoherentEndBar

universe u

variable {O : Type u} [EnrichedCategory SSet.{u} O] (Y : O)

private abbrev x : (hcNerve.{u, u} O) _⦋0⦌ := constSimplex Y 0

/-- The coherent classifying map preserves the literal end-bar vertex. -/
theorem endBarMap_vertex :
    (endBarMap Y).app (op ⦋0⦌) (endBarVertex Y) = x Y :=
  Gamma_zero (cst Y 0) (op ⦋0⦌) (endBarVertex Y) (diagSimplex 0)

private theorem AStr_eqToHom_app {r : ℕ} {b c : Fin (r + 1) → O} (h : b = c)
    {U : SimplexCategoryᵒᵖ} (a : (AStr b).obj U) (i : Fin r) :
    HEq ((eqToHom (congrArg AStr h)).app U a i) (a i) := by
  subst h
  rw [eqToHom_refl]
  rfl

private theorem oneArr_toEndHom :
    oneArr (x Y) (x Y) ≫ eqToHom (congrArg AStr (str2_eq_cst Y)) =
      (endHomIsoOneString Y).hom := by
  refine NatTrans.ext (funext fun U => ConcreteCategory.hom_ext _ _ fun a => ?_)
  funext i
  obtain rfl : i = 0 := Subsingleton.elim _ _
  exact (eq_of_heq (AStr_eqToHom_app (str2_eq_cst Y) ((oneArr (x Y) (x Y)).app U a) 0)).trans
    (oneArr_app (x Y) (x Y) a)

private theorem classifyingPrism :
    ((endHomIsoOneString Y).hom ▷ Δ[1]) ≫ endSusp Y ≫ endBarMap Y =
      (oneArr (x Y) (x Y) ▷ Δ[1]) ≫ Gamma (str2 Y Y) := by
  have h : (oneArr (x Y) (x Y) ▷ Δ[1]) ≫ Gamma (str2 Y Y) =
      ((oneArr (x Y) (x Y) ≫ eqToHom (congrArg AStr (str2_eq_cst Y))) ▷ Δ[1]) ≫
        endSusp Y ≫ endBarMap Y :=
    oneArr_gamma_eq_endBar (x Y)
  rw [oneArr_toEndHom Y] at h
  exact h.symm

private theorem fmap_eqToHom_app {N : SSet.{u}} {a b : N _⦋0⦌} (h : a = b)
    {U : SimplexCategoryᵒᵖ} (f : (FMap a a).obj U) :
    ((eqToHom (congrArg (fun v => FMap v v) h)).app U f).1 = f.1 := by
  subst h
  rw [eqToHom_refl]
  rfl

/-- The adjoint of the actual coherent classifying prism, at its marked vertex,
is the existing full mapping-space comparison on the original endomorphisms. -/
theorem endSuspAdj_endBarMap_eq_cMap :
    (endHomIsoOneString Y).hom ≫ endSuspAdj Y (endBarMap Y) ≫
      eqToHom (congrArg (fun v => FMap v v) (endBarMap_vertex Y)) =
        cMap (x Y) (x Y) := by
  refine NatTrans.ext (funext fun U => ConcreteCategory.hom_ext _ _ fun f => Subtype.ext ?_)
  change ((eqToHom (congrArg (fun v => FMap v v) (endBarMap_vertex Y))).app U
      ((endSuspAdj Y (endBarMap Y)).app U ((endHomIsoOneString Y).hom.app U f))).1 =
    ((cMap (x Y) (x Y)).app U f).1
  rw [fmap_eqToHom_app (endBarMap_vertex Y), endSuspAdj_app]
  let f' : (KH (x Y) (x Y)).obj U := f
  change (SSet.yonedaEquiv.symm ((endHomIsoOneString Y).hom.app U f) ▷ Δ[1]) ≫
      endSusp Y ≫ endBarMap Y =
    (SSet.yonedaEquiv.symm f' ▷ Δ[1]) ≫ (oneArr (x Y) (x Y) ▷ Δ[1]) ≫ Gamma (str2 Y Y)
  rw [← SSet.yonedaEquiv_symm_comp, comp_whiskerRight, Category.assoc, classifyingPrism]
  rfl

end StableAdams.PLocalStableAdamsConjecture.CoherentEndBar
