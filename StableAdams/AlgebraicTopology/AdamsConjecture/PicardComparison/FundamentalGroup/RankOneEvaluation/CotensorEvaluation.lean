module

public import StableAdams.AlgebraicTopology.Spectra.Symmetric.SuspensionSpectrum.OrderedSmash.PreservesWeakEquivalence
import Mathlib.CategoryTheory.EffectiveEpi.Comp
import Mathlib.CategoryTheory.ExtremalEpi
import Mathlib.Tactic.TypeStar
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory Simplicial
open StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.PtSSet StableAdams.GammaSpaceHomotopyTheory.PointedTwoPathCone.PtCone
open StableAdams.SymmetricMonoidalLocalization.DerivedSymmetric StableAdams.SymmetricMonoidalLocalization.CentralMonoidal

noncomputable section

namespace StableAdams.EvenPicardSpectrum.MayRectification

theorem cotensorConstant_terminal (A : PtSSet.{0}) (v : ⦋0⦌ ⟶ ⦋1⦌) :
    cpP A ≫ cotensorAtVertex v A = 𝟙 A := by
  let collapse := StableAdams.GammaSpaceHomotopyTheory.SegalSpectrification.BFReal.collapse1.{0}
  have h : SSet.stdSimplex.{0}.map v ≫ collapse = 𝟙 _ :=
    (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _)
  unfold cpP cotensorAtVertex cotensorRestriction
  rw [Category.assoc, ← Category.assoc (PointedSimplicialSetModel.PointedModel.mapPre _ A), mapPre_comp,
    ← Functor.map_comp, h, plus.{0}.map_id (Δ[0] : SSet.{0}), mapPre_id, Category.id_comp, Iso.inv_hom_id]

private theorem asCofSpectrumMap_comp {A B C : PtSSet.{0}} (f : A ⟶ B) (g : B ⟶ C) :
    asCofSpectrumMap (f ≫ g) = asCofSpectrumMap f ≫ asCofSpectrumMap g := by
  unfold asCofSpectrumMap
  rw [Functor.map_comp, Functor.map_comp]

theorem cofibrantCotensorConstant_terminal (A : PtSSet.{0}) (v : ⦋0⦌ ⟶ ⦋1⦌) :
    asCofSpectrumMap (cpP A) ≫ asCofSpectrumMap (cotensorAtVertex v A) = 𝟙 (asCofSpectrum A) := by
  rw [← asCofSpectrumMap_comp, cotensorConstant_terminal]
  unfold asCofSpectrumMap
  rw [StableAdams.AlgebraicPermutativeCategories.SimplicialSymmetricSpectra.PointedSSet.fromSimplicialPointed.map_id A, symmetricSuspension.map_id]

theorem cofibrantCotensorAtVertex_map_eq {D : Type*} [Category D]
    (F : CofSp ⥤ D) (A : PtSSet.{0}) (v w : ⦋0⦌ ⟶ ⦋1⦌)
    [IsIso (F.map (asCofSpectrumMap (cotensorAtVertex v A)))] :
    F.map (asCofSpectrumMap (cotensorAtVertex v A)) =
      F.map (asCofSpectrumMap (cotensorAtVertex w A)) := by
  let c := F.map (asCofSpectrumMap (cpP A))
  let a := F.map (asCofSpectrumMap (cotensorAtVertex v A))
  let b := F.map (asCofSpectrumMap (cotensorAtVertex w A))
  have ha : c ≫ a = 𝟙 _ := by
    change F.map _ ≫ F.map _ = _
    rw [← F.map_comp, cofibrantCotensorConstant_terminal, F.map_id]
  have hb : c ≫ b = 𝟙 _ := by
    change F.map _ ≫ F.map _ = _
    rw [← F.map_comp, cofibrantCotensorConstant_terminal, F.map_id]
  have hc : c = inv a := by
    rw [← cancel_mono a, ha, IsIso.inv_hom_id]
  change a = b
  rw [← cancel_epi (inv a), IsIso.inv_hom_id, ← hc, hb]

theorem cofibrantCotensorTrack_class {D : Type*} [Category D]
    (F : CofSp ⥤ D) (A : PtSSet.{0}) (v w : ⦋0⦌ ⟶ ⦋1⦌)
    [IsIso (F.map (asCofSpectrumMap (cotensorAtVertex v A)))]
    {S M : CofSp} (a b : S ⟶ M) (e : M ⟶ asCofSpectrum A)
    (k : S ⟶ asCofSpectrum (ptCotensor (Δ[1] : SSet.{0}) A))
    (g : asCofSpectrum A ⟶ asCofSpectrum A)
    [IsIso (F.map a)] [IsIso (F.map e)]
    (ha : a ≫ e = k ≫ asCofSpectrumMap (cotensorAtVertex v A))
    (hb : b ≫ e = k ≫ asCofSpectrumMap (cotensorAtVertex w A) ≫ g) :
    inv (F.map a) ≫ F.map b = F.map e ≫ F.map g ≫ inv (F.map e) := by
  have hh : F.map b ≫ F.map e = F.map a ≫ F.map e ≫ F.map g := by
    rw [← F.map_comp, hb, F.map_comp, F.map_comp,
      ← cofibrantCotensorAtVertex_map_eq F A v w, ← Category.assoc, ← F.map_comp, ← ha,
      F.map_comp, Category.assoc]
  rw [← cancel_mono (F.map e), Category.assoc, hh]
  simp only [IsIso.inv_hom_id_assoc, Category.assoc, IsIso.inv_hom_id, Category.comp_id]

end StableAdams.EvenPicardSpectrum.MayRectification
