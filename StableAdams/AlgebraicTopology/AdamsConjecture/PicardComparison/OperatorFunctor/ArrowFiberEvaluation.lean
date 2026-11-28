module

public import StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.OperatorFunctor.ArrowFiber
import Mathlib.Tactic.TypeStar
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory Simplicial Opposite
open StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.PtSSet StableAdams.SectionedFibrationClassification StableAdams.SectionedFibrationClassification.Shuffle
open StableAdams.SymmetricMonoidalLocalization.CentralMonoidal StableAdams.SymmetricMonoidalLocalization.DerivedSymmetric

noncomputable section

namespace StableAdams.EvenPicardSpectrum.MayRectification

private theorem cancel_output_isos {C : Type*} [Category C] {A B D E F G : C}
    (u : A ⟶ B) (f : B ⟶ D) (c : D ⟶ E) (e : F ≅ E) (s : G ≅ F) :
    (u ≫ f ≫ c ≫ e.inv ≫ s.inv) ≫ s.hom ≫ e.hom = u ≫ f ≫ c := by
  simp only [Category.assoc, Iso.inv_hom_id_assoc, Iso.inv_hom_id, Category.comp_id]

variable (X : PtSSet.{1})
  [∀ U : SimplexCategoryᵒᵖ, Small.{0} ((toSSet.obj X).obj U)]

theorem nativeMayRetaggedArrow_fiberEvaluation {r q : ℕ} (θ : ⦋r⦌ ⟶ ⦋q⦌)
    (s : (mayOperatorBar X) _⦋q⦌)
    (j : Fin (ULift.down (mayOperatorBarTagAt X s (θ.toOrderHom 0))).n) :
    let d := mayOperatorBarSkip X s (θ.toOrderHom 0)
    let l := fibL (fun k ↦ d.down.1 k.succ) j.succ
    let T := mayOperatorBarTuple X ((mayOperatorBar X).map θ.op s)
    let m := (mayOperatorBarGrade X ((mayOperatorBar X).map θ.op s)).1 j.succ
    mayOperatorBarRetaggedArrow X θ s j ≫ (sgl T.X j).hom ≫ (powerSlotSpectrumCotensorIso X r m).hom =
      (powerSlotSpectrumTensorIso X q (fun k ↦ (mayOperatorBarGrade X s).1 k.succ) l).hom ≫
        mayOperatorBarFiberArrow X θ s j ≫
        eqToHom (congrArg (fun n ↦ asCofSpectrum
          (ptCotensor (Δ[r] : SSet.{0}) (maySingularPower (smallPointed X) n)))
          (mayOperatorBarFiberRank_target X θ s j)) := by
  intro d l T m
  let U := (powerSlotSpectrumTensorIso X q (fun k ↦ (mayOperatorBarGrade X s).1 k.succ) l).hom
  let f := mayOperatorBarFiberArrow X θ s j
  let c := eqToHom (congrArg (fun n ↦ asCofSpectrum
    (ptCotensor (Δ[r] : SSet.{0}) (maySingularPower (smallPointed X) n)))
    (mayOperatorBarFiberRank_target X θ s j))
  let E := powerSlotSpectrumCotensorIso X r m
  let S := sgl T.X j
  change (U ≫ f ≫ c ≫ E.inv ≫ S.inv) ≫ S.hom ≫ E.hom = U ≫ f ≫ c
  exact cancel_output_isos U f c E S

end StableAdams.EvenPicardSpectrum.MayRectification
