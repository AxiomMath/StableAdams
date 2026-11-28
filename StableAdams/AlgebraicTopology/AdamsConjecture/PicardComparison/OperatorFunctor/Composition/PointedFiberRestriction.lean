module

public import StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.OperatorFunctor.Composition.PointedFiberParameter
public import StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.OperatorFunctor.Composition.CompositeFiberRank
import Mathlib.Tactic.TypeStar
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory Simplicial Opposite
open StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.PtSSet StableAdams.SectionedFibrationClassification.Shuffle
open StableAdams.SymmetricMonoidalLocalization.CentralMonoidal

noncomputable section

namespace StableAdams.EvenPicardSpectrum.MayRectification

variable (X : PtSSet.{1})
  [∀ U : SimplexCategoryᵒᵖ, Small.{0} ((PtSSet.toSSet.obj X).obj U)]

private theorem restriction_cast {ι : Type} {A B : ι → PtSSet.{0}} (f : ∀ i, A i ⟶ B i)
    {l l' : List ι} (e : l = l') :
    eqToHom (congrArg (fun L ↦ orderedTensor (L.map A)) e) ≫ indexedPointedMap f l' =
      indexedPointedMap f l ≫ eqToHom (congrArg (fun L ↦ orderedTensor (L.map B)) e) := by
  subst l'
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id]

private theorem paste_direct_parameter {C : Type*} [Category C] {A B D E H Z : C}
    (a : A ⟶ B) (v : B ⟶ H) (c : H ⟶ Z) (f : B ⟶ D) (g : D ⟶ H)
    (r : A ⟶ E) (b : E ⟶ D) (hv : v = f ≫ g) (hf : a ≫ f = r ≫ b) :
    a ≫ v ≫ c = r ≫ b ≫ g ≫ c := by
  rw [hv, Category.assoc f, ← Category.assoc a, hf, Category.assoc]

set_option maxHeartbeats 650000 in
theorem nativePointedFiber_direct_restriction {q r t : ℕ} (θ : ⦋r⦌ ⟶ ⦋q⦌) (α : ⦋t⦌ ⟶ ⦋r⦌)
    (s : (mayOperatorBar X) _⦋q⦌)
    (j : Fin (ULift.down (mayOperatorBarTagAt X s ((α ≫ θ).toOrderHom 0))).n) :
    let s₁ := (mayOperatorBar X).map θ.op s
    let d := mayOperatorBarSkip X s (θ.toOrderHom 0)
    let e := mayOperatorBarSkip X s₁ (α.toOrderHom 0)
    let β := α ≫ θ
    let l := fibL (fun k ↦ e.down.1 (d.down.1 k.succ)) j.succ
    let A := fun k ↦ nativePowerCotensor X q (nativeMaySlotRank X s k)
    let T := fun k ↦ nativePowerCotensor X t (nativeMaySlotRank X s k)
    let l' := fibL (fun k ↦ (mayOperatorBarSkip X s (β.toOrderHom 0)).down.1 k.succ) j.succ
    let h := (nativeMayTwoStep_fiberList X θ α s j).symm
    let c := eqToHom (congrArg (nativePowerCotensor X t) (nativeMayTwoStep_targetRank X θ α s j).symm)
    let v := eqToHom (congrArg (fun L ↦ orderedTensor (L.map A)) h) ≫ nativePointedFiber X β s j ≫ c
    let v' := eqToHom (congrArg (fun L ↦ orderedTensor (L.map T)) h) ≫
      nativePointedFiberAtParameter X β β s j ≫ c
    let f := fun k ↦ cotensorRestriction (SSet.stdSimplex.{0}.map β)
      (maySingularPower (smallPointed X) (nativeMaySlotRank X s k))
    v = indexedPointedMap f l ≫ v' := by
  intro s₁ d e β l A T l' h c v v' f
  let a := eqToHom (congrArg (fun L ↦ orderedTensor (L.map A)) h)
  let b := eqToHom (congrArg (fun L ↦ orderedTensor (L.map T)) h)
  let g := nativePointedFiberAtParameter X β β s j
  have h₀ := nativePointedFiber_primary_parameter X β s j
  have h₁ : a ≫ indexedPointedMap f l' = indexedPointedMap f l ≫ b :=
    restriction_cast f h
  exact paste_direct_parameter (C := PtSSet.{0}) a (nativePointedFiber X β s j) c
    (indexedPointedMap f l') g (indexedPointedMap f l) b h₀ h₁

end StableAdams.EvenPicardSpectrum.MayRectification
