module

public import StableAdams.AlgebraicTopology.SimplicialSet.Realization.Smash.Unitor
public import StableAdams.AlgebraicTopology.Spectra.Sequential.TensorAdjunction
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory Limits Opposite Simplicial StableAdams.GammaSpaceHomotopyTheory
universe u
noncomputable section
namespace StableAdams.FreeSequentialSpectra
open PtSSet

def zeroSimplex (k : SimplexCategoryᵒᵖ) : (Δ[0] : SSet.{u}).obj k :=
  SSet.stdSimplex.objEquiv.symm (SimplexCategory.const _ _ 0)

theorem zeroSimplex_unique (k : SimplexCategoryᵒᵖ)
    (x : (Δ[0] : SSet.{u}).obj k) : x = zeroSimplex k := by
  apply SSet.stdSimplex.objEquiv.injective
  ext i
  exact congrArg Fin.val (Subsingleton.elim ((SSet.stdSimplex.objEquiv x).toOrderHom i) 0)

def s0ToPlus : ptS0.{u} ⟶ plus.obj Δ[0] where
  app k := ⟨fun b ↦ if b.down then some (zeroSimplex k) else none, rfl⟩
  naturality k l θ := by
    apply Pointed.Hom.ext
    funext b
    obtain ⟨b⟩ := b
    cases b
    · rfl
    · change some (zeroSimplex l) = some ((Δ[0] : SSet.{u}).map θ (zeroSimplex k))
      exact congrArg some (zeroSimplex_unique _ _).symm

def s0PlusIso : plus.obj (Δ[0] : SSet.{u}) ≅ ptS0 where
  hom := plusLift oneS0
  inv := s0ToPlus
  hom_inv_id := by
    apply NatTrans.ext
    funext k
    apply Pointed.Hom.ext
    funext o
    cases o with
    | none => rfl
    | some x => exact congrArg some (zeroSimplex_unique k x).symm
  inv_hom_id := by
    apply NatTrans.ext
    funext k
    apply Pointed.Hom.ext
    funext b
    obtain ⟨b⟩ := b
    cases b <;> rfl

theorem s0PlusIso_basepoint (k : SimplexCategoryᵒᵖ) :
    (s0PlusIso.{u}.hom.app k).toFun none = ⟨false⟩ := rfl

theorem s0PlusIso_nonbasepoint (k : SimplexCategoryᵒᵖ)
    (x : (Δ[0] : SSet.{u}).obj k) :
    (s0PlusIso.hom.app k).toFun (some x) = ⟨true⟩ := rfl

end StableAdams.FreeSequentialSpectra
