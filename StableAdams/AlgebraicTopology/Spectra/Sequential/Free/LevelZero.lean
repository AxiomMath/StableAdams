module

public import StableAdams.AlgebraicTopology.SimplicialSet.Realization.Smash.Unitor
public import StableAdams.AlgebraicTopology.Spectra.Sequential.MappingCone.Basic
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory Limits Opposite Simplicial StableAdams.GammaSpaceHomotopyTheory

universe u
noncomputable section

namespace StableAdams.FreeSequentialSpectra

open PtSSet StableAdams.SequentialMappingCone.SequentialCone

def leftLevel (K : PtSSet.{u}) (n : ℕ) : PtSSet.{u} :=
  Nat.rec K (fun _ A ↦ smash ptCircle A) n

def freeZero (K : PtSSet.{u}) : Spectrum.{u} where
  E := leftLevel K
  σ _ := 𝟙 _

abbrev sphere : Spectrum.{u} := freeZero ptS0

theorem freeZero_zero (K : PtSSet.{u}) : (freeZero K).E 0 = K := rfl

theorem freeZero_succ (K : PtSSet.{u}) (n : ℕ) :
    (freeZero K).E (n + 1) = smash ptCircle ((freeZero K).E n) := rfl

theorem freeZero_structure (K : PtSSet.{u}) (n : ℕ) :
    (freeZero K).σ n = 𝟙 (smash ptCircle ((freeZero K).E n)) := rfl

def assocPointed (A B C : PtSSet.{u}) :
    smash (smash A B) C ≅ smash A (smash B C) :=
  NatIso.ofComponents (fun _ ↦ PointedSmash.assoc _ _ _) (fun _ ↦
    PointedSmash.hom_ext_left fun _ _ _ ↦ rfl)

def freeCircleLevelIso (n : ℕ) :
    leftLevel ptCircle.{u} n ≅ smash (leftLevel ptS0 n) ptCircle :=
  Nat.rec (motive := fun n ↦ leftLevel ptCircle.{u} n ≅ smash (leftLevel ptS0 n) ptCircle)
    (unitorS0 ptCircle)
    (fun n e ↦ (smashLeft ptCircle).mapIso e ≪≫
      (assocPointed ptCircle (leftLevel ptS0 n) ptCircle).symm) n

def freeCircleHom : freeZero ptCircle.{u} ⟶ suspension sphere where
  f n := (freeCircleLevelIso n).hom
  comm n := by
    change 𝟙 _ ≫ (freeCircleLevelIso (n + 1)).hom =
      smashMap (𝟙 ptCircle) (freeCircleLevelIso n).hom ≫
        (assocInv _ _ _ ≫ smashMap (𝟙 _) (𝟙 ptCircle))
    rw [Category.id_comp]
    have h : smashMap (𝟙 (smash ptCircle (leftLevel ptS0.{u} n))) (𝟙 ptCircle) = 𝟙 _ :=
      (smashLeft _).map_id _
    rw [h, Category.comp_id]
    rfl

def freeCircleInv : suspension sphere.{u} ⟶ freeZero ptCircle where
  f n := (freeCircleLevelIso n).inv
  comm n := by
    apply NatTrans.ext
    funext k
    apply PointedSmash.hom_ext_right
    intro c a t
    rfl

def freeCircleIso : freeZero ptCircle.{u} ≅ suspension sphere where
  hom := freeCircleHom
  inv := freeCircleInv
  hom_inv_id := Spectrum.hom_ext fun n ↦ (freeCircleLevelIso n).hom_inv_id
  inv_hom_id := Spectrum.hom_ext fun n ↦ (freeCircleLevelIso n).inv_hom_id

theorem freeCircleIso_zero :
    (freeCircleIso.{u}.hom.f 0) = (unitorS0 ptCircle).hom := rfl

theorem freeCircleIso_succ (n : ℕ) :
    freeCircleIso.{u}.hom.f (n + 1) =
      smashMap (𝟙 ptCircle) (freeCircleIso.hom.f n) ≫
        assocInv ptCircle (leftLevel ptS0 n) ptCircle := rfl

end StableAdams.FreeSequentialSpectra
