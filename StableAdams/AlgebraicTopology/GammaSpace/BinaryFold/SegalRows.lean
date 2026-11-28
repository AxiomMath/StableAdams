module

public import StableAdams.AlgebraicTopology.GammaSpace.BinaryFold.Basic
public import Mathlib.CategoryTheory.Monoidal.FunctorCategory
public import Mathlib.CategoryTheory.Monoidal.Types.Basic
public import Mathlib.Combinatorics.Quiver.ReflQuiver
import Mathlib.CategoryTheory.Monoidal.Cartesian.FunctorCategory
import StableAdams.AlgebraicTopology.SimplicialSet.WeakHomotopyEquivalence.Product
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory MonoidalCategory StableAdams.GammaSpaceHomotopyTheory

universe u

namespace StableAdams.PLocalStableAdamsConjecture.GammaBinary

private abbrev U := PtSSet.toSSet.{u}
private abbrev expandIndex (n : ℕ) : Fin n × Fin 2 ≃ Fin (n * 2) := finProdFinEquiv

def rowSplit (B : GammaSpace.{u}) (S : FinPt) :
    U.obj ((doubleGamma B).obj.obj S) ⟶ U.obj (B.obj.obj S) ⊗ U.obj (B.obj.obj S) where
  app K := TypeCat.ofHom fun x ↦
    (B.act ((finCoord 0).app S) K x, B.act ((finCoord 1).app S) K x)
  naturality K L θ := by
    ext x
    apply Prod.ext
    · exact B.act_naturality ((finCoord 0).app S) θ x
    · exact B.act_naturality ((finCoord 1).app S) θ x

def groupCoordinates (X : SSet.{u}) (n : ℕ) :
    SSetPow X (n * 2) ≅ SSetPow X n ⊗ SSetPow X n where
  hom := { app K := TypeCat.ofHom fun x ↦
    (fun i ↦ x (expandIndex n (i, 0)), fun i ↦ x (expandIndex n (i, 1))) }
  inv := {
    app K := TypeCat.ofHom fun p j ↦ if ((expandIndex n).symm j).2 = 0 then
      p.1 ((expandIndex n).symm j).1 else p.2 ((expandIndex n).symm j).1
    naturality K L θ := by
      ext p
      funext j
      change (if ((expandIndex n).symm j).2 = 0 then X.map θ (p.1 _) else X.map θ (p.2 _)) =
        X.map θ (if ((expandIndex n).symm j).2 = 0 then p.1 _ else p.2 _)
      split <;> rfl }
  hom_inv_id := by
    ext K x
    funext j
    obtain ⟨⟨i, k⟩, rfl⟩ := (expandIndex n).surjective j
    let e := expandIndex n
    change (if (e.symm (e (i, k))).2 = 0 then x (e ((e.symm (e (i, k))).1, 0))
      else x (e ((e.symm (e (i, k))).1, 1))) = x (e (i, k))
    rw [Equiv.symm_apply_apply]
    fin_cases k <;> rfl
  inv_hom_id := by
    ext K p
    · funext i
      let e := expandIndex n
      change (if (e.symm (e (i, 0))).2 = 0 then p.1 (e.symm (e (i, 0))).1
        else p.2 (e.symm (e (i, 0))).1) = p.1 i
      rw [Equiv.symm_apply_apply] <;> rfl
    · funext i
      let e := expandIndex n
      change (if (e.symm (e (i, 1))).2 = 0 then p.1 (e.symm (e (i, 1))).1
        else p.2 (e.symm (e (i, 1))).1) = p.2 i
      rw [Equiv.symm_apply_apply] <;> rfl

theorem rowSplit_segal (B : GammaSpace.{u}) (S : FinPt) :
    rowSplit B S ≫ (B.segalMap S.n ⊗ₘ B.segalMap S.n) =
      B.segalMap (S.n * 2) ≫ (groupCoordinates (U.obj (B.obj.obj (FinPt.of 1))) S.n).hom := by
  ext K x
  · funext j
    let a : (B.obj.obj (doubleFin.obj S)).obj K := x
    exact (B.act_comp ((finCoord 0).app S) (FinPt.proj S.n j) K a).symm.trans
      (congrArg (fun f ↦ B.act f K a) (finCoord_proj S 0 j))
  · funext j
    let a : (B.obj.obj (doubleFin.obj S)).obj K := x
    exact (B.act_comp ((finCoord 1).app S) (FinPt.proj S.n j) K a).symm.trans
      (congrArg (fun f ↦ B.act f K a) (finCoord_proj S 1 j))

theorem rowSplit_weak (B : GammaSpace.{u}) (hB : B.IsSpecial) (S : FinPt) :
    SSetW.IsWeakEquivalence (rowSplit B S) := by
  let e := (groupCoordinates (U.obj (B.obj.obj (FinPt.of 1))) S.n).hom
  have hr : SSetW.IsWeakEquivalence (B.segalMap (S.n * 2) ≫ e) :=
    (hB _).comp (SSetW.isWeakEquivalence_of_isIso e)
  rw [← rowSplit_segal] at hr
  exact (SSetW.isWeakEquivalence_tensorHom (hB _) (hB _)).of_comp_left hr

end StableAdams.PLocalStableAdamsConjecture.GammaBinary
