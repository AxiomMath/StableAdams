module

public import StableAdams.AlgebraicTopology.GammaSpace.RigidSection.Straightening.Normalization.LadderMap
public import StableAdams.AlgebraicTopology.GammaSpace.RigidSection.Straightening.Ladder
import Mathlib.Tactic.TypeStar
import StableAdams.AlgebraicTopology.GammaSpace.RigidSection.Straightening.LadderFunctoriality
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Identity law and weak preservation for the packaged ladder maps

For the ladder map `nObjMap` of packaged straightened objects:

* **`hatMap_eq_straighten`**: the hatLift-built section map `hatMap` is the strict straightening map
  `Straighten.hatMap (secNat a) (secNat b) _ (secNat d) _` (both projections agree);
* `hatMap_ident`, `nhatMap_ident` and **`nObjMap_id`**: the cospan ladder identity law, through
  `Straighten.hatMap_id`, with all grades, the quotient by `collapseF`, and the actual Γ action (the
  base maps are compared simplexwise);
* **`isEquiv_nObjMap`**: if `a`, `g₀`, `g₀'` are equivalences then `nObjMap` is an equivalence of `RigSObj`
  (`Straighten.weq_hatMap` and `weq_collapseMap`; no singleton value is assumed).
-/

open CategoryTheory Limits Simplicial StableAdams.GammaSpaceHomotopyTheory StableAdams.ConnectiveComplexKTheory.GammaSpaceRigidSections StableAdams.SectionedFibrationClassification StableAdams.SectionedFibrationClassification.RigidSubset
open StableAdams.AlgebraicPermutativeCategories.GradedPermCat

noncomputable section

universe u

namespace StableAdams.ArithmeticFractureSquare.ModP.Et

theorem secNat_sqF {A B A' B' : RigSObj.{u}} {f : A ⟶ B} {f' : A' ⟶ B'} {a : A ⟶ A'} {b : B ⟶ B'}
    (h : a ≫ f' = f ≫ b) (n : ℕ) (J : Vec n) : secNat f n J ≫ secNat b n J = secNat a n J ≫ secNat f' n J := by
  rw [← secNat_comp, ← secNat_comp, h]

theorem secNat_sqG {A B A' B' : RigSObj.{u}} {f : A ⟶ B} {f' : A' ⟶ B'} {a : A ⟶ A'} {b : B ⟶ B'}
    (h : a ≫ f' = f ≫ b) (n : ℕ) (J : Vec n) : secNat a n J ≫ secNat f' n J = secNat f n J ≫ secNat b n J := by
  rw [← secNat_comp, ← secNat_comp, h]

theorem secNat_id' (A : RigSObj.{u}) (n : ℕ) (J : Vec n) : secNat (𝟙 A) n J = 𝟙 _ := NatTrans.ext rfl

theorem straightenHatMap_congr {C : Type*} [Category C] {X Y₀ X₁ X' Y₀' X₁' : C ⥤ SSet.{u}} {f₀ : X ⟶ Y₀}
    {f₀' : X' ⟶ Y₀'} {g₀ : X₁ ⟶ Y₀} {g₀' : X₁' ⟶ Y₀'} {vX vX' : X ⟶ X'} {v₀ v₀' : Y₀ ⟶ Y₀'} {v₁ v₁' : X₁ ⟶ X₁'}
    (hX : vX = vX') (h₀ : v₀ = v₀') (h₁ : v₁ = v₁') (sq : f₀ ≫ v₀ = vX ≫ f₀') (sg : v₁ ≫ g₀' = g₀ ≫ v₀)
    (sq' : f₀ ≫ v₀' = vX' ≫ f₀') (sg' : v₁' ≫ g₀' = g₀ ≫ v₀') :
    Straighten.hatMap vX v₀ sq v₁ sg = Straighten.hatMap vX' v₀' sq' v₁' sg' := by
  subst hX h₀ h₁
  rfl

variable {A B D A' B' D' : RigSObj.{u}} (f₀ : A ⟶ B) (g₀ : D ⟶ B) (f₀' : A' ⟶ B') (g₀' : D' ⟶ B')
  (a : A ⟶ A') (b : B ⟶ B') (d : D ⟶ D') (sqf : a ≫ f₀' = f₀ ≫ b) (sqg : d ≫ g₀' = g₀ ≫ b)

/-- **The hatLift-built ladder section map is the strict straightening map.** -/
theorem hatMap_eq_straighten (n : ℕ) (J : Vec n) :
    hatMap f₀ g₀ f₀' g₀' a b d sqf sqg n J =
      Straighten.hatMap (secNat a n J) (secNat b n J) (secNat_sqF sqf n J) (secNat d n J) (secNat_sqG sqg n J) := by
  refine NatTrans.ext (funext fun S => hat_ext _ _ _ _ ?_ ?_)
  · exact (hatMap_pr f₀ g₀ f₀' g₀' a b d sqf sqg n J S).trans
      (congrArg (fun φ => NatTrans.app φ S) (Straighten.hatMap_prM (secNat a n J) (secNat b n J)
        (secNat_sqF sqf n J) (secNat d n J) (secNat_sqG sqg n J))).symm
  · exact (hatMap_j f₀ g₀ f₀' g₀' a b d sqf sqg n J S).trans
      (congrArg (fun φ => NatTrans.app φ S) (Straighten.hatMap_jM (secNat a n J) (secNat b n J)
        (secNat_sqF sqf n J) (secNat d n J) (secNat_sqG sqg n J))).symm

theorem hatMap_ident (n : ℕ) (J : Vec n) (sqf₁ : 𝟙 A ≫ f₀ = f₀ ≫ 𝟙 B) (sqg₁ : 𝟙 D ≫ g₀ = g₀ ≫ 𝟙 B) :
    hatMap f₀ g₀ f₀ g₀ (𝟙 A) (𝟙 B) (𝟙 D) sqf₁ sqg₁ n J = 𝟙 _ := by
  rw [hatMap_eq_straighten, straightenHatMap_congr (secNat_id' A n J) (secNat_id' B n J) (secNat_id' D n J) _ _
    (by simp) (by simp)]
  exact Straighten.hatMap_id _ _ _ _

variable {A'' B'' D'' : RigSObj.{u}} (f₀'' : A'' ⟶ B'') (g₀'' : D'' ⟶ B'') (a' : A' ⟶ A'') (b' : B' ⟶ B'')
  (d' : D' ⟶ D'') (sqf' : a' ≫ f₀'' = f₀' ≫ b') (sqg' : d' ≫ g₀'' = g₀' ≫ b')
  (sqf'' : (a ≫ a') ≫ f₀'' = f₀ ≫ (b ≫ b')) (sqg'' : (d ≫ d') ≫ g₀'' = g₀ ≫ (b ≫ b'))

theorem nhatMap_ident (n : ℕ) (J : Vec n) (sqf₁ : 𝟙 A ≫ f₀ = f₀ ≫ 𝟙 B) (sqg₁ : 𝟙 D ≫ g₀ = g₀ ≫ 𝟙 B) :
    nhatMap f₀ g₀ f₀ g₀ (𝟙 A) (𝟙 B) (𝟙 D) sqf₁ sqg₁ n J = 𝟙 _ := by
  rw [nhatMap, hatMap_ident]
  exact Functor.whiskerRight_id' _

/-- **Identity law for the packaged ladder map.** -/
theorem nObjMap_id (sqf₁ : 𝟙 A ≫ f₀ = f₀ ≫ 𝟙 B) (sqg₁ : 𝟙 D ≫ g₀ = g₀ ≫ 𝟙 B) :
    nObjMap f₀ g₀ f₀ g₀ (𝟙 A) (𝟙 B) (𝟙 D) sqf₁ sqg₁ = 𝟙 (nObj f₀ g₀) := by
  apply RigSHom.ext
  apply GradedHom.ext
  apply ObjectProperty.hom_ext
  refine NatTrans.ext (funext fun X => NatTrans.ext (funext fun K => Pointed.Hom.ext (funext fun x => ?_)))
  obtain ⟨J, y⟩ := x
  have E := nhatMap_ident f₀ g₀ X.n J sqf₁ sqg₁
  exact congrArg (fun φ : nhat f₀ g₀ X.n J ⟶ nhat f₀ g₀ X.n J =>
    (⟨J, ConcreteCategory.hom ((φ.app (fullRS X.n)).app K) y⟩ : (nhTotObj f₀ g₀ X.n).obj K)) E

/-- **The packaged ladder map is an equivalence** when `a`, `g₀` and `g₀'` are. -/
theorem isEquiv_nObjMap (ha : RigSObj.IsEquiv a) (hg : RigSObj.IsEquiv g₀) (hg' : RigSObj.IsEquiv g₀') :
    RigSObj.IsEquiv (nObjMap f₀ g₀ f₀' g₀' a b d sqf sqg) := fun n J S => by
  change SSetW.IsWeakEquivalence
    ((StableAdams.AlgebraicPermutativeCategories.FullDomain.collapseF (J = zv (FinPt.of n))).map ((hatMap f₀ g₀ f₀' g₀' a b d sqf sqg n J).app S))
  rw [hatMap_eq_straighten]
  exact weq_collapseMap _ _ (Straighten.weq_hatMap _ _ _ _ _ (objWeak_secNat ha n J) (objWeak_secNat hg n J)
    (objWeak_secNat hg' n J) S)

variable {G G' : RigSObj.{u}} (f₁ : D ⟶ G) (f₁' : D' ⟶ G') (g : G ⟶ G') (sq₁ : f₁ ≫ g = d ≫ f₁')
  (hG : ∀ (n : ℕ) (S : RS n), DSub ((G.X.sec n (zv (FinPt.of n))).obj S))
  (hG' : ∀ (n : ℕ) (S : RS n), DSub ((G'.X.sec n (zv (FinPt.of n))).obj S))

end StableAdams.ArithmeticFractureSquare.ModP.Et
