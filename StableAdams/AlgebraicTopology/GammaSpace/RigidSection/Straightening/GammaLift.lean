module

public import StableAdams.AlgebraicTopology.GammaSpace.RigidSection.Straightening.CrossIndexLift
public import StableAdams.AlgebraicTopology.GammaSpace.RigidSection.Straightening.GluedZigzag
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Γ-lifts of the straightened source and of the straightened map of a glued row

For a one-step zigzag of Γ-spaces with rigid sections `A →f₀ B ←g₀ D →f₁ G` (the shape of every glued row:
`f₀ = θ_𝒮`, `g₀ = z`, `f₁ = τ̃`), a pointed `d : 𝐦 → 𝐧`, a grade `I` and a support `U`:

* `hat_ext`: maps into a straightened source value agree when their projections and `j` components agree;
* **`hatLiftRig`**: the Γ-lift `X̂_I^U(𝐦) ⟶ X̂_{d I}^{d_I U}(𝐧)` of the straightened sources, from the actual lifts of
  `A`, `B`, `D` and the forced squares `φ_lift`;
* **`hatLiftRig_kappa`**: the straightened map `κ = j ≫ f₁` commutes with the lifts: `hatLift ≫ κ_{d I} = κ_I ≫ G.lift`;
* `sRig`, **`sRig_lift`**: for a square `t₁ ≫ g₀ = z ≫ f₀` from `A₁` (the source map
  `s = ⟨z ≫ i, t₁⟩` into `X̂`), `A₁.lift ≫ s_{d I} = s_I ≫ hatLift`.
-/

open CategoryTheory Limits StableAdams.GammaSpaceHomotopyTheory StableAdams.ConnectiveComplexKTheory.GammaSpaceRigidSections
open StableAdams.ArithmeticFractureSquare.ModP.Et.Straighten

noncomputable section

universe w v u

namespace StableAdams.ArithmeticFractureSquare.ModP.Et

theorem hat_ext {C : Type w} [Category.{v} C] {X Y₀ X₁ : C ⥤ SSet.{u}} (f₀ : X ⟶ Y₀) (g₀ : X₁ ⟶ Y₀) {c : C}
    {Z : SSet.{u}} (φ ψ : Z ⟶ (hat f₀ g₀).obj c) (h1 : φ ≫ (prM f₀ g₀).app c = ψ ≫ (prM f₀ g₀).app c)
    (h2 : φ ≫ (jM f₀ g₀).app c = ψ ≫ (jM f₀ g₀).app c) : φ = ψ := by
  rw [← cancel_mono (pullbackObjIso (qM f₀) g₀ c).hom]
  apply pullback.hom_ext
  · rw [Category.assoc, Category.assoc, pullbackObjIso_hom_comp_fst]; exact h1
  · rw [Category.assoc, Category.assoc, pullbackObjIso_hom_comp_snd]; exact h2

variable {A B D G : RigSObj.{u}} (f₀ : A ⟶ B) (g₀ : D ⟶ B) (f₁ : D ⟶ G) {m n : ℕ}
  (d : StableAdams.GammaSpaceHomotopyTheory.FinPt.of m ⟶ StableAdams.GammaSpaceHomotopyTheory.FinPt.of n) (I : Vec m) (U : RS m)

/-- **The Γ-lift of the straightened source.** -/
def hatLiftRig :
    (hat (secNat f₀ m I) (secNat g₀ m I)).obj U ⟶
      (hat (secNat f₀ n (MonoidGamma.push d I)) (secNat g₀ n (MonoidGamma.push d I))).obj (imageRS d I U) :=
  hatLift (secNat f₀ m I) (secNat f₀ n _) (A.X.lift d I U) (B.X.lift d I U)
    (RigSHom.φ_lift (show RigSHom _ _ from f₀) d I U) (secNat g₀ m I) (secNat g₀ n _) (D.X.lift d I U)
    (RigSHom.φ_lift (show RigSHom _ _ from g₀) d I U)

theorem hatLiftRig_j :
    hatLiftRig f₀ g₀ d I U ≫ (jM (secNat f₀ n (MonoidGamma.push d I)) (secNat g₀ n _)).app (imageRS d I U) =
      (jM (secNat f₀ m I) (secNat g₀ m I)).app U ≫ D.X.lift d I U :=
  hatLift_j _ _ _ _ _ _ _ _ _

theorem hatLiftRig_pr :
    hatLiftRig f₀ g₀ d I U ≫ (prM (secNat f₀ n (MonoidGamma.push d I)) (secNat g₀ n _)).app (imageRS d I U) =
      (prM (secNat f₀ m I) (secNat g₀ m I)).app U ≫
        midLift (secNat f₀ m I) (secNat f₀ n _) (A.X.lift d I U) (B.X.lift d I U)
          (RigSHom.φ_lift (show RigSHom _ _ from f₀) d I U) :=
  hatLift_pr _ _ _ _ _ _ _ _ _

/-- **The straightened map commutes with the Γ-lifts.** -/
theorem hatLiftRig_kappa :
    hatLiftRig f₀ g₀ d I U ≫ (jM (secNat f₀ n (MonoidGamma.push d I)) (secNat g₀ n _) ≫
        secNat f₁ n (MonoidGamma.push d I)).app (imageRS d I U) =
      (jM (secNat f₀ m I) (secNat g₀ m I) ≫ secNat f₁ m I).app U ≫ G.X.lift d I U := by
  rw [NatTrans.comp_app, NatTrans.comp_app, ← Category.assoc, hatLiftRig_j, Category.assoc,
    Category.assoc]
  exact congrArg ((jM (secNat f₀ m I) (secNat g₀ m I)).app U ≫ ·)
    (RigSHom.φ_lift (show RigSHom _ _ from f₁) d I U)

variable {A₁ : RigSObj.{u}} (z : A₁ ⟶ A) (t₁ : A₁ ⟶ D) (hsq : t₁ ≫ g₀ = z ≫ f₀)

/-- The source map `s = ⟨z ≫ i, t₁⟩ : A₁ ⟶ X̂` on sections. -/
def sRig (n : ℕ) (J : Vec n) : A₁.X.sec n J ⟶ hat (secNat f₀ n J) (secNat g₀ n J) :=
  pullback.lift (secNat z n J ≫ iM (secNat f₀ n J)) (secNat t₁ n J)
    (by rw [Category.assoc, iM_qM, ← secNat_comp, ← secNat_comp, hsq])

theorem sRig_pr (n : ℕ) (J : Vec n) (S : RS n) :
    (sRig f₀ g₀ z t₁ hsq n J).app S ≫ (prM (secNat f₀ n J) (secNat g₀ n J)).app S =
      (secNat z n J).app S ≫ (iM (secNat f₀ n J)).app S := by
  rw [← NatTrans.comp_app, sRig, pullback.lift_fst, NatTrans.comp_app]

theorem sRig_j (n : ℕ) (J : Vec n) (S : RS n) :
    (sRig f₀ g₀ z t₁ hsq n J).app S ≫ (jM (secNat f₀ n J) (secNat g₀ n J)).app S = (secNat t₁ n J).app S := by
  rw [← NatTrans.comp_app, sRig, pullback.lift_snd]

/-- **The source map commutes with the Γ-lifts.** -/
theorem sRig_lift :
    A₁.X.lift d I U ≫ (sRig f₀ g₀ z t₁ hsq n (MonoidGamma.push d I)).app (imageRS d I U) =
      (sRig f₀ g₀ z t₁ hsq m I).app U ≫ hatLiftRig f₀ g₀ d I U := by
  apply hat_ext
  · have e1 := sRig_pr f₀ g₀ z t₁ hsq n (MonoidGamma.push d I) (imageRS d I U)
    have e2 := sRig_pr f₀ g₀ z t₁ hsq m I U
    have e3 := hatLiftRig_pr f₀ g₀ d I U
    have e4 := iM_midLift (secNat f₀ m I) (secNat f₀ n (MonoidGamma.push d I)) (A.X.lift d I U) (B.X.lift d I U)
      (RigSHom.φ_lift (show RigSHom _ _ from f₀) d I U)
    have e5 : A₁.X.lift d I U ≫ (secNat z n (MonoidGamma.push d I)).app (imageRS d I U) =
        (secNat z m I).app U ≫ A.X.lift d I U := RigSHom.φ_lift (show RigSHom _ _ from z) d I U
    exact (Category.assoc _ _ _).trans ((congrArg (A₁.X.lift d I U ≫ ·) e1).trans
      ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ (iM (secNat f₀ n (MonoidGamma.push d I))).app (imageRS d I U))
        e5).trans ((Category.assoc _ _ _).trans ((congrArg ((secNat z m I).app U ≫ ·) e4.symm).trans
          ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) e2.symm).trans ((Category.assoc _ _ _).trans
            ((congrArg ((sRig f₀ g₀ z t₁ hsq m I).app U ≫ ·) e3.symm).trans (Category.assoc _ _ _).symm)))))))))
  · rw [Category.assoc, sRig_j, Category.assoc, hatLiftRig_j, ← Category.assoc, sRig_j]
    exact RigSHom.φ_lift (show RigSHom _ _ from t₁) d I U

end StableAdams.ArithmeticFractureSquare.ModP.Et
