module

public import StableAdams.AlgebraicTopology.AdamsConjecture.ComparisonZigzag.NormalizedStraighteningMaps
import Mathlib.Tactic.TypeStar
import StableAdams.AlgebraicTopology.GammaSpace.RigidSection.Straightening.CrossIndexLiftFunctoriality
import StableAdams.AlgebraicTopology.GammaSpace.RigidSection.Straightening.CrossIndexLiftNaturality
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Functoriality of the packaged straightened object along ladders of cospans

For a commuting ladder of cospans in `RigSObj`

```
A  --f₀-->  B  <--g₀--  D
|a          |b          |d
A' --f₀'--> B' <--g₀'-- D'
```

* `hatMap n J : X̂_J ⟶ X̂'_J`, the induced map of straightened sections (`hatLift` at equal supports, natural by
  `hatLift_natural`), and its normalization `nhatMap = hatMap ⋙ collapse`;
* `hatMap_lift`, `nhatMap_lift`: compatibility with the Γ-lifts; `nhatMap_act`: with the full-support action;
* **`nObjMap : nObj f₀ g₀ ⟶ nObj f₀' g₀'`**, the induced morphism of `RigSObj`;
* **`nObjMap_nKapHom`**: `nObjMap ≫ κ̂' = κ̂ ≫ g` for `f₁ ≫ g = d ≫ f₁'`.
-/

open CategoryTheory Limits Simplicial StableAdams.GammaSpaceHomotopyTheory StableAdams.ConnectiveComplexKTheory.GammaSpaceRigidSections StableAdams.SectionedFibrationClassification StableAdams.SectionedFibrationClassification.RigidSubset
open StableAdams.ArithmeticFractureSquare.ModP.Et.Straighten StableAdams.AlgebraicPermutativeCategories.GradedPermCat

noncomputable section

universe u

namespace StableAdams.ArithmeticFractureSquare.ModP.Et

theorem hatLift_congr {C C' : Type*} [Category C] [Category C'] {X Y₀ X₁ : C ⥤ SSet.{u}}
    {X' Y₀' X₁' : C' ⥤ SSet.{u}} (f₀ : X ⟶ Y₀) (f₀' : X' ⟶ Y₀') (g₀ : X₁ ⟶ Y₀) (g₀' : X₁' ⟶ Y₀') {c : C} {c' : C'}
    {x x' : X.obj c ⟶ X'.obj c'} {y y' : Y₀.obj c ⟶ Y₀'.obj c'} {z z' : X₁.obj c ⟶ X₁'.obj c'}
    (hx : x = x') (hy : y = y') (hz : z = z') (sqf : x ≫ f₀'.app c' = f₀.app c ≫ y)
    (sqg : z ≫ g₀'.app c' = g₀.app c ≫ y) (sqf' : x' ≫ f₀'.app c' = f₀.app c ≫ y')
    (sqg' : z' ≫ g₀'.app c' = g₀.app c ≫ y') :
    hatLift f₀ f₀' x y sqf g₀ g₀' z sqg = hatLift f₀ f₀' x' y' sqf' g₀ g₀' z' sqg' := by
  subst hx hy hz
  rfl

theorem secNat_sq {A B A' B' : RigSObj.{u}} {f : A ⟶ B} {f' : A' ⟶ B'} {a : A ⟶ A'} {b : B ⟶ B'}
    (h : a ≫ f' = f ≫ b) (n : ℕ) (J : Vec n) (S : RS n) :
    (secNat a n J).app S ≫ (secNat f' n J).app S = (secNat f n J).app S ≫ (secNat b n J).app S := by
  rw [← NatTrans.comp_app, ← secNat_comp, h, secNat_comp, NatTrans.comp_app]

variable {A B D A' B' D' : RigSObj.{u}} (f₀ : A ⟶ B) (g₀ : D ⟶ B) (f₀' : A' ⟶ B') (g₀' : D' ⟶ B')
  (a : A ⟶ A') (b : B ⟶ B') (d : D ⟶ D') (sqf : a ≫ f₀' = f₀ ≫ b) (sqg : d ≫ g₀' = g₀ ≫ b)

/-- **The induced map of straightened sections.** -/
def hatMap (n : ℕ) (J : Vec n) :
    hat (secNat f₀ n J) (secNat g₀ n J) ⟶ hat (secNat f₀' n J) (secNat g₀' n J) where
  app S := hatLift (secNat f₀ n J) (secNat f₀' n J) ((secNat a n J).app S) ((secNat b n J).app S)
    (secNat_sq sqf n J S) (secNat g₀ n J) (secNat g₀' n J) ((secNat d n J).app S) (secNat_sq sqg n J S)
  naturality S T g := hatLift_natural _ _ g g _ _ _ _ _ _ ((secNat a n J).naturality g)
    ((secNat b n J).naturality g) _ _ _ _ _ _ ((secNat d n J).naturality g)

/-- The normalized induced map. -/
abbrev nhatMap (n : ℕ) (J : Vec n) : nhat f₀ g₀ n J ⟶ nhat f₀' g₀' n J :=
  Functor.whiskerRight (hatMap f₀ g₀ f₀' g₀' a b d sqf sqg n J)
    (StableAdams.AlgebraicPermutativeCategories.FullDomain.collapseF (J = zv (FinPt.of n)))

theorem nq_nhatMap (n : ℕ) (J : Vec n) :
    nq f₀ g₀ n J ≫ nhatMap f₀ g₀ f₀' g₀' a b d sqf sqg n J =
      hatMap f₀ g₀ f₀' g₀' a b d sqf sqg n J ≫ nq f₀' g₀' n J := rfl

variable {m n : ℕ} (e : FinPt.of m ⟶ FinPt.of n) (I : Vec m) (U : RS m)

theorem hatMap_pr (n : ℕ) (J : Vec n) (S : RS n) :
    (hatMap f₀ g₀ f₀' g₀' a b d sqf sqg n J).app S ≫ (prM (secNat f₀' n J) (secNat g₀' n J)).app S =
      (prM (secNat f₀ n J) (secNat g₀ n J)).app S ≫
        midLift (secNat f₀ n J) (secNat f₀' n J) ((secNat a n J).app S) ((secNat b n J).app S)
          (secNat_sq sqf n J S) :=
  hatLift_pr (secNat f₀ n J) (secNat f₀' n J) ((secNat a n J).app S) ((secNat b n J).app S) (secNat_sq sqf n J S)
    (secNat g₀ n J) (secNat g₀' n J) ((secNat d n J).app S) (secNat_sq sqg n J S)

theorem hatMap_j (n : ℕ) (J : Vec n) (S : RS n) :
    (hatMap f₀ g₀ f₀' g₀' a b d sqf sqg n J).app S ≫ (jM (secNat f₀' n J) (secNat g₀' n J)).app S =
      (jM (secNat f₀ n J) (secNat g₀ n J)).app S ≫ (secNat d n J).app S :=
  hatLift_j (secNat f₀ n J) (secNat f₀' n J) ((secNat a n J).app S) ((secNat b n J).app S) (secNat_sq sqf n J S)
    (secNat g₀ n J) (secNat g₀' n J) ((secNat d n J).app S) (secNat_sq sqg n J S)

/-- **The induced map commutes with the Γ-lifts.** -/
theorem hatMap_lift :
    hatLiftRig f₀ g₀ e I U ≫ (hatMap f₀ g₀ f₀' g₀' a b d sqf sqg n (MonoidGamma.push e I)).app (imageRS e I U) =
      (hatMap f₀ g₀ f₀' g₀' a b d sqf sqg m I).app U ≫ hatLiftRig f₀' g₀' e I U := by
  refine (hatLift_comp (sqg' := secNat_sq sqg n (MonoidGamma.push e I) (imageRS e I U)) ..).trans
    (Eq.trans ?_ (hatLift_comp (sqg := secNat_sq sqg m I U) ..).symm)
  exact hatLift_congr _ _ _ _ (RigSHom.φ_lift (show RigSHom _ _ from a) e I U)
    (RigSHom.φ_lift (show RigSHom _ _ from b) e I U) (RigSHom.φ_lift (show RigSHom _ _ from d) e I U) _ _ _ _

theorem nhatMap_lift :
    nLift f₀ g₀ e I U ≫ (nhatMap f₀ g₀ f₀' g₀' a b d sqf sqg n (MonoidGamma.push e I)).app (imageRS e I U) =
      (nhatMap f₀ g₀ f₀' g₀' a b d sqf sqg m I).app U ≫ nLift f₀' g₀' e I U := by
  refine (StableAdams.AlgebraicPermutativeCategories.FullDomain.collapseMap_comp _ _ _ _).trans (Eq.trans ?_
    (StableAdams.AlgebraicPermutativeCategories.FullDomain.collapseMap_comp _ _ _ _).symm)
  rw [hatMap_lift]

theorem nhatMap_act :
    nFiberAct f₀ g₀ e I ≫ (nhatMap f₀ g₀ f₀' g₀' a b d sqf sqg n (MonoidGamma.push e I)).app (fullRS n) =
      (nhatMap f₀ g₀ f₀' g₀' a b d sqf sqg m I).app (fullRS m) ≫ nFiberAct f₀' g₀' e I := by
  rw [nFiberAct, Category.assoc, NatTrans.naturality, ← Category.assoc, nhatMap_lift, Category.assoc, nFiberAct]

/-! ### The induced morphism of `RigSObj` -/

/-- The underlying map of Γ-spaces. -/
def nObjGamma : nGamma f₀ g₀ ⟶ nGamma f₀' g₀' where
  hom :=
    { app X :=
        { app K := ⟨fun x => ⟨x.1, ((nhatMap f₀ g₀ f₀' g₀' a b d sqf sqg X.n x.1).app (fullRS X.n)).app K x.2⟩,
            nhTot_eq_of_zero f₀' g₀' _ _ rfl rfl⟩
          naturality K L θ := Pointed.Hom.ext (funext fun x => by
            obtain ⟨J, y⟩ := x
            exact congrArg (Sigma.mk J)
              (NatTrans.naturality_apply ((nhatMap f₀ g₀ f₀' g₀' a b d sqf sqg X.n J).app (fullRS X.n)) θ y)) }
      naturality X Y e := NatTrans.ext (funext fun K => Pointed.Hom.ext (funext fun x => by
        obtain ⟨J, y⟩ := x
        exact congrArg (Sigma.mk _) (congrArg (fun φ => φ.app K y)
          (nhatMap_act f₀ g₀ f₀' g₀' a b d sqf sqg (m := X.n) (n := Y.n) e J)))) }

/-- **The induced morphism of packaged straightened objects.** -/
def nObjMap : nObj f₀ g₀ ⟶ nObj f₀' g₀' :=
  ({ base := ⟨nObjGamma f₀ g₀ f₀' g₀' a b d sqf sqg, fun _ _ _ => rfl⟩
     φ := fun n J S => (nhatMap f₀ g₀ f₀' g₀' a b d sqf sqg n J).app S
     φ_emb := fun n J S => NatTrans.ext (funext fun K => ConcreteCategory.hom_ext _ _ fun y =>
       Subtype.ext (by
         have h := congrArg (fun φ => φ.app K y) ((nhatMap f₀ g₀ f₀' g₀' a b d sqf sqg n J).naturality
           (incl (le_fullRS n S)))
         exact (congrArg (Sigma.mk J) h).symm))
     φ_natural := fun n J _ _ g => (nhatMap f₀ g₀ f₀' g₀' a b d sqf sqg n J).naturality g } :
    RigSHom (nObj f₀ g₀).X (nObj f₀' g₀').X)

theorem nObjMap_φ (n : ℕ) (J : Vec n) (S : RS n) :
    (show RigSHom _ _ from nObjMap f₀ g₀ f₀' g₀' a b d sqf sqg).φ n J S =
      (nhatMap f₀ g₀ f₀' g₀' a b d sqf sqg n J).app S := rfl

/-! ### Compatibility with `κ̂` -/

variable {G G' : RigSObj.{u}} (f₁ : D ⟶ G) (f₁' : D' ⟶ G') (g : G ⟶ G') (sq₁ : f₁ ≫ g = d ≫ f₁')
  (hG : ∀ (n : ℕ) (S : RS n), DSub ((G.X.sec n (zv (FinPt.of n))).obj S))
  (hG' : ∀ (n : ℕ) (S : RS n), DSub ((G'.X.sec n (zv (FinPt.of n))).obj S))

include sq₁ in
theorem nhatMap_nKappa (n : ℕ) (J : Vec n) :
    nhatMap f₀ g₀ f₀' g₀' a b d sqf sqg n J ≫ nKappa (f₀ := f₀') (g₀ := g₀') f₁' n J (zeroDSub hG' n J) =
      nKappa (f₀ := f₀) (g₀ := g₀) f₁ n J (zeroDSub hG n J) ≫ secNat g n J := by
  refine NatTrans.ext (funext fun S => collapse_hom_ext ?_)
  have e1 := congrArg (fun φ => φ.app S) (nq_nKappa (f₀ := f₀') (g₀ := g₀') f₁' n J (zeroDSub hG' n J))
  have e2 := congrArg (fun φ => φ.app S) (nq_nKappa (f₀ := f₀) (g₀ := g₀) f₁ n J (zeroDSub hG n J))
  simp only [NatTrans.comp_app] at e1 e2
  have e4 := secNat_sq sq₁ n J S
  change (nq f₀ g₀ n J).app S ≫ ((nhatMap f₀ g₀ f₀' g₀' a b d sqf sqg n J).app S ≫
      (nKappa (f₀ := f₀') (g₀ := g₀') f₁' n J (zeroDSub hG' n J)).app S) =
    (nq f₀ g₀ n J).app S ≫ ((nKappa (f₀ := f₀) (g₀ := g₀) f₁ n J (zeroDSub hG n J)).app S ≫ (secNat g n J).app S)
  calc _ = (hatMap f₀ g₀ f₀' g₀' a b d sqf sqg n J).app S ≫ ((nq f₀' g₀' n J).app S ≫
          (nKappa (f₀ := f₀') (g₀ := g₀') f₁' n J (zeroDSub hG' n J)).app S) := rfl
    _ = ((hatMap f₀ g₀ f₀' g₀' a b d sqf sqg n J).app S ≫ (jM (secNat f₀' n J) (secNat g₀' n J)).app S) ≫
          (secNat f₁' n J).app S := by rw [e1, Category.assoc]
    _ = (jM (secNat f₀ n J) (secNat g₀ n J)).app S ≫ ((secNat f₁ n J).app S ≫ (secNat g n J).app S) := by
          rw [hatMap_j, Category.assoc, e4]
    _ = _ := by rw [← Category.assoc, ← e2, Category.assoc]

include sq₁ in
/-- **The induced map intertwines the descended paper maps**: `nObjMap ≫ κ̂' = κ̂ ≫ g`. -/
theorem nObjMap_nKapHom :
    nObjMap f₀ g₀ f₀' g₀' a b d sqf sqg ≫ nKapHom f₀' g₀' f₁' hG' = nKapHom f₀ g₀ f₁ hG ≫ g := by
  apply RigSHom.ext
  apply GradedHom.ext
  apply ObjectProperty.hom_ext
  refine NatTrans.ext (funext fun X => NatTrans.ext (funext fun K => Pointed.Hom.ext (funext fun x => ?_)))
  obtain ⟨J, y⟩ := x
  have E0 := congrArg (fun ψ => NatTrans.app ψ (fullRS X.n))
    (nhatMap_nKappa f₀ g₀ f₀' g₀' a b d sqf sqg f₁ f₁' g sq₁ hG hG' X.n J)
  simp only [NatTrans.comp_app] at E0
  have E : ((nhatMap f₀ g₀ f₀' g₀' a b d sqf sqg X.n J).app (fullRS X.n) ≫
      (nKappa (f₀ := f₀') (g₀ := g₀') f₁' X.n J (zeroDSub hG' X.n J)).app (fullRS X.n)) ≫
        G'.X.emb X.n J (fullRS X.n) =
      (nKappa (f₀ := f₀) (g₀ := g₀) f₁ X.n J (zeroDSub hG X.n J)).app (fullRS X.n) ≫
        (G.X.emb X.n J (fullRS X.n) ≫ (show RigSHom _ _ from g).base.fiberMap X.n J) := by
    rw [E0, Category.assoc, secNat_app, (show RigSHom _ _ from g).φ_emb]
  have E' := congrArg (fun φ => NatTrans.app φ K) E
  exact congrArg Subtype.val (ConcreteCategory.congr_hom E' y)

variable {A₁ A₁' : RigSObj.{u}} (z : A₁ ⟶ A) (t₁ : A₁ ⟶ D) (hsq : t₁ ≫ g₀ = z ≫ f₀)
  (z' : A₁' ⟶ A') (t₁' : A₁' ⟶ D') (hsq' : t₁' ≫ g₀' = z' ≫ f₀') (a₁ : A₁ ⟶ A₁')
  (hza : z ≫ a = a₁ ≫ z') (htd : t₁ ≫ d = a₁ ≫ t₁')

end StableAdams.ArithmeticFractureSquare.ModP.Et
