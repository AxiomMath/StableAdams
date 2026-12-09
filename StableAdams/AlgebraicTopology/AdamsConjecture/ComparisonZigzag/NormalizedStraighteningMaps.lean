module

public import StableAdams.AlgebraicTopology.GammaSpace.RigidSection.Straightening.Normalization.GradedGammaSpace
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The paper map `κ̂` and the source comparison as morphisms of `RigSObj`

For a step `A₁ →(z, t₁) (A →f₀ B ←g₀ D) →f₁ G` with `t₁ ≫ g₀ = z ≫ f₀`, and degreewise subsingleton zero-grade
sections of `G`:

* `kapFib n J : nhat n J (𝐧) ⟶ G_J(𝐧)`, the descended straightened map followed by the full-support embedding,
  with `kapFib_act` (Γ-equivariance) and `kapFib_pt` (it sends the base point to the base point);
* **`nKapHom : nObj f₀ g₀ ⟶ G`**: the actual morphism of `RigSObj` whose underlying graded map is
  `⟨J, x⟩ ↦ kapFib n J x` and whose section maps are `nKappa`;
* `srcF n J : A₁_J(𝐧) ⟶ nhat n J (𝐧)`, with `srcF_act`;
* **`nSrcHom : A₁ ⟶ nObj f₀ g₀`**: the actual morphism of `RigSObj` whose section maps are `nS = sRig ≫ nq`;
* **`nSrcHom_nKapHom`**: `nSrcHom ≫ nKapHom = t₁ ≫ f₁` in `RigSObj`.
-/

open CategoryTheory Limits Simplicial StableAdams.GammaSpaceHomotopyTheory StableAdams.ConnectiveComplexKTheory.GammaSpaceRigidSections StableAdams.SectionedFibrationClassification StableAdams.SectionedFibrationClassification.RigidSubset
open StableAdams.ArithmeticFractureSquare.ModP.Et.Straighten StableAdams.AlgebraicPermutativeCategories.GradedPermCat

noncomputable section

universe u

namespace StableAdams.ArithmeticFractureSquare.ModP.Et

/-! ### Generic facts on rigid sections -/

@[reassoc]
theorem liftFull (X : RigSObj.{u}) {m n : ℕ} (d : FinPt.of m ⟶ FinPt.of n) (J : Vec m) :
    (X.X.fullIso m J).inv ≫ X.X.lift d J (fullRS m) ≫ (X.X.sec n _).map (incl (le_fullRS n _)) =
      X.G.fiberAct d J ≫ (X.X.fullIso n _).inv := by
  have h1 : (X.X.fullIso m J).inv ≫ X.X.emb m J (fullRS m) = 𝟙 _ := (X.X.fullIso m J).inv_hom_id
  have h2 : (X.X.fullIso n (MonoidGamma.push d J)).inv ≫ X.X.emb n _ (fullRS n) = 𝟙 _ :=
    (X.X.fullIso n _).inv_hom_id
  rw [← cancel_mono (X.X.emb n _ (fullRS n))]
  simp only [Category.assoc, X.X.emb_incl, X.X.lift_emb, h2, Category.comp_id]
  rw [← Category.assoc, h1, Category.id_comp]

theorem zeroDSub {G : RigSObj.{u}} (hG : ∀ (n : ℕ) (S : RS n), DSub ((G.X.sec n (zv (FinPt.of n))).obj S))
    (n : ℕ) (J : Vec n) : J = zv (FinPt.of n) → ∀ S, DSub ((G.X.sec n J).obj S) := by
  intro h S
  subst h
  exact hG n S

theorem hatPt_j {A B D : RigSObj.{u}} (f₀ : A ⟶ B) (g₀ : D ⟶ B) (n : ℕ) :
    hatPt f₀ g₀ n ≫ (jM (secNat f₀ n _) (secNat g₀ n _)).app (fullRS n) = secPt D n := by
  rw [hatPt, Category.assoc]
  erw [pullbackObjIso_inv_comp_snd]
  exact pullback.lift_snd _ _ _

/-! ### The descended paper map -/

variable {A B D G : RigSObj.{u}} (f₀ : A ⟶ B) (g₀ : D ⟶ B) (f₁ : D ⟶ G)
  (hG : ∀ (n : ℕ) (S : RS n), DSub ((G.X.sec n (zv (FinPt.of n))).obj S))

/-- The descended paper map on full-support values, into the grade fibre of `G`. -/
def kapFib (n : ℕ) (J : Vec n) : (nhat f₀ g₀ n J).obj (fullRS n) ⟶ G.G.fiber n J :=
  (nKappa (f₀ := f₀) (g₀ := g₀) f₁ n J (zeroDSub hG n J)).app (fullRS n) ≫ G.X.emb n J (fullRS n)

theorem embF_kapFib (n : ℕ) (J : Vec n) (S : RS n) :
    embF (nhat f₀ g₀ n J) S ≫ kapFib f₀ g₀ f₁ hG n J =
      (nKappa (f₀ := f₀) (g₀ := g₀) f₁ n J (zeroDSub hG n J)).app S ≫ G.X.emb n J S := by
  rw [kapFib, ← Category.assoc, NatTrans.naturality, Category.assoc, G.X.emb_incl]

theorem kapFib_act {m n : ℕ} (d : FinPt.of m ⟶ FinPt.of n) (J : Vec m) :
    nFiberAct f₀ g₀ d J ≫ kapFib f₀ g₀ f₁ hG n (MonoidGamma.push d J) =
      kapFib f₀ g₀ f₁ hG m J ≫ G.G.fiberAct d J := by
  rw [nFiberAct, Category.assoc, embF_kapFib, ← Category.assoc, nLift_nKappa, Category.assoc, G.X.lift_emb,
    ← Category.assoc]
  rfl

theorem kapFib_pt (n : ℕ) (K : SimplexCategoryᵒᵖ) :
    ((kapFib f₀ g₀ f₁ hG n (zv (FinPt.of n))).app K (nhTotPt f₀ g₀ n K).2).1 =
      ((G.G.E.obj.obj (FinPt.of n)).obj K).point := by
  have e : hatPt f₀ g₀ n ≫ (jM (secNat f₀ n _) (secNat g₀ n _)).app (fullRS n) ≫
      (secNat f₁ n _).app (fullRS n) ≫ G.X.emb n _ (fullRS n) = ptMap G.G n := by
    rw [← Category.assoc, hatPt_j, ← Category.assoc, secPt_map, secPt_emb]
  exact congrArg (fun φ => (φ.app K (nhPtS K)).1) e

/-- The underlying map of Γ-spaces of `κ̂`. -/
def kapGamma : nGamma f₀ g₀ ⟶ G.G.E where
  hom :=
    { app X :=
        { app K := ⟨fun x => ((kapFib f₀ g₀ f₁ hG X.n x.1).app K x.2).1, kapFib_pt f₀ g₀ f₁ hG X.n K⟩
          naturality K L θ := Pointed.Hom.ext (funext fun x => by
            obtain ⟨J, y⟩ := x
            exact congrArg Subtype.val (NatTrans.naturality_apply (kapFib f₀ g₀ f₁ hG X.n J) θ y)) }
      naturality X Y d := NatTrans.ext (funext fun K => Pointed.Hom.ext (funext fun x => by
        obtain ⟨J, y⟩ := x
        exact congrArg (fun φ => (φ.app K y).1) (kapFib_act f₀ g₀ f₁ hG (m := X.n) (n := Y.n) d J))) }

/-- The graded map of `κ̂`. -/
def kapGraded : GradedHom (nGraded f₀ g₀) G.G :=
  ⟨kapGamma f₀ g₀ f₁ hG, fun n K x => ((kapFib f₀ g₀ f₁ hG n x.1).app K x.2).2⟩

/-- **The descended paper map `κ̂ : X̂ ⟶ G` in `RigSObj`.** -/
def nKapHom : nObj f₀ g₀ ⟶ G :=
  ({ base := kapGraded f₀ g₀ f₁ hG
     φ := fun n J S => (nKappa (f₀ := f₀) (g₀ := g₀) f₁ n J (zeroDSub hG n J)).app S
     φ_emb := fun n J S => NatTrans.ext (funext fun K => ConcreteCategory.hom_ext _ _ fun y =>
       Subtype.ext (congrArg (fun φ => (φ.app K y).1) (embF_kapFib f₀ g₀ f₁ hG n J S)).symm)
     φ_natural := fun n J _ _ g => (nKappa (f₀ := f₀) (g₀ := g₀) f₁ n J (zeroDSub hG n J)).naturality g } :
    RigSHom (nObj f₀ g₀).X G.X)

theorem nKapHom_φ (n : ℕ) (J : Vec n) (S : RS n) :
    (show RigSHom _ _ from nKapHom f₀ g₀ f₁ hG).φ n J S =
      (nKappa (f₀ := f₀) (g₀ := g₀) f₁ n J (zeroDSub hG n J)).app S := rfl

/-! ### The normalized source comparison -/

variable {A₁ : RigSObj.{u}} (z : A₁ ⟶ A) (t₁ : A₁ ⟶ D) (hsq : t₁ ≫ g₀ = z ≫ f₀)

/-- The source map on grade fibres. -/
def srcF (n : ℕ) (J : Vec n) : A₁.G.fiber n J ⟶ (nhat f₀ g₀ n J).obj (fullRS n) :=
  (A₁.X.fullIso n J).inv ≫ (nS f₀ g₀ z t₁ hsq n J).app (fullRS n)

theorem srcF_act {m n : ℕ} (d : FinPt.of m ⟶ FinPt.of n) (J : Vec m) :
    A₁.G.fiberAct d J ≫ srcF f₀ g₀ z t₁ hsq n (MonoidGamma.push d J) =
      srcF f₀ g₀ z t₁ hsq m J ≫ nFiberAct f₀ g₀ d J := by
  simp only [srcF, nFiberAct, Category.assoc]
  rw [← Category.assoc ((nS f₀ g₀ z t₁ hsq m J).app (fullRS m)), ← nS_lift, Category.assoc,
    ← NatTrans.naturality, liftFull_assoc]

theorem emb_srcF (n : ℕ) (J : Vec n) (S : RS n) :
    A₁.X.emb n J S ≫ srcF f₀ g₀ z t₁ hsq n J = (nS f₀ g₀ z t₁ hsq n J).app S ≫ embF (nhat f₀ g₀ n J) S := by
  rw [srcF, ← Category.assoc, RigS.emb_fullInv, NatTrans.naturality]

/-- The source map on simplices of the graded Γ-space. -/
def srcVal (n : ℕ) (K : SimplexCategoryᵒᵖ) (x : (A₁.G.E.obj.obj (FinPt.of n)).obj K) :
    (nhTotObj f₀ g₀ n).obj K :=
  ⟨A₁.G.grade n K x, (srcF f₀ g₀ z t₁ hsq n _).app K ⟨x, rfl⟩⟩

theorem sigma_src (n : ℕ) (K : SimplexCategoryᵒᵖ) (J : Vec n) (y : (A₁.G.fiber n J).obj K) :
    (⟨J, (srcF f₀ g₀ z t₁ hsq n J).app K y⟩ : (nhTotObj f₀ g₀ n).obj K) = srcVal f₀ g₀ z t₁ hsq n K y.1 := by
  obtain ⟨x, hx⟩ := y
  subst hx
  rfl

/-- The underlying map of Γ-spaces of the source comparison. -/
def srcGamma : A₁.G.E ⟶ nGamma f₀ g₀ where
  hom :=
    { app X :=
        { app K := ⟨srcVal f₀ g₀ z t₁ hsq X.n K,
            nhTot_eq_of_zero f₀ g₀ _ _ (grade_point A₁.G X.n K) rfl⟩
          naturality K L θ := Pointed.Hom.ext (funext fun x =>
            (sigma_src f₀ g₀ z t₁ hsq X.n L _ ((A₁.G.fiber X.n _).map θ ⟨x, rfl⟩)).symm.trans
              (congrArg (Sigma.mk _) (NatTrans.naturality_apply (srcF f₀ g₀ z t₁ hsq X.n _) θ ⟨x, rfl⟩))) }
      naturality X Y d := NatTrans.ext (funext fun K => Pointed.Hom.ext (funext fun x =>
        (sigma_src f₀ g₀ z t₁ hsq Y.n K _ ((A₁.G.fiberAct (m := X.n) (n := Y.n) d _).app K ⟨x, rfl⟩)).symm.trans
          (congrArg (Sigma.mk _)
            (congrArg (fun φ => φ.app K ⟨x, rfl⟩) (srcF_act f₀ g₀ z t₁ hsq (m := X.n) (n := Y.n) d _))))) }

/-- The graded map of the source comparison. -/
def srcGraded : GradedHom A₁.G (nGraded f₀ g₀) := ⟨srcGamma f₀ g₀ z t₁ hsq, fun _ _ _ => rfl⟩

/-- **The normalized source comparison `s : A₁ ⟶ X̂` in `RigSObj`.** -/
def nSrcHom : A₁ ⟶ nObj f₀ g₀ :=
  ({ base := srcGraded f₀ g₀ z t₁ hsq
     φ := fun n J S => (nS f₀ g₀ z t₁ hsq n J).app S
     φ_emb := fun n J S => NatTrans.ext (funext fun K => ConcreteCategory.hom_ext _ _ fun y =>
       Subtype.ext (by
         have e := congrArg (fun φ => φ.app K y) (emb_srcF f₀ g₀ z t₁ hsq n J S)
         exact (congrArg (Sigma.mk J) e.symm).trans (sigma_src f₀ g₀ z t₁ hsq n K J ((A₁.X.emb n J S).app K y))))
     φ_natural := fun n J _ _ g => (nS f₀ g₀ z t₁ hsq n J).naturality g } :
    RigSHom A₁.X (nObj f₀ g₀).X)

theorem nSrcHom_φ (n : ℕ) (J : Vec n) (S : RS n) :
    (show RigSHom _ _ from nSrcHom f₀ g₀ z t₁ hsq).φ n J S = (nS f₀ g₀ z t₁ hsq n J).app S := rfl

/-! ### The factorization `κ̂ ∘ s = f₁ ∘ t₁` -/

theorem srcF_kapFib (n : ℕ) (J : Vec n) :
    srcF f₀ g₀ z t₁ hsq n J ≫ kapFib f₀ g₀ f₁ hG n J =
      (show RigSHom _ _ from t₁ ≫ f₁).base.fiberMap n J := by
  have h1 : (A₁.X.fullIso n J).inv ≫ A₁.X.emb n J (fullRS n) = 𝟙 _ := (A₁.X.fullIso n J).inv_hom_id
  have e : (nS f₀ g₀ z t₁ hsq n J).app (fullRS n) ≫
      (nKappa (f₀ := f₀) (g₀ := g₀) f₁ n J (zeroDSub hG n J)).app (fullRS n) =
      (secNat t₁ n J).app (fullRS n) ≫ (secNat f₁ n J).app (fullRS n) := by
    have e2 := congrArg (fun φ => φ.app (fullRS n))
      (nq_nKappa (f₀ := f₀) (g₀ := g₀) f₁ n J (zeroDSub hG n J))
    simp only [NatTrans.comp_app] at e2
    change ((sRig f₀ g₀ z t₁ hsq n J).app _ ≫ (nq f₀ g₀ n J).app _) ≫ _ = _
    rw [Category.assoc, e2, ← Category.assoc, sRig_j]
  rw [srcF, kapFib, Category.assoc, ← Category.assoc ((nS f₀ g₀ z t₁ hsq n J).app (fullRS n)), e,
    Category.assoc, secNat_app f₁, (show RigSHom _ _ from f₁).φ_emb,
    ← Category.assoc ((secNat t₁ n J).app (fullRS n)), secNat_app t₁, (show RigSHom _ _ from t₁).φ_emb,
    Category.assoc, ← Category.assoc (A₁.X.fullIso n J).inv, h1, Category.id_comp]
  exact (GradedHom.fiberMap_comp _ _ n J).symm

/-- **The factorization**: `nSrcHom ≫ nKapHom = t₁ ≫ f₁`. -/
theorem nSrcHom_nKapHom : nSrcHom f₀ g₀ z t₁ hsq ≫ nKapHom f₀ g₀ f₁ hG = t₁ ≫ f₁ := by
  apply RigSHom.ext
  apply GradedHom.ext
  apply ObjectProperty.hom_ext
  refine NatTrans.ext (funext fun X => NatTrans.ext (funext fun K => Pointed.Hom.ext (funext fun x => ?_)))
  exact congrArg (fun φ => (φ.app K ⟨x, rfl⟩).1) (srcF_kapFib f₀ g₀ f₁ hG z t₁ hsq X.n (A₁.G.grade X.n K x))

end StableAdams.ArithmeticFractureSquare.ModP.Et
