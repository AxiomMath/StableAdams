module

public import StableAdams.AlgebraicTopology.GammaSpace.RigidSection.Straightening.FullSupportEmbedding
public import StableAdams.AlgebraicTopology.GammaSpace.RigidSection.Straightening.GammaLift
public import StableAdams.AlgebraicTopology.Completion.UniverseLift.Subsingleton
import StableAdams.AlgebraicTopology.GammaSpace.RigidSection.Straightening.CrossIndexLiftNaturality
import StableAdams.AlgebraicTopology.AdamsConjecture.ComparisonZigzag.GammaLiftCospan
import StableAdams.AlgebraicTopology.AdamsConjecture.DiskModel.ArithmeticInputs.ZeroGrade
import StableAdams.AlgebraicTopology.SimplicialSet.WeakHomotopyEquivalence.StdSimplex
import StableAdams.Topology.Homotopy.WeakHomotopyEquivalence.TwoOutOfThree
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Singleton normalization of the straightened rigid sections

For a one-step zigzag of Γ-spaces with rigid sections `A →f₀ B ←g₀ D →f₁ G` the straightened sections
`X̂_J^S(𝐧) = hat (f₀) (g₀)` are contractible but not a point at the zero grade (the factorization `mid` of a map of
points is only contractible). The **normalized straightened sections** collapse exactly the zero grade:
`nhat n J = X̂_J ⋙ collapse (J = 0)`.

* `collπ`: the quotient `X ⟶ collapse c X`; `nq n J : X̂_J ⟶ nhat n J`; at positive grades it is the inverse of the
  collapse isomorphism, hence an isomorphism (`isIso_nq_pos`);
* **`weq_nq_zero`**: at the zero grade, given degreewise subsingleton zero-grade sections of `A` and `B` with vertices
  in `A` and `D` and `g₀` an equivalence, `nq` is a weak equivalence (the source comparison through `iM`, `prM` and
  the contractible collapses — the actual contractibility argument, not an identification of `X̂_0` with a point);
* `nLift`: the normalized Γ-lifts (`collapseMap` of `hatLiftRig`), with **`nLift_raise`**, **`nLift_lower`**
  and the full-support **`nLift_emb`** for `nFiberAct`;
* `nKappa`: the descended straightened map `nhat ⟶ G.sec`, defined at the zero grade because the zero-grade sections
  of `G` are degreewise subsingleton; **`nq_nKappa`** (`nq ≫ κ̂ = κ = j ≫ f₁`) and **`nLift_nKappa`** (Γ-lifts);
* `nS = sRig ≫ nq`: the normalized source map, with **`nS_lift`**.
-/

open CategoryTheory Limits Simplicial StableAdams.GammaSpaceHomotopyTheory StableAdams.ConnectiveComplexKTheory.GammaSpaceRigidSections StableAdams.SectionedFibrationClassification StableAdams.SectionedFibrationClassification.RigidSubset
open StableAdams.ArithmeticFractureSquare.ModP.Et.Straighten StableAdams.AlgebraicPermutativeCategories.GradedPermCat

noncomputable section

universe u

namespace StableAdams.ArithmeticFractureSquare.ModP.Et

/-! ### The collapse quotient -/

/-- The quotient onto the collapse. -/
def collπ (c : Prop) (X : SSet.{u}) : X ⟶ StableAdams.AlgebraicPermutativeCategories.FullDomain.collapse c X where
  app _ := TypeCat.ofHom (Quot.mk _)
  naturality _ _ _ := rfl

theorem collπ_natural (c : Prop) {X Y : SSet.{u}} (f : X ⟶ Y) :
    f ≫ collπ c Y = collπ c X ≫ (StableAdams.AlgebraicPermutativeCategories.FullDomain.collapseF c).map f := rfl

theorem collπ_eq_inv {c : Prop} (hc : ¬ c) (X : SSet.{u}) :
    collπ c X = (StableAdams.AlgebraicPermutativeCategories.FullDomain.collapseIsoOfNot hc X).inv := rfl

/-- Equality of maps out of a collapse is checked on representatives. -/
theorem collapse_hom_ext {c : Prop} {X Y : SSet.{u}} {φ ψ : StableAdams.AlgebraicPermutativeCategories.FullDomain.collapse c X ⟶ Y}
    (h : collπ c X ≫ φ = collπ c X ≫ ψ) : φ = ψ :=
  NatTrans.ext (funext fun k => ConcreteCategory.hom_ext _ _ fun q => by
    induction q using Quot.ind with
    | mk x => exact congrArg (fun χ => (χ.app k) x) h)

theorem collapseMap_square {c₁ c₂ c₃ c₄ : Prop} (h₁ : c₁ → c₂) (h₂ : c₂ → c₄) (h₃ : c₁ → c₃) (h₄ : c₃ → c₄)
    {X Y Y' Z : SSet.{u}} {a : X ⟶ Y} {b : Y ⟶ Z} {a' : X ⟶ Y'} {b' : Y' ⟶ Z} (e : a ≫ b = a' ≫ b') :
    StableAdams.AlgebraicPermutativeCategories.FullDomain.collapseMap h₁ a ≫ StableAdams.AlgebraicPermutativeCategories.FullDomain.collapseMap h₂ b =
      StableAdams.AlgebraicPermutativeCategories.FullDomain.collapseMap h₃ a' ≫ StableAdams.AlgebraicPermutativeCategories.FullDomain.collapseMap h₄ b' :=
  NatTrans.ext (funext fun k => ConcreteCategory.hom_ext _ _ fun q => by
    induction q using Quot.ind with
    | mk x => exact congrArg (Quot.mk _) (congrArg (fun χ => (χ.app k) x) e))

/-! ### Weak contractibility tools -/

theorem weq_of_dsub_dsub {X Y : SSet.{u}} (hX : DSub X) (hY : DSub Y) (x : X _⦋0⦌) (y : Y _⦋0⦌) (f : X ⟶ Y) :
    SSetW.IsWeakEquivalence f := by
  have := contractibleSpace_of_dsub hX x
  have := contractibleSpace_of_dsub hY y
  exact StableAdams.GammaSpaceHomotopyTheory.PuncturedCellRetraction.isWeakEquivalence_of_contractible f

theorem dsub_collapse_true {c : Prop} (hc : c) (X : SSet.{u}) : DSub (StableAdams.AlgebraicPermutativeCategories.FullDomain.collapse c X) :=
  dsub_collapse hc X

/-! ### Normalized straightened sections -/

variable {A B D G : RigSObj.{u}} (f₀ : A ⟶ B) (g₀ : D ⟶ B) (f₁ : D ⟶ G)

/-- **The normalized straightened sections.** -/
abbrev nhat (n : ℕ) (J : Vec n) : RS n ⥤ SSet.{u} :=
  hat (secNat f₀ n J) (secNat g₀ n J) ⋙ StableAdams.AlgebraicPermutativeCategories.FullDomain.collapseF (J = zv (FinPt.of n))

/-- The normalization quotient `X̂_J ⟶ nhat n J`. -/
def nq (n : ℕ) (J : Vec n) : hat (secNat f₀ n J) (secNat g₀ n J) ⟶ nhat f₀ g₀ n J where
  app _ := collπ _ _
  naturality _ _ _ := collπ_natural _ _

theorem isIso_nq_pos {n : ℕ} {J : Vec n} (hc : ¬ J = zv (FinPt.of n)) (S : RS n) : IsIso ((nq f₀ g₀ n J).app S) := by
  change IsIso (collπ _ _)
  rw [collπ_eq_inv hc]
  infer_instance

/-- **At the zero grade the normalization is a weak equivalence** (actual contractibility argument). -/
theorem weq_nq_zero (hg : RigSObj.IsEquiv g₀) {n : ℕ} (S : RS n)
    (hA : DSub ((A.X.sec n (zv (FinPt.of n))).obj S)) (hB : DSub ((B.X.sec n (zv (FinPt.of n))).obj S))
    (a : ((A.X.sec n (zv (FinPt.of n))).obj S) _⦋0⦌) (d : ((D.X.sec n (zv (FinPt.of n))).obj S) _⦋0⦌) :
    SSetW.IsWeakEquivalence ((nq f₀ g₀ n (zv (FinPt.of n))).app S) := by
  set J := zv (FinPt.of n)
  have hc : J = zv (FinPt.of n) := rfl
  -- a vertex of the straightened source
  let v : Δ[0] ⟶ (hat (secNat f₀ n J) (secNat g₀ n J)).obj S :=
    pullback.lift (SSet.const a ≫ (iM (secNat f₀ n J)).app S) (SSet.const d) (dsub_ext hB _ _) ≫
      (pullbackObjIso (qM (secNat f₀ n J)) (secNat g₀ n J) S).inv
  have hiM := weq_iM (secNat f₀ n J) S
  have hpr := weq_prM (secNat f₀ n J) (secNat g₀ n J) (objWeak_secNat hg n J) S
  -- the collapse of `mid` and of `hat` are contractible
  have hm : SSetW.IsWeakEquivalence (collπ (J = zv (FinPt.of n)) ((mid (secNat f₀ n J)).obj S)) :=
    SSetW.IsWeakEquivalence.of_comp_right hiM
      (weq_of_dsub_dsub hA (dsub_collapse_true hc _) a
        ((collπ _ _).app _ (((iM (secNat f₀ n J)).app S).app _ a)) _)
  have hcp : SSetW.IsWeakEquivalence ((StableAdams.AlgebraicPermutativeCategories.FullDomain.collapseF (J = zv (FinPt.of n))).map
      ((prM (secNat f₀ n J) (secNat g₀ n J)).app S)) :=
    weq_of_dsub_dsub (dsub_collapse_true hc _) (dsub_collapse_true hc _)
      ((collπ _ _).app _ (SSet.yonedaEquiv v)) ((collπ _ _).app _ (((iM (secNat f₀ n J)).app S).app _ a)) _
  have e := collπ_natural (J = zv (FinPt.of n)) ((prM (secNat f₀ n J) (secNat g₀ n J)).app S)
  have h2 : SSetW.IsWeakEquivalence (collπ (J = zv (FinPt.of n)) ((hat (secNat f₀ n J) (secNat g₀ n J)).obj S) ≫
      (StableAdams.AlgebraicPermutativeCategories.FullDomain.collapseF (J = zv (FinPt.of n))).map
        ((prM (secNat f₀ n J) (secNat g₀ n J)).app S)) := by
    rw [← e]; exact hpr.comp hm
  exact SSetW.IsWeakEquivalence.of_comp_left hcp h2

variable {m n : ℕ} (d : FinPt.of m ⟶ FinPt.of n) (I : Vec m)

/-- **The normalized Γ-lift.** -/
def nLift (U : RS m) : (nhat f₀ g₀ m I).obj U ⟶ (nhat f₀ g₀ n (MonoidGamma.push d I)).obj (imageRS d I U) :=
  StableAdams.AlgebraicPermutativeCategories.FullDomain.collapseMap (fun h => (congrArg (MonoidGamma.push d) h).trans (push_zv d))
    (hatLiftRig f₀ g₀ d I U)

theorem nq_nLift (U : RS m) :
    (nq f₀ g₀ m I).app U ≫ nLift f₀ g₀ d I U =
      hatLiftRig f₀ g₀ d I U ≫ (nq f₀ g₀ n (MonoidGamma.push d I)).app (imageRS d I U) := rfl

theorem nLift_raise {U V : RS m} (h : U.carrier ⊆ V.carrier) :
    (nhat f₀ g₀ m I).map (incl h) ≫ nLift f₀ g₀ d I V =
      nLift f₀ g₀ d I U ≫ (nhat f₀ g₀ n (MonoidGamma.push d I)).map (incl (rigidImage_mono h)) :=
  collapseMap_square _ _ _ _ (hatLiftRig_raise f₀ g₀ d I h)

theorem nLift_lower {U V : RS m} (h : V.carrier ⊆ U.carrier) :
    (nhat f₀ g₀ m I).map (retr h) ≫ nLift f₀ g₀ d I V =
      nLift f₀ g₀ d I U ≫ (nhat f₀ g₀ n (MonoidGamma.push d I)).map (retr (rigidImage_mono h)) :=
  collapseMap_square _ _ _ _ (hatLiftRig_lower f₀ g₀ d I h)

/-- The normalized full-support Γ-action. -/
def nFiberAct :
    (nhat f₀ g₀ m I).obj (fullRS m) ⟶ (nhat f₀ g₀ n (MonoidGamma.push d I)).obj (fullRS n) :=
  nLift f₀ g₀ d I (fullRS m) ≫ embF _ (imageRS d I (fullRS m))

/-- **The lift–embedding square for the normalized sections.** -/
theorem nLift_emb (U : RS m) :
    nLift f₀ g₀ d I U ≫ embF _ (imageRS d I U) = embF _ U ≫ nFiberAct f₀ g₀ d I := by
  rw [nFiberAct, ← Category.assoc]
  erw [nLift_raise f₀ g₀ d I (le_fullRS m U)]
  rw [Category.assoc]
  exact congrArg (nLift f₀ g₀ d I U ≫ ·) (embF_incl _ _).symm

/-! ### The descended straightened map -/

variable {f₀ g₀}

/-- **The descended straightened map** `nhat n J ⟶ G.sec n J`. -/
def nKappa (n : ℕ) (J : Vec n) (hG : J = zv (FinPt.of n) → ∀ S, DSub ((G.X.sec n J).obj S)) :
    nhat f₀ g₀ n J ⟶ G.X.sec n J where
  app S :=
    { app := fun k => TypeCat.ofHom (Quot.lift (((jM (secNat f₀ n J) (secNat g₀ n J) ≫ secNat f₁ n J).app S).app k)
        (fun _ _ hc => (hG hc S k).elim _ _))
      naturality := fun k k' θ => by
        refine ConcreteCategory.hom_ext _ _ fun q => ?_
        induction q using Quot.ind with
        | mk x =>
          exact ConcreteCategory.congr_hom
            (((jM (secNat f₀ n J) (secNat g₀ n J) ≫ secNat f₁ n J).app S).naturality θ) x }
  naturality S T φ := by
    refine NatTrans.ext (funext fun k => ConcreteCategory.hom_ext _ _ fun q => ?_)
    induction q using Quot.ind with
    | mk x =>
      exact ConcreteCategory.congr_hom
        (NatTrans.congr_app ((jM (secNat f₀ n J) (secNat g₀ n J) ≫ secNat f₁ n J).naturality φ) k) x

theorem nq_nKappa (n : ℕ) (J : Vec n) (hG : J = zv (FinPt.of n) → ∀ S, DSub ((G.X.sec n J).obj S)) :
    nq f₀ g₀ n J ≫ nKappa f₁ n J hG = jM (secNat f₀ n J) (secNat g₀ n J) ≫ secNat f₁ n J := rfl

/-- **The descended straightened map commutes with the Γ-lifts.** -/
theorem nLift_nKappa (U : RS m) (hGm : I = zv (FinPt.of m) → ∀ S, DSub ((G.X.sec m I).obj S))
    (hGn : MonoidGamma.push d I = zv (FinPt.of n) → ∀ S, DSub ((G.X.sec n (MonoidGamma.push d I)).obj S)) :
    nLift f₀ g₀ d I U ≫ (nKappa f₁ n _ hGn).app (imageRS d I U) = (nKappa f₁ m I hGm).app U ≫ G.X.lift d I U := by
  apply collapse_hom_ext
  have e1 := nq_nLift f₀ g₀ d I U
  have e2 := congrArg (fun φ => φ.app (imageRS d I U))
    (nq_nKappa (f₀ := f₀) (g₀ := g₀) f₁ n (MonoidGamma.push d I) hGn)
  have e3 := congrArg (fun φ => φ.app U) (nq_nKappa (f₀ := f₀) (g₀ := g₀) f₁ m I hGm)
  have e4 := hatLiftRig_kappa f₀ g₀ f₁ d I U
  simp only [NatTrans.comp_app] at e2 e3 e4
  exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) e1).trans ((Category.assoc _ _ _).trans
    ((congrArg (hatLiftRig f₀ g₀ d I U ≫ ·) e2).trans (e4.trans
      ((congrArg (· ≫ G.X.lift d I U) e3.symm).trans (Category.assoc _ _ _))))))

/-! ### The normalized source map -/

variable (f₀ g₀) {A₁ : RigSObj.{u}} (z : A₁ ⟶ A) (t₁ : A₁ ⟶ D) (hsq : t₁ ≫ g₀ = z ≫ f₀)

/-- The normalized source map. -/
def nS (n : ℕ) (J : Vec n) : A₁.X.sec n J ⟶ nhat f₀ g₀ n J := sRig f₀ g₀ z t₁ hsq n J ≫ nq f₀ g₀ n J

/-- **The normalized source map commutes with the Γ-lifts.** -/
theorem nS_lift (U : RS m) :
    A₁.X.lift d I U ≫ (nS f₀ g₀ z t₁ hsq n (MonoidGamma.push d I)).app (imageRS d I U) =
      (nS f₀ g₀ z t₁ hsq m I).app U ≫ nLift f₀ g₀ d I U := by
  change A₁.X.lift d I U ≫ ((sRig f₀ g₀ z t₁ hsq n _).app _ ≫ (nq f₀ g₀ n _).app _) =
    ((sRig f₀ g₀ z t₁ hsq m I).app U ≫ (nq f₀ g₀ m I).app U) ≫ nLift f₀ g₀ d I U
  rw [Category.assoc, nq_nLift, ← Category.assoc, ← Category.assoc, sRig_lift]

end StableAdams.ArithmeticFractureSquare.ModP.Et
