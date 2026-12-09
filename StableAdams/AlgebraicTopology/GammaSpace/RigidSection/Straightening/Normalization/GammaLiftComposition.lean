module

public import StableAdams.AlgebraicTopology.GammaSpace.RigidSection.Straightening.Normalization.Sections
import Mathlib.Tactic.TypeStar
import StableAdams.AlgebraicTopology.GammaSpace.RigidSection.Straightening.CrossIndexLiftFunctoriality
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Composition and identity laws for the normalized straightened Γ-lifts

The Γ-lifts of rigid sections carry no composition field: `d ≫ e` changes the grade `(d ≫ e)_* I = e_* d_* I` and
the support `(d ≫ e)_I U = e_{d_* I} d_I U` only up to propositional equality. This file proves the composition and
identity laws, transported along those equalities by `eqToHom`:

* `imageRS_comp`, `imageRS_id`: strict composition and identity of the graded images;
* `secT`, `secT_emb`: transport of sections along equal grades and supports;
* **`lift_comp_T`**, **`lift_id_T`**: the lifts of any `RigSObj` compose (monomorphism cancellation against `emb`);
* `hatLift_secT`: straightened lifts commute with the transports;
* **`hatLiftRig_comp`**, **`hatLiftRig_id`**: the straightened Γ-lifts compose (`hatLift_comp`, `hatLift_id`);
* **`nLift_comp`**, **`nLift_id`**, **`nFiberAct_comp`**, **`nFiberAct_id`**: the normalized lifts and the normalized
  full-support action compose.
-/

open CategoryTheory Limits Simplicial StableAdams.GammaSpaceHomotopyTheory StableAdams.ConnectiveComplexKTheory.GammaSpaceRigidSections StableAdams.SectionedFibrationClassification StableAdams.SectionedFibrationClassification.RigidSubset
open StableAdams.ArithmeticFractureSquare.ModP.Et.Straighten StableAdams.AlgebraicPermutativeCategories.GradedPermCat

noncomputable section

universe u

namespace StableAdams.ArithmeticFractureSquare.ModP.Et

/-! ### Graded images -/

theorem imageRS_comp {m n k : ℕ} (d : FinPt.of m ⟶ FinPt.of n) (e : FinPt.of n ⟶ FinPt.of k) (I : Vec m)
    (U : RS m) : imageRS (d ≫ e) I U = imageRS e (MonoidGamma.push d I) (imageRS d I U) :=
  RigidSubset.image_comp (d := d.toFun) e.toFun e.map_zero ⟨I.1, I.2⟩ U

theorem imageRS_id {n : ℕ} (I : Vec n) (U : RS n) : imageRS (𝟙 (FinPt.of n)) I U = U :=
  RigidSubset.ext (rigidImage_id U.base_mem)

/-! ### Transport of sections -/

section Transport

variable (A : RigSObj.{u}) {n : ℕ}

theorem secObj_congr {J J' : Vec n} (hJ : J = J') {S S' : RS n} (hS : S = S') :
    (A.X.sec n J).obj S = (A.X.sec n J').obj S' := by
  subst hJ hS; rfl

/-- Transport of sections along equal grades and supports. -/
def secT {J J' : Vec n} (hJ : J = J') {S S' : RS n} (hS : S = S') :
    (A.X.sec n J).obj S ⟶ (A.X.sec n J').obj S' :=
  eqToHom (secObj_congr A hJ hS)

theorem secT_emb {J J' : Vec n} (hJ : J = J') {S S' : RS n} (hS : S = S') :
    secT A hJ hS ≫ A.X.emb n J' S' = A.X.emb n J S ≫ eqToHom (congrArg (A.G.fiber n) hJ) := by
  subst hJ hS; simp [secT]

theorem fiber_eqToHom_val (G : GradedGamma.{u}) {J J' : Vec n} (h : J = J') (K : SimplexCategoryᵒᵖ)
    (x : (G.fiber n J).obj K) : ((eqToHom (congrArg (G.fiber n) h)).app K x).1 = x.1 := by
  subst h; rfl

variable {m k : ℕ} (d : FinPt.of m ⟶ FinPt.of n) (e : FinPt.of n ⟶ FinPt.of k) (I : Vec m) (U : RS m)

/-- **The lifts compose**, up to the transport along `(d ≫ e)_* I = e_* d_* I` and `(d ≫ e)_I U = e d_I U`. -/
theorem lift_comp_T :
    A.X.lift d I U ≫ A.X.lift e (MonoidGamma.push d I) (imageRS d I U) =
      A.X.lift (d ≫ e) I U ≫ secT A (MonoidGamma.push_comp d e I) (imageRS_comp d e I U) := by
  have key : A.G.fiberAct d I ≫ A.G.fiberAct e (MonoidGamma.push d I) =
      A.G.fiberAct (d ≫ e) I ≫ eqToHom (congrArg (A.G.fiber k) (MonoidGamma.push_comp d e I)) :=
    NatTrans.ext (funext fun K => ConcreteCategory.hom_ext _ _ fun x => Subtype.ext (by
      change A.G.E.act e K (A.G.E.act d K x.1) =
        ((eqToHom (congrArg (A.G.fiber k) (MonoidGamma.push_comp d e I))).app K
          ((A.G.fiberAct (d ≫ e) I).app K x)).1
      rw [fiber_eqToHom_val _ (MonoidGamma.push_comp d e I)]
      exact (A.G.E.act_comp d e K x.1).symm))
  rw [← cancel_mono (A.X.emb _ _ _), Category.assoc, A.X.lift_emb, ← Category.assoc, A.X.lift_emb,
    Category.assoc, key, Category.assoc, secT_emb, ← Category.assoc (A.X.lift (d ≫ e) I U), A.X.lift_emb,
    Category.assoc]

/-- **The lifts of identities are transports.** -/
theorem lift_id_T (I : Vec n) (U : RS n) :
    A.X.lift (𝟙 (FinPt.of n)) I U = secT A (MonoidGamma.push_id I).symm (imageRS_id I U).symm := by
  have key : A.G.fiberAct (𝟙 (FinPt.of n)) I =
      eqToHom (congrArg (A.G.fiber n) (MonoidGamma.push_id I).symm) :=
    NatTrans.ext (funext fun K => ConcreteCategory.hom_ext _ _ fun x => Subtype.ext (by
      change A.G.E.act (𝟙 _) K x.1 = ((eqToHom (congrArg (A.G.fiber n) (MonoidGamma.push_id I).symm)).app K x).1
      rw [fiber_eqToHom_val _ (MonoidGamma.push_id I).symm]
      exact A.G.E.act_id K x.1))
  rw [← cancel_mono (A.X.emb _ _ _), A.X.lift_emb, secT_emb, key]

end Transport

/-! ### Transport of straightened lifts -/

section HatT

variable {A B D : RigSObj.{u}} (f₀ : A ⟶ B) (g₀ : D ⟶ B)

theorem hatObj_congr {n : ℕ} {J J' : Vec n} (hJ : J = J') {S S' : RS n} (hS : S = S') :
    (hat (secNat f₀ n J) (secNat g₀ n J)).obj S = (hat (secNat f₀ n J') (secNat g₀ n J')).obj S' := by
  subst hJ hS; rfl

theorem nhatObj_congr {n : ℕ} {J J' : Vec n} (hJ : J = J') {S S' : RS n} (hS : S = S') :
    (nhat f₀ g₀ n J).obj S = (nhat f₀ g₀ n J').obj S' := by
  subst hJ hS; rfl

theorem hatLift_secT {C : Type*} [Category C] {X Y₀ X₁ : C ⥤ SSet.{u}} (f : X ⟶ Y₀) (g : X₁ ⟶ Y₀) {c : C}
    {n : ℕ} {J J' : Vec n} (hJ : J = J') {S S' : RS n} (hS : S = S')
    (x : X.obj c ⟶ (A.X.sec n J).obj S) (y : Y₀.obj c ⟶ (B.X.sec n J).obj S)
    (z : X₁.obj c ⟶ (D.X.sec n J).obj S)
    (x' : X.obj c ⟶ (A.X.sec n J').obj S') (y' : Y₀.obj c ⟶ (B.X.sec n J').obj S')
    (z' : X₁.obj c ⟶ (D.X.sec n J').obj S')
    (hx : x' = x ≫ secT A hJ hS) (hy : y' = y ≫ secT B hJ hS) (hz : z' = z ≫ secT D hJ hS)
    (sqf : x ≫ (secNat f₀ n J).app S = f.app c ≫ y) (sqg : z ≫ (secNat g₀ n J).app S = g.app c ≫ y)
    (sqf' : x' ≫ (secNat f₀ n J').app S' = f.app c ≫ y') (sqg' : z' ≫ (secNat g₀ n J').app S' = g.app c ≫ y') :
    hatLift f (secNat f₀ n J') x' y' sqf' g (secNat g₀ n J') z' sqg' =
      hatLift f (secNat f₀ n J) x y sqf g (secNat g₀ n J) z sqg ≫ eqToHom (hatObj_congr f₀ g₀ hJ hS) := by
  subst hx hy hz
  subst hJ hS
  simp only [secT, eqToHom_refl, Category.comp_id]

variable {m n k : ℕ} (d : FinPt.of m ⟶ FinPt.of n) (e : FinPt.of n ⟶ FinPt.of k) (I : Vec m) (U : RS m)

/-- **The straightened Γ-lifts compose.** -/
theorem hatLiftRig_comp :
    hatLiftRig f₀ g₀ d I U ≫ hatLiftRig f₀ g₀ e (MonoidGamma.push d I) (imageRS d I U) =
      hatLiftRig f₀ g₀ (d ≫ e) I U ≫
        eqToHom (hatObj_congr f₀ g₀ (MonoidGamma.push_comp d e I) (imageRS_comp d e I U)) := by
  refine (hatLift_comp ..).trans ?_
  exact hatLift_secT f₀ g₀ _ _ _ _ _ _ _ _ _ _ (lift_comp_T A d e I U) (lift_comp_T B d e I U)
    (lift_comp_T D d e I U) _ _ _ _

/-- **The straightened Γ-lifts of identities are transports.** -/
theorem hatLiftRig_id (I : Vec n) (U : RS n) :
    hatLiftRig f₀ g₀ (𝟙 (FinPt.of n)) I U =
      eqToHom (hatObj_congr f₀ g₀ (MonoidGamma.push_id I).symm (imageRS_id I U).symm) := by
  refine (hatLift_secT f₀ g₀ (secNat f₀ n I) (secNat g₀ n I) (MonoidGamma.push_id I).symm (imageRS_id I U).symm
    (𝟙 _) (𝟙 _) (𝟙 _) (A.X.lift (𝟙 _) I U) (B.X.lift (𝟙 _) I U) (D.X.lift (𝟙 _) I U)
    (by rw [lift_id_T, Category.id_comp]) (by rw [lift_id_T, Category.id_comp])
    (by rw [lift_id_T, Category.id_comp]) (by simp) (by simp) _ _).trans ?_
  rw [hatLift_id, Category.id_comp]

/-! ### The normalized lifts -/

theorem collapseMap_eqToHom {P : SSet.{u}} {c : Prop} {J J' : Vec k} (hJ : J = J') {S S' : RS k} (hS : S = S')
    (f : P ⟶ (hat (secNat f₀ k J) (secNat g₀ k J)).obj S) (h : c → J = zv (FinPt.of k))
    (h' : c → J' = zv (FinPt.of k)) :
    StableAdams.AlgebraicPermutativeCategories.FullDomain.collapseMap h' (f ≫ eqToHom (hatObj_congr f₀ g₀ hJ hS)) =
      StableAdams.AlgebraicPermutativeCategories.FullDomain.collapseMap h f ≫ eqToHom (nhatObj_congr f₀ g₀ hJ hS) := by
  subst hJ hS
  rw [eqToHom_refl, Category.comp_id]
  exact (Category.comp_id _).symm

theorem collapseMap_id {c : Prop} (h : c → c) (X : SSet.{u}) :
    StableAdams.AlgebraicPermutativeCategories.FullDomain.collapseMap h (𝟙 X) = 𝟙 _ :=
  NatTrans.ext (funext fun _ => ConcreteCategory.hom_ext _ _ fun q => by
    induction q using Quot.ind with | mk x => rfl)

/-- **The normalized Γ-lifts compose.** -/
theorem nLift_comp :
    nLift f₀ g₀ d I U ≫ nLift f₀ g₀ e (MonoidGamma.push d I) (imageRS d I U) =
      nLift f₀ g₀ (d ≫ e) I U ≫
        eqToHom (nhatObj_congr f₀ g₀ (MonoidGamma.push_comp d e I) (imageRS_comp d e I U)) := by
  refine (StableAdams.AlgebraicPermutativeCategories.FullDomain.collapseMap_comp _ _ _ _).trans ?_
  rw [hatLiftRig_comp]
  exact collapseMap_eqToHom f₀ g₀ (MonoidGamma.push_comp d e I) (imageRS_comp d e I U) _ _ _

/-- **The normalized Γ-lifts of identities are transports.** -/
theorem nLift_id (I : Vec n) (U : RS n) :
    nLift f₀ g₀ (𝟙 (FinPt.of n)) I U =
      eqToHom (nhatObj_congr f₀ g₀ (MonoidGamma.push_id I).symm (imageRS_id I U).symm) := by
  unfold nLift
  rw [hatLiftRig_id]
  have h := collapseMap_eqToHom f₀ g₀ (MonoidGamma.push_id I).symm (imageRS_id I U).symm
    (𝟙 ((hat (secNat f₀ n I) (secNat g₀ n I)).obj U)) (fun h => h)
    (fun h => (congrArg (MonoidGamma.push (𝟙 (FinPt.of n))) h).trans (push_zv _))
  rw [Category.id_comp] at h
  rw [h, collapseMap_id]
  exact Category.id_comp _

theorem embF_eqToHom {k : ℕ} (F : Vec k → RS k ⥤ SSet.{u}) {J J' : Vec k} (hJ : J = J') {S S' : RS k}
    (hS : S = S') (e₁ : (F J).obj S = (F J').obj S') (e₂ : (F J).obj (fullRS k) = (F J').obj (fullRS k)) :
    eqToHom e₁ ≫ embF (F J') S' = embF (F J) S ≫ eqToHom e₂ := by
  subst hJ hS
  simp

theorem embF_full {k : ℕ} (F : RS k ⥤ SSet.{u}) : embF F (fullRS k) = 𝟙 _ := by
  have : (incl (le_fullRS k (fullRS k)) : fullRS k ⟶ fullRS k) = 𝟙 _ := RigidSubset.hom_ext rfl
  rw [embF, this, F.map_id]

/-- **The normalized full-support action composes.** -/
theorem nFiberAct_comp :
    nFiberAct f₀ g₀ d I ≫ nFiberAct f₀ g₀ e (MonoidGamma.push d I) =
      nFiberAct f₀ g₀ (d ≫ e) I ≫
        eqToHom (nhatObj_congr f₀ g₀ (MonoidGamma.push_comp d e I) (rfl : fullRS k = fullRS k)) := by
  rw [nFiberAct, Category.assoc, ← nLift_emb, ← Category.assoc, nLift_comp, Category.assoc, nFiberAct,
    Category.assoc]
  congr 1
  exact embF_eqToHom (nhat f₀ g₀ k) (MonoidGamma.push_comp d e I) (imageRS_comp d e I (fullRS m)) _ _

/-- **The normalized full-support action of an identity is a transport.** -/
theorem nFiberAct_id (I : Vec n) :
    nFiberAct f₀ g₀ (𝟙 (FinPt.of n)) I =
      eqToHom (nhatObj_congr f₀ g₀ (MonoidGamma.push_id I).symm (rfl : fullRS n = fullRS n)) := by
  unfold nFiberAct
  rw [nLift_id, embF_eqToHom (nhat f₀ g₀ n) (MonoidGamma.push_id I).symm
    (imageRS_id I (fullRS n)).symm, embF_full, Category.id_comp]

end HatT

end StableAdams.ArithmeticFractureSquare.ModP.Et
