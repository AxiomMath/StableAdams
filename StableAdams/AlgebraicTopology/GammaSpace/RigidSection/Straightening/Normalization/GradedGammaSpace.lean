module

public import StableAdams.AlgebraicTopology.GammaSpace.RigidSection.Straightening.Normalization.GammaLiftComposition
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The normalized straightened sections as a graded Γ-space with rigid sections

For a cospan `A →f₀ B ←g₀ D` in `RigSObj` the normalized straightened sections `nhat n J` assemble to an
actual object of `RigSObj`:

* `nhTotObj n`: the graded disjoint union `Σ J, (nhat n J)(𝐧)` of the full-support values, over **all** grades
  (including zero);
* `nhTotAct d`: the actual Γ action `⟨J, x⟩ ↦ ⟨d_* J, nFiberAct d J x⟩`, a functor by `nFiberAct_comp`, `nFiberAct_id`
  (`nhTotAct_comp`, `nhTotAct_id`);
* `nhTotPt`: the base point at grade zero, built from the base points of `A` and `D` (which agree in `B`); every
  simplex of grade zero is the base point (`nhTot_eq_of_zero`, the zero grade being collapsed);
* `nGamma`: the reduced functor `FinPt ⥤ PtSSet` (reduced because `ℕ⁰` is a point and grade zero is collapsed);
* **`nGraded`**: the graded Γ-space, grade `⟨J, x⟩ ↦ J`;
* `toFib n J`: the isomorphism of `nhat n J (𝐧)` with the grade fibre;
* **`nRigS`**: the rigid sections `S ↦ nhat n J S`, with embeddings `embF ≫ toFib` (monic, compatible with inclusions,
  an isomorphism at full support), lifts `nLift`, and the lift, raising and lowering laws;
* **`nObj`**: the bundled object of `RigSObj`.
-/

open CategoryTheory Limits Simplicial StableAdams.GammaSpaceHomotopyTheory StableAdams.ConnectiveComplexKTheory.GammaSpaceRigidSections StableAdams.SectionedFibrationClassification StableAdams.SectionedFibrationClassification.RigidSubset
open StableAdams.ArithmeticFractureSquare.ModP.Et.Straighten StableAdams.AlgebraicPermutativeCategories.GradedPermCat

noncomputable section

universe u

namespace StableAdams.ArithmeticFractureSquare.ModP.Et

/-! ### Base points of rigid sections -/

theorem push_zeroHom (X Y : StableAdams.GammaSpaceHomotopyTheory.FinPt) (a : MonoidGamma.Vec ℕ X) : MonoidGamma.push (FinPt.zeroHom X Y) a = zv Y := by
  apply Subtype.ext
  funext s
  by_cases hs : s = 0
  · simp [MonoidGamma.push, hs, zv]
  · rw [MonoidGamma.push_apply_ne _ _ hs]
    simp [FinPt.zeroHom, zv, Ne.symm hs]

theorem grade_point (G : GradedGamma.{u}) (n : ℕ) (K : SimplexCategoryᵒᵖ) :
    G.grade n K ((G.E.obj.obj (FinPt.of n)).obj K).point = zv (FinPt.of n) := by
  have h := G.grade_act (FinPt.zeroHom (FinPt.of n) (FinPt.of n)) K ((G.E.obj.obj (FinPt.of n)).obj K).point
  rw [GammaSpace.act_zeroHom] at h
  exact h.trans (push_zeroHom _ _ _)

/-- The base point of the zero-grade fibre. -/
def ptMap (G : GradedGamma.{u}) (n : ℕ) : Δ[0] ⟶ G.fiber n (zv (FinPt.of n)) where
  app K := TypeCat.ofHom fun _ => ⟨((G.E.obj.obj (FinPt.of n)).obj K).point, grade_point G n K⟩
  naturality K L θ := ConcreteCategory.hom_ext _ _ fun _ =>
    Subtype.ext (((G.E.obj.obj (FinPt.of n)).map θ).map_point).symm

theorem ptMap_fiberMap {G G' : GradedGamma.{u}} (φ : GradedHom G G') (n : ℕ) :
    ptMap G n ≫ φ.fiberMap n _ = ptMap G' n :=
  NatTrans.ext (funext fun K => ConcreteCategory.hom_ext _ _ fun _ =>
    Subtype.ext ((φ.f.hom.app (FinPt.of n)).app K).map_point)

/-- The base point of the zero-grade full-support sections. -/
def secPt (X : RigSObj.{u}) (n : ℕ) : Δ[0] ⟶ (X.X.sec n (zv (FinPt.of n))).obj (fullRS n) :=
  ptMap X.G n ≫ (X.X.fullIso n _).inv

theorem secPt_emb (X : RigSObj.{u}) (n : ℕ) : secPt X n ≫ X.X.emb n _ (fullRS n) = ptMap X.G n := by
  simp [secPt, RigS.fullIso]

theorem secPt_map {X Y : RigSObj.{u}} (h : X ⟶ Y) (n : ℕ) :
    secPt X n ≫ (secNat h n _).app (fullRS n) = secPt Y n := by
  rw [← cancel_mono (Y.X.emb n _ (fullRS n)), Category.assoc, secNat_app, (show RigSHom _ _ from h).φ_emb,
    ← Category.assoc, secPt_emb, secPt_emb, ptMap_fiberMap]

/-! ### The base point of the straightened sections -/

variable {A B D : RigSObj.{u}} (f₀ : A ⟶ B) (g₀ : D ⟶ B)

/-- A vertex of the zero-grade straightened sections, from the base points of `A` and `D`. -/
def hatPt (n : ℕ) : Δ[0] ⟶ (hat (secNat f₀ n (zv (FinPt.of n))) (secNat g₀ n (zv (FinPt.of n)))).obj (fullRS n) :=
  pullback.lift (secPt A n ≫ (iM (secNat f₀ n _)).app _) (secPt D n)
      (by rw [Category.assoc, ← NatTrans.comp_app, iM_qM, secPt_map, secPt_map]) ≫
    (pullbackObjIso (qM (secNat f₀ n _)) (secNat g₀ n _) (fullRS n)).inv

/-- The unique simplex of `Δ[0]`. -/
def nhPtS (K : SimplexCategoryᵒᵖ) : (Δ[0] : SSet.{u}).obj K :=
  SSet.stdSimplex.objEquiv.symm (SimplexCategory.Hom.mk (OrderHom.const _ 0))

/-! ### The graded disjoint union -/

/-- **The graded disjoint union** `Σ J, nhat n J (𝐧)`. -/
def nhTotObj (n : ℕ) : SSet.{u} where
  obj K := Σ J : Vec n, ((nhat f₀ g₀ n J).obj (fullRS n)).obj K
  map θ := TypeCat.ofHom fun x => ⟨x.1, ((nhat f₀ g₀ n x.1).obj (fullRS n)).map θ x.2⟩
  map_id K := ConcreteCategory.hom_ext _ _ fun x => by
    obtain ⟨J, y⟩ := x
    exact congrArg (Sigma.mk J) (Functor.map_id_apply ((nhat f₀ g₀ n J).obj (fullRS n)) K y)
  map_comp f g := ConcreteCategory.hom_ext _ _ fun x => by
    obtain ⟨J, y⟩ := x
    exact congrArg (Sigma.mk J) (Functor.map_comp_apply ((nhat f₀ g₀ n J).obj (fullRS n)) f g y)

theorem nhTot_eq_of_zero {n : ℕ} {K : SimplexCategoryᵒᵖ} (x y : (nhTotObj f₀ g₀ n).obj K)
    (hx : x.1 = zv (FinPt.of n)) (hy : y.1 = zv (FinPt.of n)) : x = y := by
  obtain ⟨J, a⟩ := x
  obtain ⟨J', b⟩ := y
  change J = _ at hx
  change J' = _ at hy
  subst hx hy
  exact Sigma.ext rfl (heq_of_eq ((StableAdams.AlgebraicPermutativeCategories.FullDomain.collapse_subsingleton rfl _ K).elim a b))

theorem sigma_eqToHom {n : ℕ} {J J' : Vec n} (h : J = J') (K : SimplexCategoryᵒᵖ)
    (y : ((nhat f₀ g₀ n J).obj (fullRS n)).obj K) :
    (⟨J', (eqToHom (nhatObj_congr f₀ g₀ h (rfl : fullRS n = fullRS n))).app K y⟩ : (nhTotObj f₀ g₀ n).obj K) =
      ⟨J, y⟩ := by
  subst h; rfl

/-- **The Γ action** on the graded disjoint union. -/
def nhTotAct {m n : ℕ} (d : FinPt.of m ⟶ FinPt.of n) : nhTotObj f₀ g₀ m ⟶ nhTotObj f₀ g₀ n where
  app K := TypeCat.ofHom fun x => ⟨MonoidGamma.push d x.1, (nFiberAct f₀ g₀ d x.1).app K x.2⟩
  naturality K L θ := ConcreteCategory.hom_ext _ _ fun x => by
    obtain ⟨J, y⟩ := x
    exact congrArg (Sigma.mk (MonoidGamma.push d J)) (NatTrans.naturality_apply (nFiberAct f₀ g₀ d J) θ y)

theorem nhTotAct_comp {m n k : ℕ} (d : FinPt.of m ⟶ FinPt.of n) (e : FinPt.of n ⟶ FinPt.of k) :
    nhTotAct f₀ g₀ (d ≫ e) = nhTotAct f₀ g₀ d ≫ nhTotAct f₀ g₀ e :=
  NatTrans.ext (funext fun K => ConcreteCategory.hom_ext _ _ fun x => by
    obtain ⟨J, y⟩ := x
    have h := congrArg (fun φ => φ.app K y) (nFiberAct_comp f₀ g₀ d e J)
    change (⟨MonoidGamma.push (d ≫ e) J, (nFiberAct f₀ g₀ (d ≫ e) J).app K y⟩ : (nhTotObj f₀ g₀ k).obj K) =
      ⟨MonoidGamma.push e (MonoidGamma.push d J), (nFiberAct f₀ g₀ d J ≫ nFiberAct f₀ g₀ e _).app K y⟩
    rw [show (nFiberAct f₀ g₀ d J ≫ nFiberAct f₀ g₀ e _).app K y = _ from h]
    exact (sigma_eqToHom f₀ g₀ (MonoidGamma.push_comp d e J) K _).symm)

theorem nhTotAct_id (n : ℕ) : nhTotAct f₀ g₀ (𝟙 (FinPt.of n)) = 𝟙 _ :=
  NatTrans.ext (funext fun K => ConcreteCategory.hom_ext _ _ fun x => by
    obtain ⟨J, y⟩ := x
    change (⟨MonoidGamma.push (𝟙 _) J, (nFiberAct f₀ g₀ (𝟙 _) J).app K y⟩ : (nhTotObj f₀ g₀ n).obj K) = ⟨J, y⟩
    rw [nFiberAct_id]
    exact sigma_eqToHom f₀ g₀ (MonoidGamma.push_id J).symm K y)

/-! ### The pointed Γ-space -/

/-- The base point: the class of the straightened base vertex at grade zero. -/
def nhTotPt (n : ℕ) (K : SimplexCategoryᵒᵖ) : (nhTotObj f₀ g₀ n).obj K :=
  ⟨zv (FinPt.of n), Quot.mk _ ((hatPt f₀ g₀ n).app K (nhPtS K))⟩

/-- The pointed value at `𝐧`. -/
def nhTotPtObj (n : ℕ) : PtSSet.{u} where
  obj K := ⟨(nhTotObj f₀ g₀ n).obj K, nhTotPt f₀ g₀ n K⟩
  map θ := ⟨fun x => (nhTotObj f₀ g₀ n).map θ x, nhTot_eq_of_zero f₀ g₀ _ _ rfl rfl⟩
  map_id K := Pointed.Hom.ext (funext fun x => Functor.map_id_apply (nhTotObj f₀ g₀ n) K x)
  map_comp f g := Pointed.Hom.ext (funext fun x => Functor.map_comp_apply (nhTotObj f₀ g₀ n) f g x)

/-- **The normalized straightened Γ-space**, as a functor `FinPt ⥤ PtSSet`. -/
def nhTotF : StableAdams.GammaSpaceHomotopyTheory.FinPt ⥤ PtSSet.{u} where
  obj X := nhTotPtObj f₀ g₀ X.n
  map {X Y} d :=
    { app := fun K => ⟨fun x => (nhTotAct f₀ g₀ (m := X.n) (n := Y.n) d).app K x,
        nhTot_eq_of_zero f₀ g₀ _ _ (push_zv d) rfl⟩
      naturality := fun K L θ => Pointed.Hom.ext (funext fun x =>
        NatTrans.naturality_apply (nhTotAct f₀ g₀ (m := X.n) (n := Y.n) d) θ x) }
  map_id X := NatTrans.ext (funext fun K => Pointed.Hom.ext (funext fun x =>
    congrArg (fun φ => φ.app K x) (nhTotAct_id f₀ g₀ X.n)))
  map_comp {X Y Z} d e := NatTrans.ext (funext fun K => Pointed.Hom.ext (funext fun x =>
    congrArg (fun φ => φ.app K x) (nhTotAct_comp f₀ g₀ (m := X.n) (n := Y.n) (k := Z.n) d e)))

theorem vec_zero_eq (J : Vec 0) : J = zv (FinPt.of 0) :=
  Subtype.ext (funext fun s => by
    have : s = 0 := Subsingleton.elim _ _
    subst this
    exact J.2)

theorem totF_reduced : IsReduced (nhTotF f₀ g₀) := fun K =>
  ⟨fun x y => nhTot_eq_of_zero f₀ g₀ (n := 0) x y (vec_zero_eq _) (vec_zero_eq _)⟩

/-- The normalized straightened Γ-space. -/
def nGamma : GammaSpace.{u} := ⟨nhTotF f₀ g₀, totF_reduced f₀ g₀⟩

/-- **The normalized straightened graded Γ-space.** -/
def nGraded : GradedGamma.{u} where
  E := nGamma f₀ g₀
  grade _ _ x := x.1
  grade_map _ _ _ _ _ := rfl
  grade_act _ _ _ := rfl

theorem nGraded_act {m n : ℕ} (d : FinPt.of m ⟶ FinPt.of n) (K : SimplexCategoryᵒᵖ)
    (x : ((nGraded f₀ g₀).E.obj.obj (FinPt.of m)).obj K) :
    (nGraded f₀ g₀).E.act d K x = (nhTotAct f₀ g₀ d).app K x := rfl

/-! ### Rigid sections -/

/-- The identification of the full-support value with the grade fibre. -/
def toFib (n : ℕ) (J : Vec n) : (nhat f₀ g₀ n J).obj (fullRS n) ⟶ (nGraded f₀ g₀).fiber n J where
  app K := TypeCat.ofHom fun y => ⟨⟨J, y⟩, rfl⟩
  naturality _ _ _ := rfl

instance isIso_toFib (n : ℕ) (J : Vec n) : IsIso (toFib f₀ g₀ n J) := by
  rw [NatTrans.isIso_iff_isIso_app]
  intro K
  rw [isIso_iff_bijective]
  constructor
  · intro a b h
    have h1 := congrArg Subtype.val h
    exact eq_of_heq (Sigma.mk.inj h1).2
  · rintro ⟨⟨J', y⟩, h⟩
    change J' = J at h
    subst h
    exact ⟨y, rfl⟩

theorem toFib_act {m n : ℕ} (d : FinPt.of m ⟶ FinPt.of n) (I : Vec m) :
    nFiberAct f₀ g₀ d I ≫ toFib f₀ g₀ n _ = toFib f₀ g₀ m I ≫ (nGraded f₀ g₀).fiberAct d I :=
  NatTrans.ext (funext fun _ => ConcreteCategory.hom_ext _ _ fun _ => rfl)

/-- **The rigid sections of the normalized straightened Γ-space.** -/
def nRigS : RigS (nGraded f₀ g₀) where
  sec n J := nhat f₀ g₀ n J
  emb n J S := embF (nhat f₀ g₀ n J) S ≫ toFib f₀ g₀ n J
  mono_emb _ _ _ := mono_comp _ _
  emb_incl n J S T h := by rw [← Category.assoc, embF_incl]
  full n J := by
    have := isIso_embF_full (nhat f₀ g₀ n J)
    infer_instance
  lift d I U := nLift f₀ g₀ d I U
  lift_emb d I U := by
    rw [← Category.assoc, nLift_emb, Category.assoc, toFib_act, Category.assoc]
  lift_raise d I _ _ h := nLift_raise f₀ g₀ d I h
  lift_lower d I _ _ h := nLift_lower f₀ g₀ d I h

/-- **The normalized straightened object of `RigSObj`.** -/
def nObj : RigSObj.{u} := ⟨nGraded f₀ g₀, nRigS f₀ g₀⟩

theorem nObj_sec (n : ℕ) (J : Vec n) : (nObj f₀ g₀).X.sec n J = nhat f₀ g₀ n J := rfl

theorem nObj_lift {m n : ℕ} (d : FinPt.of m ⟶ FinPt.of n) (I : Vec m) (U : RS m) :
    (nObj f₀ g₀).X.lift d I U = nLift f₀ g₀ d I U := rfl

end StableAdams.ArithmeticFractureSquare.ModP.Et
