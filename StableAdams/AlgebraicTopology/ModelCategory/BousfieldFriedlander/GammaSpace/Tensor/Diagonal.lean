module

public import StableAdams.AlgebraicTopology.ModelCategory.BousfieldFriedlander.GammaSpace.Tensor.Basic
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.Linter.Style
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The common-parameter diagonal and the projection of `X ∧ K₊`

Record `bf-gamma-simplicial-enrichment-lifting` (proof: "evaluation, identities and composition are
pointwise; the usual common-parameter diagonal defines composition").

For a pointed simplicial set `X` and a simplicial set `K`:
* `εPt X K : X ∧ K₊ → X`, `[x, k] ↦ x` (the projection; the counit of the tensor);
* `δPt X K : X ∧ K₊ → (X ∧ K₊) ∧ K₊`, `[x, k] ↦ [[x, k], k]` (the diagonal in the parameter).
They are natural in `X` and `K`, `δ` is coassociative and `ε` is a two-sided counit. The same maps
on reduced Γ-diagrams are `tensEps A K : A ⊗ K → A` and `tensDelta A K : A ⊗ K → (A ⊗ K) ⊗ K`.
-/

open CategoryTheory Limits StableAdams.GammaSpaceHomotopyTheory Opposite Simplicial

set_option backward.isDefEq.respectTransparency false

universe u

namespace StableAdams.SectionedFibrationClassification.BFGamma

open PtSSet PointedSimplicialSetModel.PointedModel

section Pt

variable (X : PtSSet.{u}) (K : SSet.{u})

/-- `[x, k] ↦ x`. -/
def εPt : smash X (plus.obj K) ⟶ X where
  app k := PointedSmash.lift (fun a o => Option.elim o (X.obj k).point (fun _ => a))
    (fun o => by cases o <;> rfl) (fun _ => rfl)
  naturality k l θ := PointedSmash.hom_ext fun a o => by
    cases o with
    | none => exact ((X.map θ).map_point).symm
    | some x => rfl

/-- `[x, k] ↦ [[x, k], k]`. -/
def δPt : smash X (plus.obj K) ⟶ smash (smash X (plus.obj K)) (plus.obj K) where
  app k := PointedSmash.lift
    (fun a o => Option.elim o ((smash (smash X (plus.obj K)) (plus.obj K)).obj k).point
      (fun x => PointedSmash.mk (PointedSmash.mk a (some x)) (some x)))
    (fun o => by
      cases o with
      | none => rfl
      | some x =>
        show PointedSmash.mk (X := (smash X (plus.obj K)).obj k) (Y := (plus.obj K).obj k)
          (PointedSmash.mk (X := X.obj k) (Y := (plus.obj K).obj k) (X.obj k).point (some x))
          (some x) = _
        rw [PointedSmash.mk_point_left, PointedSmash.mk_point_left])
    (fun _ => rfl)
  naturality k l θ := PointedSmash.hom_ext fun a o => by
    cases o with
    | none => exact (((smash (smash X (plus.obj K)) (plus.obj K)).map θ).map_point).symm
    | some x => rfl

variable {X K}

@[simp] lemma εPt_mk_some {k : SimplexCategoryᵒᵖ} (a : X.obj k) (x : K.obj k) :
    ((εPt X K).app k).toFun (PointedSmash.mk a (some x)) = a := rfl

@[simp] lemma δPt_mk_some {k : SimplexCategoryᵒᵖ} (a : X.obj k) (x : K.obj k) :
    ((δPt X K).app k).toFun (PointedSmash.mk a (some x)) =
      PointedSmash.mk (PointedSmash.mk a (some x)) (some x) := rfl

lemma ext_smash_plus {Z : PtSSet.{u}} {f g : smash X (plus.obj K) ⟶ Z}
    (h : ∀ (k : SimplexCategoryᵒᵖ) (a : X.obj k) (x : K.obj k),
      (f.app k).toFun (PointedSmash.mk a (some x)) = (g.app k).toFun (PointedSmash.mk a (some x))) :
    f = g :=
  NatTrans.ext (funext fun k => PointedSmash.hom_ext fun a o => by
    cases o with
    | none =>
      change (f.app k).toFun (PointedSmash.mk a (plus.obj K |>.obj k).point) =
        (g.app k).toFun (PointedSmash.mk a (plus.obj K |>.obj k).point)
      rw [PointedSmash.mk_point_right, (f.app k).map_point, (g.app k).map_point]
    | some x => exact h k a x)

lemma δPt_εPt : δPt X K ≫ εPt (smash X (plus.obj K)) K = 𝟙 _ :=
  ext_smash_plus fun _ _ _ => rfl

lemma δPt_smashMap_εPt : δPt X K ≫ smashMap (εPt X K) (𝟙 _) = 𝟙 _ :=
  ext_smash_plus fun _ _ _ => rfl

lemma δPt_coassoc :
    δPt X K ≫ smashMap (δPt X K) (𝟙 _) = δPt X K ≫ δPt (smash X (plus.obj K)) K :=
  ext_smash_plus fun _ _ _ => rfl

lemma δPt_natX {X' : PtSSet.{u}} (f : X ⟶ X') :
    smashMap f (𝟙 _) ≫ δPt X' K = δPt X K ≫ smashMap (smashMap f (𝟙 _)) (𝟙 _) :=
  ext_smash_plus fun _ _ _ => rfl

lemma δPt_natK {L : SSet.{u}} (j : K ⟶ L) :
    smashMap (𝟙 X) (plus.map j) ≫ δPt X L =
      δPt X K ≫ smashMap (smashMap (𝟙 X) (plus.map j)) (plus.map j) :=
  ext_smash_plus fun _ _ _ => rfl

lemma εPt_natX {X' : PtSSet.{u}} (f : X ⟶ X') :
    smashMap f (𝟙 _) ≫ εPt X' K = εPt X K ≫ f :=
  ext_smash_plus fun _ _ _ => rfl

lemma εPt_natK {L : SSet.{u}} (j : K ⟶ L) :
    smashMap (𝟙 X) (plus.map j) ≫ εPt X L = εPt X K :=
  ext_smash_plus fun _ _ _ => rfl

end Pt

/-! ### On reduced Γ-diagrams -/

section Gamma

variable (A : GammaSpace.{u}) (K : SSet.{u})

/-- The projection `A ⊗ K → A`. -/
def tensEps : tensObj A K ⟶ A :=
  ObjectProperty.homMk
    { app := fun S => εPt (A.obj.obj S) K
      naturality := fun _ _ g => εPt_natX (A.obj.map g) }

/-- The diagonal `A ⊗ K → (A ⊗ K) ⊗ K`. -/
def tensDelta : tensObj A K ⟶ tensObj (tensObj A K) K :=
  ObjectProperty.homMk
    { app := fun S => δPt (A.obj.obj S) K
      naturality := fun _ _ g => δPt_natX (A.obj.map g) }

@[simp] lemma tensEps_app (S : FinPt) : (tensEps A K).hom.app S = εPt (A.obj.obj S) K := rfl
@[simp] lemma tensDelta_app (S : FinPt) : (tensDelta A K).hom.app S = δPt (A.obj.obj S) K := rfl

variable {A K}

lemma gamma_hom_ext {B C : GammaSpace.{u}} {f g : B ⟶ C} (h : ∀ S, f.hom.app S = g.hom.app S) :
    f = g :=
  ObjectProperty.hom_ext _ (NatTrans.ext (funext h))

lemma tensDelta_tensEps : tensDelta A K ≫ tensEps (tensObj A K) K = 𝟙 _ :=
  gamma_hom_ext fun _ => δPt_εPt

lemma tensDelta_tensMapL_tensEps : tensDelta A K ≫ tensMapL (tensEps A K) K = 𝟙 _ :=
  gamma_hom_ext fun _ => δPt_smashMap_εPt

lemma tensDelta_coassoc :
    tensDelta A K ≫ tensMapL (tensDelta A K) K = tensDelta A K ≫ tensDelta (tensObj A K) K :=
  gamma_hom_ext fun _ => δPt_coassoc

lemma tensDelta_natA {A' : GammaSpace.{u}} (f : A ⟶ A') :
    tensMapL f K ≫ tensDelta A' K = tensDelta A K ≫ tensMapL (tensMapL f K) K :=
  gamma_hom_ext fun S => δPt_natX (f.hom.app S)

lemma tensDelta_natK {L : SSet.{u}} (j : K ⟶ L) :
    tensMapR A j ≫ tensDelta A L =
      tensDelta A K ≫ tensMapL (tensMapR A j) K ≫ tensMapR (tensObj A L) j :=
  gamma_hom_ext fun S => by
    change smashMap (𝟙 _) (plus.map j) ≫ δPt _ L =
      δPt _ K ≫ smashMap (smashMap (𝟙 _) (plus.map j)) (𝟙 _) ≫ smashMap (𝟙 _) (plus.map j)
    rw [δPt_natK, smashMap_comp, Category.comp_id, Category.id_comp]

lemma tensEps_natA {A' : GammaSpace.{u}} (f : A ⟶ A') :
    tensMapL f K ≫ tensEps A' K = tensEps A K ≫ f :=
  gamma_hom_ext fun S => εPt_natX (f.hom.app S)

lemma tensEps_natK {L : SSet.{u}} (j : K ⟶ L) :
    tensMapR A j ≫ tensEps A L = tensEps A K :=
  gamma_hom_ext fun _ => εPt_natK j

end Gamma

/-! ### Diagonal composition -/

section Comp

variable {A B C D : GammaSpace.{u}} {K : SSet.{u}}

/-- **Common-parameter composition** `(A ⊗ K → B, B ⊗ K → C) ↦ (A ⊗ K → C)`,
`[a, k] ↦ g[f[a, k], k]`. -/
def diagComp (f : tensObj A K ⟶ B) (g : tensObj B K ⟶ C) : tensObj A K ⟶ C :=
  tensDelta A K ≫ tensMapL f K ≫ g

lemma diagComp_assoc (f : tensObj A K ⟶ B) (g : tensObj B K ⟶ C) (h : tensObj C K ⟶ D) :
    diagComp (diagComp f g) h = diagComp f (diagComp g h) := by
  unfold diagComp
  rw [tensMapL_comp, tensMapL_comp]
  simp only [Category.assoc]
  rw [reassoc_of% (tensDelta_natA f), reassoc_of% tensDelta_coassoc]

lemma diagComp_eps (f : tensObj A K ⟶ B) : diagComp f (tensEps B K) = f := by
  unfold diagComp
  rw [tensEps_natA, ← Category.assoc, tensDelta_tensEps, Category.id_comp]

lemma eps_diagComp (g : tensObj A K ⟶ C) : diagComp (tensEps A K) g = g := by
  unfold diagComp
  rw [← Category.assoc, tensDelta_tensMapL_tensEps, Category.id_comp]

lemma diagComp_natK {L : SSet.{u}} (j : K ⟶ L) (f : tensObj A L ⟶ B) (g : tensObj B L ⟶ C) :
    tensMapR A j ≫ diagComp f g = diagComp (tensMapR A j ≫ f) (tensMapR B j ≫ g) := by
  unfold diagComp
  rw [reassoc_of% tensDelta_natK, reassoc_of% (tensMap_exchange f j), tensMapL_comp,
    Category.assoc]

end Comp

end StableAdams.SectionedFibrationClassification.BFGamma
