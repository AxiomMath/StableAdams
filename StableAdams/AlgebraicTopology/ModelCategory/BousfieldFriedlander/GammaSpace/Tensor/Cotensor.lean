module

public import StableAdams.AlgebraicTopology.ModelCategory.BousfieldFriedlander.GammaSpace.Tensor.Diagonal
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.Linter.Style
import StableAdams.AlgebraicTopology.Spectra.Sequential.OmegaSpectrum.Replacement.Unit
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Cotensors, tensor associativity and unit for reduced Γ-diagrams


* `cotObj B K`, `B^K(S) = Map_*(K₊, B(S))` (the pointed mapping object
  `StableAdams.GammaSpaceHomotopyTheory.PtSSet.mapObj`); bifunctor `cotG : sSetᵒᵖ ⥤ Γ ⥤ Γ`; reduced since mapping into a
  point is a point;
* `cotEquiv : Nat_*(A ⊗ K, B) ≃ Nat_*(A, B^K)` (braiding + currying `curryEquiv`),
  natural in `A`, `K`, `B`;
* `tensAssoc : A ⊗ (K × L) ≅ (A ⊗ K) ⊗ L`, `[a, (k, l)] ↦ [[a, k], l]`, natural in `A`;
* `tensUnit : A ⊗ 𝟙 ≅ A` (the projection `tensEps`), natural in `A`.
-/

open CategoryTheory Limits StableAdams.GammaSpaceHomotopyTheory Opposite Simplicial MonoidalCategory

set_option backward.isDefEq.respectTransparency false

universe u

namespace StableAdams.SectionedFibrationClassification.BFGamma

open PtSSet PointedSimplicialSetModel.PointedModel

/-! ### The braiding of pointed simplicial sets -/

/-- `Y ∧ Z ≅ Z ∧ Y`. -/
def braidPt (Y Z : PtSSet.{u}) : smash Y Z ≅ smash Z Y :=
  NatIso.ofComponents (fun K => PointedSmash.braid (Y.obj K) (Z.obj K))
    (fun _ => PointedSmash.hom_ext fun _ _ => rfl)

lemma braidPt_nat {Y Z Y' Z' : PtSSet.{u}} (f : Y ⟶ Y') (g : Z ⟶ Z') :
    smashMap f g ≫ (braidPt Y' Z').hom = (braidPt Y Z).hom ≫ smashMap g f :=
  NatTrans.ext (funext fun _ => PointedSmash.hom_ext fun _ _ => rfl)

lemma braidPt_inv_nat {Y Z Y' Z' : PtSSet.{u}} (f : Y ⟶ Y') (g : Z ⟶ Z') :
    smashMap g f ≫ (braidPt Y' Z').inv = (braidPt Y Z).inv ≫ smashMap f g :=
  NatTrans.ext (funext fun _ => PointedSmash.hom_ext fun _ _ => rfl)

/-! ### Cotensors -/

lemma isReduced_comp_mapFunctor {B : FinPt ⥤ PtSSet.{u}} (hB : StableAdams.GammaSpaceHomotopyTheory.IsReduced B)
    (Y : PtSSet.{u}) : StableAdams.GammaSpaceHomotopyTheory.IsReduced (B ⋙ mapFunctor Y) := by
  intro m
  refine ⟨fun φ ψ => ?_⟩
  apply MapFam.ext
  funext k α
  apply Pointed.Hom.ext
  funext a
  exact (hB k).elim _ _

/-- **The pointwise cotensor** `B^K(S) = Map_*(K₊, B(S))`. -/
abbrev cotObj (B : GammaSpace.{u}) (K : SSet.{u}) : GammaSpace.{u} :=
  ⟨B.obj ⋙ mapFunctor (plus.obj K), isReduced_comp_mapFunctor B.property _⟩

/-! ### The cotensor adjunction -/

section CotAdj

variable (A : GammaSpace.{u}) (K : SSet.{u}) (X : GammaSpace.{u})

/-- The transpose `Nat_*(A ⊗ K, X) → Nat_*(A, X^K)`. -/
def cotTo (φ : tensObj A K ⟶ X) : A ⟶ cotObj X K :=
  ObjectProperty.homMk
    { app := fun S => curryEquiv ((braidPt (plus.obj K) (A.obj.obj S)).hom ≫ φ.hom.app S)
      naturality := fun S S' g => by
        change A.obj.map g ≫ curryEquiv _ = curryEquiv _ ≫ mapObjMap (X.obj.map g)
        rw [← curry_smashMap_right, ← PtSSet.curry_comp]
        congr 1
        rw [reassoc_of% (braidPt_nat (𝟙 (plus.obj K)) (A.obj.map g)), Category.assoc]
        congr 1
        exact φ.hom.naturality g }

/-- The inverse transpose `Nat_*(A, X^K) → Nat_*(A ⊗ K, X)`. -/
def cotFrom (ψ : A ⟶ cotObj X K) : tensObj A K ⟶ X :=
  ObjectProperty.homMk
    { app := fun S => (braidPt (plus.obj K) (A.obj.obj S)).inv ≫ curryEquiv.symm (ψ.hom.app S)
      naturality := fun S S' g => by
        change smashMap (A.obj.map g) (𝟙 _) ≫ (braidPt _ _).inv ≫ curryEquiv.symm _ =
          ((braidPt _ _).inv ≫ curryEquiv.symm _) ≫ X.obj.map g
        rw [reassoc_of% (braidPt_inv_nat (𝟙 (plus.obj K)) (A.obj.map g)), Category.assoc]
        congr 1
        apply curryEquiv.injective
        rw [curry_smashMap_right, PtSSet.curry_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
        exact ψ.hom.naturality g }

/-- **The tensor/cotensor adjunction** `Nat_*(A ⊗ K, X) ≃ Nat_*(A, X^K)`. -/
def cotEquiv : (tensObj A K ⟶ X) ≃ (A ⟶ cotObj X K) where
  toFun := cotTo A K X
  invFun := cotFrom A K X
  left_inv φ := gamma_hom_ext fun S => by
    change (braidPt _ _).inv ≫ curryEquiv.symm (curryEquiv ((braidPt _ _).hom ≫ φ.hom.app S)) = _
    rw [Equiv.symm_apply_apply, Iso.inv_hom_id_assoc]
  right_inv ψ := gamma_hom_ext fun S => by
    change curryEquiv ((braidPt _ _).hom ≫ (braidPt _ _).inv ≫ curryEquiv.symm (ψ.hom.app S)) = _
    rw [Iso.hom_inv_id_assoc, Equiv.apply_symm_apply]

variable {A K X}

lemma cotEquiv_natA {A' : GammaSpace.{u}} (a : A' ⟶ A) (φ : tensObj A K ⟶ X) :
    cotEquiv A' K X (tensMapL a K ≫ φ) = a ≫ cotEquiv A K X φ :=
  gamma_hom_ext fun S => by
    change curryEquiv ((braidPt _ _).hom ≫ smashMap (a.hom.app S) (𝟙 _) ≫ φ.hom.app S) =
      a.hom.app S ≫ curryEquiv _
    rw [← curry_smashMap_right, ← reassoc_of% (braidPt_nat (𝟙 (plus.obj K)) (a.hom.app S))]

end CotAdj

/-! ### Tensor associativity and unit -/

section Assoc

variable (X : PtSSet.{u}) (K L : SSet.{u})

/-- `[a, (k, l)] ↦ [[a, k], l]`. -/
def assocPtHom : smash X (plus.obj (K ⊗ L)) ⟶ smash (smash X (plus.obj K)) (plus.obj L) where
  app k := PointedSmash.lift
    (fun a o => Option.elim o ((smash (smash X (plus.obj K)) (plus.obj L)).obj k).point
      (fun p => PointedSmash.mk (PointedSmash.mk a (some p.1)) (some p.2)))
    (fun o => by
      cases o with
      | none => rfl
      | some p =>
        show PointedSmash.mk (X := (smash X (plus.obj K)).obj k) (Y := (plus.obj L).obj k)
          (PointedSmash.mk (X := X.obj k) (Y := (plus.obj K).obj k) (X.obj k).point (some p.1))
          (some p.2) = _
        rw [PointedSmash.mk_point_left, PointedSmash.mk_point_left])
    (fun _ => rfl)
  naturality k l θ := PointedSmash.hom_ext fun a o => by
    cases o with
    | none => exact (((smash (smash X (plus.obj K)) (plus.obj L)).map θ).map_point).symm
    | some p => rfl

/-- The inner map `X ∧ K₊ → X ∧ (K × L)₊`, `[a, k] ↦ [a, (k, l)]`, for fixed `l`. -/
def assocInner {k : SimplexCategoryᵒᵖ} (l : L.obj k) :
    (smash X (plus.obj K)).obj k ⟶ (smash X (plus.obj (K ⊗ L))).obj k :=
  PointedSmash.lift
    (fun a o => Option.elim o ((smash X (plus.obj (K ⊗ L))).obj k).point
      (fun x => PointedSmash.mk a (some (x, l))))
    (fun o => by
      cases o with
      | none => rfl
      | some x => exact PointedSmash.mk_point_left _)
    (fun _ => rfl)

/-- `[[a, k], l] ↦ [a, (k, l)]`. -/
def assocPtInv : smash (smash X (plus.obj K)) (plus.obj L) ⟶ smash X (plus.obj (K ⊗ L)) where
  app k := PointedSmash.lift
    (fun z o => Option.elim o ((smash X (plus.obj (K ⊗ L))).obj k).point
      (fun l => (assocInner X K L l).toFun z))
    (fun o => by
      cases o with
      | none => rfl
      | some l => exact (assocInner X K L l).map_point)
    (fun _ => rfl)
  naturality k k' θ := PointedSmash.hom_ext_left fun a o o' => by
    cases o' with
    | none => exact (((smash X (plus.obj (K ⊗ L))).map θ).map_point).symm
    | some l =>
      cases o with
      | none => exact (((smash X (plus.obj (K ⊗ L))).map θ).map_point).symm
      | some x => rfl

/-- **Tensor associativity** of pointed simplicial sets: `X ∧ (K × L)₊ ≅ (X ∧ K₊) ∧ L₊`. -/
def assocPt : smash X (plus.obj (K ⊗ L)) ≅ smash (smash X (plus.obj K)) (plus.obj L) where
  hom := assocPtHom X K L
  inv := assocPtInv X K L
  hom_inv_id := ext_smash_plus fun _ _ _ => rfl
  inv_hom_id := NatTrans.ext (funext fun k => PointedSmash.hom_ext_left fun a o o' => by
    cases o' with
    | none =>
      change ((assocPtHom X K L).app k).toFun ((assocPtInv X K L).app k |>.toFun
        (PointedSmash.mk (PointedSmash.mk a o) ((plus.obj L).obj k).point)) =
        PointedSmash.mk (PointedSmash.mk a o) ((plus.obj L).obj k).point
      rw [PointedSmash.mk_point_right, ((assocPtInv X K L).app k).map_point,
        ((assocPtHom X K L).app k).map_point]
    | some l =>
      cases o with
      | none =>
        change ((assocPtHom X K L).app k).toFun ((assocPtInv X K L).app k |>.toFun
          (PointedSmash.mk (PointedSmash.mk a ((plus.obj K).obj k).point) (some l))) =
          PointedSmash.mk (PointedSmash.mk a ((plus.obj K).obj k).point) (some l)
        rw [PointedSmash.mk_point_right, PointedSmash.mk_point_left,
          ((assocPtInv X K L).app k).map_point, ((assocPtHom X K L).app k).map_point]
      | some x => rfl)

lemma assocPt_natX {X' : PtSSet.{u}} (f : X ⟶ X') :
    smashMap f (𝟙 _) ≫ (assocPt X' K L).hom =
      (assocPt X K L).hom ≫ smashMap (smashMap f (𝟙 _)) (𝟙 _) :=
  ext_smash_plus fun _ _ _ => rfl

end Assoc

/-- **Tensor associativity** `A ⊗ (K × L) ≅ (A ⊗ K) ⊗ L`. -/
def tensAssoc (A : GammaSpace.{u}) (K L : SSet.{u}) :
    tensObj A (K ⊗ L) ≅ tensObj (tensObj A K) L :=
  ObjectProperty.isoMk _ (NatIso.ofComponents (fun S => assocPt (A.obj.obj S) K L)
    (fun g => assocPt_natX _ _ _ (A.obj.map g)))

/-- `A → A ⊗ 𝟙`, `a ↦ [a, *]`. -/
def tensUnitInv (A : GammaSpace.{u}) : A ⟶ tensObj A (𝟙_ SSet.{u}) :=
  ObjectProperty.homMk
    { app := fun S =>
        { app := fun k => ⟨fun a => PointedSmash.mk a (some PUnit.unit),
            PointedSmash.mk_point_left _⟩
          naturality := fun _ _ _ => rfl }
      naturality := fun _ _ _ => rfl }

/-- **Tensor unit** `A ⊗ 𝟙 ≅ A`. -/
def tensUnit (A : GammaSpace.{u}) : tensObj A (𝟙_ SSet.{u}) ≅ A where
  hom := tensEps A _
  inv := tensUnitInv A
  hom_inv_id := gamma_hom_ext fun S => ext_smash_plus fun _ _ _ => rfl
  inv_hom_id := rfl

end StableAdams.SectionedFibrationClassification.BFGamma
