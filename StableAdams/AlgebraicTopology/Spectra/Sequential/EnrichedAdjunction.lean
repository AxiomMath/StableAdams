module

public import Mathlib.CategoryTheory.Monoidal.Types.Basic
public import StableAdams.AlgebraicTopology.Spectra.Sequential.TensorAdjunction
import Mathlib.Tactic.Lemma

@[expose] public section

/-!
# Associativity of the tensor of strict sequential spectra with simplicial sets

* `pairIso : (A ∧ P₊) ∧ Q₊ ≅ A ∧ (P × Q)₊` for a pointed type `A` and types `P`, `Q`, and its
  simplicial form `ptPairIso : (X ∧ K₊) ∧ L₊ ≅ X ∧ (K × L)₊`;
* **`tensorAssoc : (E ⊗ K) ⊗ L ≅ E ⊗ (K × L)`**: the associativity of the tensor of a spectrum `E`
  with simplicial sets `K`, `L`;
* `homEquiv_symm_naturality`, `cotensorTensorEquiv_naturality_left`: the adjunction bijections
  `Hom(E ⊗ K, F) ≃ Hom(K, Map(E, F))` (`homEquiv`) and `Hom(E, F^K) ≃ Hom(E ⊗ K, F)`
  (`cotensorTensorEquiv`) are natural in `K` and in `E` respectively.
-/

open CategoryTheory MonoidalCategory Opposite

universe u

noncomputable section

namespace StableAdams.GammaSpaceHomotopyTheory.RelativeCategoryHammocks.SpEnr

open PtSSet Spectrum

/-! ### `(A ∧ P₊) ∧ Q₊ ≅ A ∧ (P × Q)₊` -/

section Pointed

variable (A : Pointed.{u}) (P Q : Type u)

/-- The forward map `(a ∧ y) ∧ z ↦ a ∧ (y, z)`. -/
def pairFwd :
    PointedSmash.obj (PointedSmash.obj A (typeToPointed.obj P)) (typeToPointed.obj Q) ⟶
      PointedSmash.obj A (typeToPointed.obj (P × Q)) :=
  PointedSmash.lift
    (fun w z => (PointedSmash.lift (fun a y => Option.elim y
        (PointedSmash.obj A (typeToPointed.obj (P × Q))).point
        (fun y => Option.elim z (PointedSmash.obj A (typeToPointed.obj (P × Q))).point
          (fun z => PointedSmash.mk a (some (y, z)))))
      (fun y => by
        cases y with
        | none => rfl
        | some y =>
          cases z with
          | none => rfl
          | some z => exact PointedSmash.mk_point_left _)
      (fun _ => rfl)).toFun w)
    (fun _ => rfl)
    (fun w => by
      obtain ⟨a, y, rfl⟩ := PointedSmash.mk_surjective w
      cases y <;> rfl)

/-- The inverse map `a ∧ (y, z) ↦ (a ∧ y) ∧ z`. -/
def pairBwd :
    PointedSmash.obj A (typeToPointed.obj (P × Q)) ⟶
      PointedSmash.obj (PointedSmash.obj A (typeToPointed.obj P)) (typeToPointed.obj Q) :=
  PointedSmash.lift
    (fun a p => Option.elim p
      (PointedSmash.obj (PointedSmash.obj A (typeToPointed.obj P)) (typeToPointed.obj Q)).point
      (fun p => PointedSmash.mk (PointedSmash.mk a (some p.1)) (some p.2)))
    (fun p => by
      cases p with
      | none => rfl
      | some p =>
        exact (congrArg (fun w => PointedSmash.mk (Y := typeToPointed.obj Q) w (some p.2))
          (PointedSmash.mk_point_left (X := A) (Y := typeToPointed.obj P) (some p.1))).trans
          (PointedSmash.mk_point_left _))
    (fun _ => rfl)

@[simp] lemma pairFwd_mk (a : A) (y : P) (z : Q) :
    (pairFwd A P Q).toFun (PointedSmash.mk (PointedSmash.mk a (some y)) (some z)) =
      PointedSmash.mk a (some (y, z)) := rfl

@[simp] lemma pairBwd_mk (a : A) (p : P × Q) :
    (pairBwd A P Q).toFun (PointedSmash.mk a (some p)) =
      PointedSmash.mk (PointedSmash.mk a (some p.1)) (some p.2) := rfl

/-- `(A ∧ P₊) ∧ Q₊ ≅ A ∧ (P × Q)₊`. -/
def pairIso :
    PointedSmash.obj (PointedSmash.obj A (typeToPointed.obj P)) (typeToPointed.obj Q) ≅
      PointedSmash.obj A (typeToPointed.obj (P × Q)) where
  hom := pairFwd A P Q
  inv := pairBwd A P Q
  hom_inv_id := PointedSmash.hom_ext_left fun a y z => by
    cases y with
    | none =>
      change (PointedSmash.obj _ _).point =
        PointedSmash.mk (PointedSmash.mk (Y := typeToPointed.obj P) a none) z
      rw [show PointedSmash.mk (Y := typeToPointed.obj P) a none =
        (PointedSmash.obj A (typeToPointed.obj P)).point from PointedSmash.mk_point_right a]
      exact (PointedSmash.mk_point_left _).symm
    | some y =>
      cases z with
      | none => exact (PointedSmash.mk_point_right _).symm
      | some z => rfl
  inv_hom_id := PointedSmash.hom_ext fun a p => by
    cases p with
    | none => exact (PointedSmash.mk_point_right _).symm
    | some p => rfl

end Pointed

/-! ### `(E ⊗ K) ⊗ L ≅ E ⊗ (K × L)` -/

section Assoc

variable (X : PtSSet.{u}) (K L : SSet.{u})

/-- Levelwise: `(X ∧ K₊) ∧ L₊ ≅ X ∧ (K × L)₊` as pointed simplicial sets (forward map). -/
def ptPairFwd : smash (smash X (plus.obj K)) (plus.obj L) ⟶ smash X (plus.obj (K ⊗ L)) where
  app k := pairFwd (X.obj k) (K.obj k) (L.obj k)
  naturality k l θ := PointedSmash.hom_ext_left fun a y z => by
    cases y with
    | none =>
      change PointedSmash.mk _ _ = ((smash X (plus.obj (K ⊗ L))).map θ).toFun
        (smash X (plus.obj (K ⊗ L)) |>.obj k).point
      rw [((smash X (plus.obj (K ⊗ L))).map θ).map_point]
      rfl
    | some y =>
      cases z with
      | none =>
        change _ = ((smash X (plus.obj (K ⊗ L))).map θ).toFun
          (smash X (plus.obj (K ⊗ L)) |>.obj k).point
        rw [((smash X (plus.obj (K ⊗ L))).map θ).map_point]
        rfl
      | some z => rfl

/-- The inverse levelwise map. -/
def ptPairBwd : smash X (plus.obj (K ⊗ L)) ⟶ smash (smash X (plus.obj K)) (plus.obj L) where
  app k := pairBwd (X.obj k) (K.obj k) (L.obj k)
  naturality k l θ := PointedSmash.hom_ext fun a p => by
    cases p with
    | none =>
      change _ = ((smash (smash X (plus.obj K)) (plus.obj L)).map θ).toFun
        (smash (smash X (plus.obj K)) (plus.obj L) |>.obj k).point
      rw [((smash (smash X (plus.obj K)) (plus.obj L)).map θ).map_point]
      rfl
    | some p => rfl

/-- `(X ∧ K₊) ∧ L₊ ≅ X ∧ (K × L)₊`. -/
def ptPairIso : smash (smash X (plus.obj K)) (plus.obj L) ≅ smash X (plus.obj (K ⊗ L)) where
  hom := ptPairFwd X K L
  inv := ptPairBwd X K L
  hom_inv_id := NatTrans.ext <| funext fun k => (pairIso (X.obj k) (K.obj k) (L.obj k)).hom_inv_id
  inv_hom_id := NatTrans.ext <| funext fun k => (pairIso (X.obj k) (K.obj k) (L.obj k)).inv_hom_id

lemma hom_ext3 {A B C D : Pointed.{u}} {W : Pointed.{u}}
    {f g : PointedSmash.obj A (PointedSmash.obj (PointedSmash.obj B C) D) ⟶ W}
    (h : ∀ a b c d, f.toFun (PointedSmash.mk a (PointedSmash.mk (PointedSmash.mk b c) d)) =
      g.toFun (PointedSmash.mk a (PointedSmash.mk (PointedSmash.mk b c) d))) : f = g :=
  PointedSmash.hom_ext fun a q => by
    obtain ⟨w, d, rfl⟩ := PointedSmash.mk_surjective q
    obtain ⟨b, c, rfl⟩ := PointedSmash.mk_surjective w
    exact h a b c d

variable (E : Spectrum.{u})

/-- The forward map `(E ⊗ K) ⊗ L ⟶ E ⊗ (K × L)` of spectra. -/
def tensorAssocHom : tensor (tensor E K) L ⟶ tensor E (K ⊗ L) :=
  ⟨fun n => ptPairFwd (E.E n) K L, fun n => NatTrans.ext <| funext fun k => hom_ext3
    fun c a y z => by
      cases y with
      | none =>
        change (((tensor E (K ⊗ L)).E (n + 1)).obj k).point = (((tensor E (K ⊗ L)).σ n).app k).toFun
          (PointedSmash.mk c (((tensor E (K ⊗ L)).E n).obj k).point)
        rw [PointedSmash.mk_point_right]
        exact (((tensor E (K ⊗ L)).σ n).app k).map_point.symm
      | some y =>
        cases z with
        | none =>
          change (((tensor E (K ⊗ L)).E (n + 1)).obj k).point =
            (((tensor E (K ⊗ L)).σ n).app k).toFun
              (PointedSmash.mk c (((tensor E (K ⊗ L)).E n).obj k).point)
          rw [PointedSmash.mk_point_right]
          exact (((tensor E (K ⊗ L)).σ n).app k).map_point.symm
        | some z => rfl⟩

/-- The inverse map of spectra. -/
def tensorAssocInv : tensor E (K ⊗ L) ⟶ tensor (tensor E K) L :=
  ⟨fun n => ptPairBwd (E.E n) K L, fun n => NatTrans.ext <| funext fun k =>
    PointedSmash.hom_ext_right fun c a p => by
      cases p with
      | none =>
        change (((tensor (tensor E K) L).E (n + 1)).obj k).point =
          (((tensor (tensor E K) L).σ n).app k).toFun
            (PointedSmash.mk c (((tensor (tensor E K) L).E n).obj k).point)
        rw [PointedSmash.mk_point_right]
        exact (((tensor (tensor E K) L).σ n).app k).map_point.symm
      | some p => rfl⟩

/-- **Associativity of the tensor**: `(E ⊗ K) ⊗ L ≅ E ⊗ (K × L)`. -/
def tensorAssoc : tensor (tensor E K) L ≅ tensor E (K ⊗ L) where
  hom := tensorAssocHom K L E
  inv := tensorAssocInv K L E
  hom_inv_id := hom_ext fun n => (ptPairIso (E.E n) K L).hom_inv_id
  inv_hom_id := hom_ext fun n => (ptPairIso (E.E n) K L).inv_hom_id

end Assoc

/-! ### Naturality of the adjunction bijections -/

section Enriched

variable {E F : Spectrum.{u}} (K : SSet.{u})

lemma homEquiv_symm_naturality {L L' : SSet.{u}} (f : L' ⟶ L) (g : L ⟶ mapSSet E F) :
    homEquiv.symm (f ≫ g) = tensorMapRight E f ≫ homEquiv.symm g := by
  rw [Equiv.symm_apply_eq, homEquiv_naturality_left, Equiv.apply_symm_apply]

/-- Naturality of `cotensorTensorEquiv` in the spectrum. -/
lemma cotensorTensorEquiv_naturality_left {E' : Spectrum.{u}} (e : E' ⟶ E)
    (h : E ⟶ cotensor F K) :
    cotensorTensorEquiv (e ≫ h) = tensorMapLeft e K ≫ cotensorTensorEquiv h :=
  hom_ext fun _ => NatTrans.ext <| funext fun _ => PointedSmash.hom_ext fun _ _ => rfl

end Enriched

end StableAdams.GammaSpaceHomotopyTheory.RelativeCategoryHammocks.SpEnr
