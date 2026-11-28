module

public import StableAdams.AlgebraicTopology.Completion.LinearCosimplicial.AffineResolution
public import StableAdams.AlgebraicTopology.Completion.Product.Binary
import Mathlib.Tactic.Lemma
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Products of pointed linear objects and the pairing of resolutions

* `prodLin A B`: the product `A ⊗ B` of pointed linear cosimplicial simplicial sets, with the
  product linear structure; `pairLin g g'`: pairing of linear maps;
* `pwMap_const`, `resHom_const_fL`: the resolution of a constant pointed map is zero in linear
  coordinates;
* `resPair X Y`: `C^•(X × Y) ⟶ C^• X × C^• Y`, surjective in every degree (`resPair_surjective`);
* `tot_resPair_comp`: `Tot (resPair)` followed by `totProdIso` is the product comparison
  `projComparison R X Y`;
* `Contr K`: the map from `K` to the point lifts against every boundary inclusion.
-/

open CategoryTheory Limits Opposite Simplicial Finsupp MonoidalCategory
  CartesianMonoidalCategory HomotopicalAlgebra

universe u

noncomputable section

namespace StableAdams.ArithmeticFractureSquare.BKCompleteness.Principal

open StableAdams.ArithmeticFractureSquare.Reedy StableAdams.ArithmeticFractureSquare.Reedy.AffineResolution StableAdams.ArithmeticFractureSquare.AffineProducts
  StableAdams.ArithmeticFractureSquare.SimplicialModel StableAdams.ArithmeticFractureSquare.MonadResolution StableAdams.ArithmeticFractureSquare.Affine
  StableAdams.ArithmeticFractureSquare.Totalization StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.KanQuillen SSet SSet.modelCategoryQuillen

variable {R : Type u} [CommRing R]

namespace PtLin

variable (A B : PtLin R)

/-- The product simplicial module in cosimplicial degree `n`. -/
def prodM (n : ℕ) : SimplicialObject (ModuleCat.{u} R) where
  obj p := ModuleCat.of R ((A.L.M n).obj p × (B.L.M n).obj p)
  map θ := ModuleCat.ofHom (((A.L.M n).map θ).hom.prodMap ((B.L.M n).map θ).hom)
  map_id p := ModuleCat.hom_ext (LinearMap.ext fun x => Prod.ext
    (congrArg (fun g => g.hom x.1) ((A.L.M n).map_id p))
    (congrArg (fun g => g.hom x.2) ((B.L.M n).map_id p)))
  map_comp θ θ' := ModuleCat.hom_ext (LinearMap.ext fun x => Prod.ext
    (congrArg (fun g => g.hom x.1) ((A.L.M n).map_comp θ θ'))
    (congrArg (fun g => g.hom x.2) ((B.L.M n).map_comp θ θ')))

/-- The product of two simplicial-module maps. -/
def prodNat {n n' : ℕ} (f : A.L.M n ⟶ A.L.M n') (g : B.L.M n ⟶ B.L.M n') :
    prodM A B n ⟶ prodM A B n' where
  app p := ModuleCat.ofHom ((f.app p).hom.prodMap (g.app p).hom)
  naturality _ _ θ := ModuleCat.hom_ext (LinearMap.ext fun x => Prod.ext
    (NatTrans.naturality_apply f θ x.1) (NatTrans.naturality_apply g θ x.2))

/-- The comparison of the product module with the product simplicial set. -/
def prodE (n : ℕ) : prodM A B n ⋙ forget _ ≅ (A.Z ⊗ B.Z).obj ⦋n⦌ :=
  NatIso.ofComponents
    (fun p => Equiv.toIso
      { toFun := fun x => (A.L.E n p x.1, B.L.E n p x.2)
        invFun := fun y => (A.Einv n p y.1, B.Einv n p y.2)
        left_inv := fun x => Prod.ext (A.Einv_E n p x.1) (B.Einv_E n p x.2)
        right_inv := fun y => Prod.ext (A.E_Einv n p y.1) (B.E_Einv n p y.2) })
    (fun θ => by
      ext x
      exact Prod.ext (LinearStructure.E_map _ _ _ _) (LinearStructure.E_map _ _ _ _))

/-- The product linear structure. -/
def prodLS : LinearStructure R (A.Z ⊗ B.Z) where
  M n := prodM A B n
  e n := prodE A B n
  s n i := prodNat A B (A.L.s n i) (B.L.s n i)
  s_comm n i := by
    ext p x
    exact Prod.ext (congrArg (fun g => g.app p x.1) (A.L.s_comm n i))
      (congrArg (fun g => g.app p x.2) (B.L.s_comm n i))
  d n i hi := prodNat A B (A.L.d n i hi) (B.L.d n i hi)
  d_comm n i hi := by
    ext p x
    exact Prod.ext (congrArg (fun g => g.app p x.1) (A.L.d_comm n i hi))
      (congrArg (fun g => g.app p x.2) (B.L.d_comm n i hi))

/-- **The product of pointed linear objects.** -/
abbrev prodLin : PtLin R where
  Z := A.Z ⊗ B.Z
  L := prodLS A B
  zero_map α p := Prod.ext (A.zero_map α p) (B.zero_map α p)

variable {A B} {C : PtLin R}

/-- **Pairing of linear maps.** -/
def pairLin (g : Hom C A) (g' : Hom C B) : Hom C (prodLin A B) where
  φ := lift g.φ g'.φ
  h := { f := fun n =>
           { app := fun p => ModuleCat.ofHom ((g.h.fL n p).prod (g'.h.fL n p))
             naturality := fun p p' θ => ModuleCat.hom_ext (LinearMap.ext fun x => Prod.ext
               (g.h.fL_map n θ x) (g'.h.fL_map n θ x)) }
         comm := fun n => by
           ext p x
           exact Prod.ext (g.h.E_fL n p x) (g'.h.E_fL n p x) }

@[simp] lemma pairLin_fL (g : Hom C A) (g' : Hom C B) (n : ℕ) (p : SimplexCategoryᵒᵖ)
    (x : (C.L.M n).obj p) : (pairLin g g').h.fL n p x = (g.h.fL n p x, g'.h.fL n p x) := rfl

end PtLin

/-! ### Constant maps -/

section Const

variable {X Y : SSet.{u}} (x₀ : X _⦋0⦌) (y₀ : Y _⦋0⦌)

lemma mapDomain_const' {α β : Type u} (c : β) (v : α →₀ R) :
    mapDomain (fun _ => c) v = single c (aug R v) := by
  induction v using Finsupp.induction_linear with
  | zero => simp [aug]
  | add v w hv hw => rw [mapDomain_add, hv, hw, aug_add, single_add]
  | single a b => rw [mapDomain_single, aug_single]

lemma bp_zero' (p : SimplexCategoryᵒᵖ) : bp R Y y₀ 0 p = x0p Y y₀ p := by
  change (wordMap (simplicialMonad R) Y 0 0 Fin.elim0 (monotone_elim0 _)).app p (x0p Y y₀ p) = _
  have h0 : wordMap (simplicialMonad R) Y 0 0 Fin.elim0 (monotone_elim0 _) = 𝟙 _ := by
    rw [wordMap_congr (simplicialMonad R) Y (f' := id) (funext fun i => i.elim0) _ monotone_id,
      wordMap_id]
  rw [h0]
  rfl

/-- **`T^n` of a constant map is constant at the iterated basepoint.** -/
lemma pwMap_const (n : ℕ) (p : SimplexCategoryᵒᵖ) (x : (pw (simplicialMonad R) n X).obj p) :
    (pwMap (simplicialMonad R) n (SSet.const y₀ : X ⟶ Y)).app p x = bp R Y y₀ n p := by
  induction n with
  | zero =>
    rw [bp_zero']
    rfl
  | succ n ih =>
    apply Subtype.ext
    change mapDomain ((pwMap (simplicialMonad R) n (SSet.const y₀ : X ⟶ Y)).app p) x.1 =
      (bp R Y y₀ (n + 1) p).1
    rw [show ((pwMap (simplicialMonad R) n (SSet.const y₀ : X ⟶ Y)).app p : _ → _) =
        fun _ => bp R Y y₀ n p from funext ih, mapDomain_const', x.2, bp_succ]
    rfl

/-- **The resolution of a constant pointed map vanishes in linear coordinates.** -/
lemma resHom_const_fL (h : (SSet.const y₀ : X ⟶ Y).app _ x₀ = y₀) (n : ℕ)
    (p : SimplexCategoryᵒᵖ) (v : ((resPt (R := R) X x₀).L.M n).obj p) :
    (resHom (R := R) (SSet.const y₀ : X ⟶ Y) h).h.fL n p v = 0 := by
  apply Subtype.ext
  rw [resHom_fL, show ((pwMap (simplicialMonad R) n (SSet.const y₀ : X ⟶ Y)).app p : _ → _) =
      fun _ => bp R Y y₀ n p from funext (pwMap_const y₀ n p), mapDomain_const']
  have hv : aug R v.1 = 0 := by
    have := v.2
    rw [LinearMap.mem_ker] at this
    exact this
  rw [hv, single_zero]
  rfl

end Const

/-! ### The binary cross effect -/

/-- A simplicial set is **contractible** when its map to the point lifts against every boundary
inclusion. -/
def Contr (K : SSet.{u}) : Prop := I.rlp (stdSimplex.isTerminalObj₀.from K)

lemma contr_of_iso {K K' : SSet.{u}} (e : K ≅ K') (h : Contr K') : Contr K := by
  have : stdSimplex.isTerminalObj₀.from K = e.hom ≫ stdSimplex.isTerminalObj₀.from K' :=
    stdSimplex.isTerminalObj₀.hom_ext _ _
  unfold Contr at h ⊢
  rw [this]
  intro _ _ i hi
  have := h i hi
  infer_instance

section Pair

variable {X Y : SSet.{u}} (x₀ : X _⦋0⦌) (y₀ : Y _⦋0⦌)

lemma resHom_fL_congr {X' Y' : SSet.{u}} {a₀ : X' _⦋0⦌} {b₀ : Y' _⦋0⦌} {φ ψ : X' ⟶ Y'}
    (hφ : φ.app _ a₀ = b₀) (hψ : ψ.app _ a₀ = b₀) (e : φ = ψ) (n : ℕ) (p : SimplexCategoryᵒᵖ)
    (v : ((resPt (R := R) X' a₀).L.M n).obj p) :
    (resHom (R := R) φ hφ).h.fL n p v = (resHom (R := R) ψ hψ).h.fL n p v := by
  subst e
  rfl

lemma resHom_comp_val {X' Y' W' : SSet.{u}} {a₀ : X' _⦋0⦌} {b₀ : Y' _⦋0⦌} {c₀ : W' _⦋0⦌}
    (φ : X' ⟶ Y') (hφ : φ.app _ a₀ = b₀) (ψ : Y' ⟶ W') (hψ : ψ.app _ b₀ = c₀) (n : ℕ)
    (p : SimplexCategoryᵒᵖ) (v : ((resPt (R := R) X' a₀).L.M n).obj p) :
    ((resHom (R := R) ψ hψ).h.fL n p ((resHom (R := R) φ hφ).h.fL n p v)).1 =
      mapDomain ((pwMap (simplicialMonad R) n (φ ≫ ψ)).app p) v.1 := by
  rw [resHom_fL, resHom_fL, ← mapDomain_comp, pwMap_comp]
  rfl

/-- The basepoint of `X × Y`. -/
abbrev pt₀ : (X ⊗ Y) _⦋0⦌ := (x₀, y₀)

/-- The resolution of the first projection. -/
abbrev resFst : PtLin.Hom (resPt (R := R) (X ⊗ Y) (pt₀ x₀ y₀)) (resPt (R := R) X x₀) :=
  resHom (R := R) (x₀ := pt₀ x₀ y₀) (y₀ := x₀) (fst X Y) rfl

/-- The resolution of the second projection. -/
abbrev resSnd : PtLin.Hom (resPt (R := R) (X ⊗ Y) (pt₀ x₀ y₀)) (resPt (R := R) Y y₀) :=
  resHom (R := R) (x₀ := pt₀ x₀ y₀) (y₀ := y₀) (snd X Y) rfl

/-- The pairing `C^•(X × Y) ⟶ C^• X × C^• Y` of the resolutions of the projections. -/
def resPair : PtLin.Hom (resPt (R := R) (X ⊗ Y) (pt₀ x₀ y₀))
    (PtLin.prodLin (resPt (R := R) X x₀) (resPt (R := R) Y y₀)) :=
  PtLin.pairLin (resFst x₀ y₀) (resSnd x₀ y₀)

lemma resPair_fL (n : ℕ) (p : SimplexCategoryᵒᵖ)
    (v : ((resPt (R := R) (X ⊗ Y) (pt₀ x₀ y₀)).L.M n).obj p) :
    (resPair (R := R) x₀ y₀).h.fL n p v =
      ((resFst (R := R) x₀ y₀).h.fL n p v, (resSnd (R := R) x₀ y₀).h.fL n p v) :=
  rfl

/-- `(1, y₀) : X ⟶ X × Y`. -/
abbrev resInX : X ⟶ X ⊗ Y := lift (𝟙 X) (SSet.const y₀)

/-- `(x₀, 1) : Y ⟶ X × Y`. -/
abbrev resInY : Y ⟶ X ⊗ Y := lift (SSet.const x₀) (𝟙 Y)

/-- **The pairing is surjective in every degree.** -/
lemma resPair_surjective (n : ℕ) (p : SimplexCategoryᵒᵖ) :
    Function.Surjective ((resPair (R := R) x₀ y₀).h.fL n p) := by
  rintro ⟨a, b⟩
  have hX : (resInX (X := X) y₀).app _ x₀ = pt₀ x₀ y₀ := by
    refine Prod.ext rfl ?_
    change (SSet.const y₀ : X ⟶ Y).app _ x₀ = y₀
    rw [SSet.const_app, SimplexCategory.const_eq_id, op_id, Functor.map_id_apply]
    rfl
  have hY : (resInY (Y := Y) x₀).app _ y₀ = pt₀ x₀ y₀ := by
    refine Prod.ext ?_ rfl
    change (SSet.const x₀ : Y ⟶ X).app _ y₀ = x₀
    rw [SSet.const_app, SimplexCategory.const_eq_id, op_id, Functor.map_id_apply]
    rfl
  refine ⟨(resHom (R := R) (resInX (X := X) y₀) hX).h.fL n p a +
    (resHom (R := R) (resInY (Y := Y) x₀) hY).h.fL n p b, ?_⟩
  have hK : ∀ (Z : SSet.{u}) (z₀ : Z _⦋0⦌) (w : ((resPt (R := R) Z z₀).L.M n).obj p),
      aug R w.1 = 0 := fun Z z₀ w => by
    have := w.2
    rw [LinearMap.mem_ker] at this
    exact this
  rw [resPair_fL]
  refine Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)
  · change ((resFst (R := R) x₀ y₀).h.fL n p _).1 = a.1
    erw [map_add, Submodule.coe_add, resHom_comp_val, resHom_comp_val]
    rw [resInX, resInY, lift_fst, lift_fst,
      pwMap_id, show ((pwMap (simplicialMonad R) n (SSet.const x₀ : Y ⟶ X)).app p : _ → _) =
        fun _ => bp R X x₀ n p from funext (pwMap_const x₀ n p), mapDomain_const', hK _ _ b,
      single_zero, add_zero]
    exact mapDomain_id
  · change ((resSnd (R := R) x₀ y₀).h.fL n p _).1 = b.1
    erw [map_add, Submodule.coe_add, resHom_comp_val, resHom_comp_val]
    rw [resInX, resInY, lift_snd, lift_snd,
      pwMap_id, show ((pwMap (simplicialMonad R) n (SSet.const y₀ : X ⟶ Y)).app p : _ → _) =
        fun _ => bp R Y y₀ n p from funext (pwMap_const y₀ n p), mapDomain_const', hK _ _ a,
      single_zero, zero_add]
    exact mapDomain_id

/-- `Tot` of the pairing, followed by `totProdIso`, is the product comparison `projComparison`. -/
lemma tot_resPair_comp :
    Tot.map (resPair (R := R) x₀ y₀).φ ≫ (totProdIso _ _).hom =
      projComparison R X Y := by
  rfl

end Pair

end StableAdams.ArithmeticFractureSquare.BKCompleteness.Principal
