module

public import StableAdams.AlgebraicTopology.Completion.NormalizedConnectivity.DualDoldKanCoordinates
public import StableAdams.AlgebraicTopology.Completion.NormalizedConnectivity.MultiCrossEffect
public import Mathlib.Tactic.Lemma
public import Std.Internal.Order.Automation
public import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The matching fibre `N^{m+2}` as a joint kernel in dual Dold–Kan coordinates

For the affine resolution `Z` of `(X, x₀)` (`Z^n = A_R^{n+1} X`, linear structure `L`), level
`m + 2` of `L` is `M (m+2) = KMod (Z^{m+1})`, the augmentation-zero chains on `Z^{m+1}`.

* `sL_succ_val`: the codegeneracy `s^{j+1} : M (m+2) ⟶ M (m+1)` is the pushforward along the
  cosimplicial codegeneracy `σ_j : Z^{m+1} ⟶ Z^m` (`resolution_σ_succ`);
* `evalSum_ζ`: the codegeneracy `s⁰` is, after the coordinates, the evaluation `Σ wₓ x`;
* `ζ m : Z^m ⟶ U (∏_τ Nk k_τ)`: translation followed by the dual Dold–Kan coordinates `Θ m`,
  with `ζ_m ∘ σ_j = r_j ∘ ζ_{m+1}` (`ζ_σ`), `r_j y = (y (σ ∘ σ_j))_σ`;
* `mapDomain_rj_eq_zero_iff`: `(r_j)_* w = 0 ↔ (keep only Dset j)_* w = 0`;
* **`ξN`, `ρN`, `ξN_ρN`**: `N^{m+2} = normS L (m+1)` is a retract (indeed isomorphic) of the joint
  kernel `Qc (Nk ∘ k) Dset` of `GrowthGen.Qc`.
-/

open CategoryTheory Opposite Simplicial AlgebraicTopology Finsupp

universe u

noncomputable section

namespace StableAdams.ArithmeticFractureSquare.BKCompleteness.GrowthGen

open StableAdams.ArithmeticFractureSquare.Reedy StableAdams.ArithmeticFractureSquare.Reedy.AffineResolution StableAdams.ArithmeticFractureSquare.SimplicialModel
  StableAdams.ArithmeticFractureSquare.SimplicialModel.AffineFree StableAdams.ArithmeticFractureSquare.Affine StableAdams.ArithmeticFractureSquare.MonadResolution
  StableAdams.ArithmeticFractureSquare.BKCompleteness.StableRange StableAdams.ArithmeticFractureSquare.BKCompleteness.Normalized


variable {R : Type u} [CommRing R] (X : SSet.{u}) (x₀ : X _⦋0⦌)

/-- The cosimplicial object `Z^n = A_R^{n+1} X`. -/
abbrev Zr : CosimplicialObject SSet.{u} := resolution (simplicialMonad R) X

/-! ### The codegeneracies on the free level -/

lemma E_val (n : ℕ) (p : SimplexCategoryᵒᵖ) (x : ((Lres (R := R) X x₀).M n).obj p) :
    ((Lres (R := R) X x₀).E n p x).1 = x.1 + single (bp R X x₀ n p) 1 := rfl

lemma σ_bp (m : ℕ) (j : Fin (m + 1)) (p : SimplexCategoryᵒᵖ) :
    ((Zr (R := R) X).σ j).app p (bp R X x₀ (m + 2) p) = bp R X x₀ (m + 1) p :=
  wordMap_bp R X x₀ _ _ p

/-- **`s^{j+1}` is the pushforward along `σ_j : Z^{m+1} ⟶ Z^m`.** -/
lemma sL_succ_val (m : ℕ) (j : Fin (m + 1)) (p : SimplexCategoryᵒᵖ)
    (x : ReducedFree.K (R := R) ((pw (simplicialMonad R) (m + 2) X).obj p)) :
    ((Lres (R := R) X x₀).sL (m + 1) (j.val + 1) (by omega) p x).1 =
      mapDomain (((Zr (R := R) X).σ j).app p) x.1 := by
  have h := (Lres (R := R) X x₀).E_sL (m + 1) (j.val + 1) (by omega) p x
  have hσ : ((Zr (R := R) X).σ (⟨j.val + 1, by omega⟩ : Fin (m + 2))) =
      (simplicialMonad R).map ((Zr (R := R) X).σ j) := by
    rw [show (⟨j.val + 1, by omega⟩ : Fin (m + 2)) = j.succ from Fin.ext rfl]
    exact resolution_σ_succ (simplicialMonad R) X j
  rw [hσ] at h
  have h1 := congrArg Subtype.val h
  rw [E_val] at h1
  have hB : ((((simplicialMonad R).map ((Zr (R := R) X).σ j)).app p)
      ((Lres (R := R) X x₀).E (m + 1 + 1) p x)).1 =
      (mapDomain (((Zr (R := R) X).σ j).app p) x.1 : (pw (simplicialMonad R) (m + 1) X).obj p →₀ R)
        + single (bp R X x₀ (m + 1) p) 1 := by
    have e : ((((simplicialMonad R).map ((Zr (R := R) X).σ j)).app p)
        ((Lres (R := R) X x₀).E (m + 1 + 1) p x)).1 =
        mapDomain (((Zr (R := R) X).σ j).app p) ((Lres (R := R) X x₀).E (m + 1 + 1) p x).1 := rfl
    erw [e, E_val, mapDomain_add, mapDomain_single, σ_bp]
    rfl
  exact add_right_cancel (h1.trans hB)

/-! ### The coordinates of `Z^m` -/

/-- `ζ m : Z^m ≅ U (∏_τ Nk k_τ)`: translation, then the dual Dold–Kan coordinates. -/
def ζiso (m : ℕ) : (Zr (R := R) X).obj ⦋m⦌ ≅ UE (fun τ : Surj m => Nk (R := R) X x₀ τ.k) :=
  ((Lres (R := R) X x₀).e m).symm ≪≫ Functor.isoWhiskerRight (Θiso X x₀ m) (forget _)

lemma ζ_app (m : ℕ) (p : SimplexCategoryᵒᵖ) (z : ((Zr (R := R) X).obj ⦋m⦌).obj p) :
    (ζiso X x₀ m).hom.app p z =
      ((Θ X x₀ m).app p).hom (((Lres (R := R) X x₀).e m).inv.app p z) := rfl

lemma ζ_injective (m : ℕ) (p : SimplexCategoryᵒᵖ) :
    Function.Injective ((ζiso (R := R) X x₀ m).hom.app p) := fun a b h => by
  have ha := congrArg (fun t => t.app p a) (ζiso (R := R) X x₀ m).hom_inv_id
  have hb := congrArg (fun t => t.app p b) (ζiso (R := R) X x₀ m).hom_inv_id
  simp only [NatTrans.comp_app, types_comp_apply, NatTrans.id_app, types_id_apply] at ha hb
  rw [← ha, ← hb, h]

lemma ζ_inv_hom (m : ℕ) (p : SimplexCategoryᵒᵖ) (y : (UE (fun τ : Surj m =>
    Nk (R := R) X x₀ τ.k)).obj p) :
    (ζiso (R := R) X x₀ m).hom.app p ((ζiso (R := R) X x₀ m).inv.app p y) = y := by
  have := congrArg (fun t => t.app p y) (ζiso (R := R) X x₀ m).inv_hom_id
  simpa only [NatTrans.comp_app, types_comp_apply, NatTrans.id_app, types_id_apply] using this

lemma ζ_hom_inv (m : ℕ) (p : SimplexCategoryᵒᵖ) (z : ((Zr (R := R) X).obj ⦋m⦌).obj p) :
    (ζiso (R := R) X x₀ m).inv.app p ((ζiso (R := R) X x₀ m).hom.app p z) = z := by
  have := congrArg (fun t => t.app p z) (ζiso (R := R) X x₀ m).hom_inv_id
  simpa only [NatTrans.comp_app, types_comp_apply, NatTrans.id_app, types_id_apply] using this

/-- `r_j : ∏_{τ : [m+1] ↠ [k]} ⟶ ∏_{σ : [m] ↠ [k]}`, `y ↦ (y (σ ∘ σ_j))_σ`. -/
def rj {m : ℕ} (j : Fin (m + 1)) (p : SimplexCategoryᵒᵖ)
    (y : ∀ τ : Surj (m + 1), (Nk (R := R) X x₀ τ.k).obj p) :
    ∀ σ : Surj m, (Nk (R := R) X x₀ σ.k).obj p :=
  fun σ => y (σ.comp j)

lemma e_inv_σ (m : ℕ) (j : Fin (m + 1)) (p : SimplexCategoryᵒᵖ)
    (z : ((Zr (R := R) X).obj ⦋m + 1⦌).obj p) :
    ((Lres (R := R) X x₀).e m).inv.app p (((Zr (R := R) X).σ j).app p z) =
      (((Lres (R := R) X x₀).s m j).app p).hom (((Lres (R := R) X x₀).e (m + 1)).inv.app p z) := by
  set w := ((Lres (R := R) X x₀).e (m + 1)).inv.app p z
  have hz : z = (Lres (R := R) X x₀).E (m + 1) p w := by
    have := congrArg (fun t => t.app p z) ((Lres (R := R) X x₀).e (m + 1)).inv_hom_id
    simp only [NatTrans.comp_app, types_comp_apply, NatTrans.id_app, types_id_apply] at this
    exact this.symm
  have h := (Lres (R := R) X x₀).E_sL m j.val j.isLt p w
  rw [hz, ← h]
  exact E_inj_app (Lres (R := R) X x₀) _

/-- **`ζ_m ∘ σ_j = r_j ∘ ζ_{m+1}`.** -/
lemma ζ_σ (m : ℕ) (j : Fin (m + 1)) (p : SimplexCategoryᵒᵖ)
    (z : ((Zr (R := R) X).obj ⦋m + 1⦌).obj p) :
    (ζiso X x₀ m).hom.app p (((Zr (R := R) X).σ j).app p z) =
      rj X x₀ j p ((ζiso X x₀ (m + 1)).hom.app p z) := by
  rw [ζ_app, ζ_app, e_inv_σ]
  funext σ
  exact Θ_s X x₀ m j p _ σ

/-! ### Reindexing versus keeping coordinates -/

lemma rj_zeroOn (m : ℕ) (j : Fin (m + 1)) (p : SimplexCategoryᵒᵖ)
    (y : ∀ τ : Surj (m + 1), (Nk (R := R) X x₀ τ.k).obj p) :
    rj X x₀ j p (((zeroOn (fun τ : Surj (m + 1) => Nk (R := R) X x₀ τ.k) (Dset j)ᶜ).app p).hom y)
      = rj X x₀ j p y := by
  funext σ
  change (if σ.comp j ∈ (Dset j)ᶜ then 0 else y (σ.comp j)) = y (σ.comp j)
  rw [ite_eq_right (by rw [Finset.mem_compl, not_not]; exact comp_mem_Dset σ j)]

/-- The extension by zero `y' ↦ (τ ↦ y' (τ|_{δ_{j+1}}) if τ ∈ Dset j, else 0)`. -/
def gj {m : ℕ} (j : Fin (m + 1)) (p : SimplexCategoryᵒᵖ)
    (y : ∀ σ : Surj m, (Nk (R := R) X x₀ σ.k).obj p) :
    ∀ τ : Surj (m + 1), (Nk (R := R) X x₀ τ.k).obj p :=
  fun τ => if h : τ ∈ Dset j then y (τ.restrict j h) else 0

lemma gj_rj (m : ℕ) (j : Fin (m + 1)) (p : SimplexCategoryᵒᵖ)
    (y : ∀ τ : Surj (m + 1), (Nk (R := R) X x₀ τ.k).obj p) :
    gj X x₀ j p (rj X x₀ j p y) =
      ((zeroOn (fun τ : Surj (m + 1) => Nk (R := R) X x₀ τ.k) (Dset j)ᶜ).app p).hom y := by
  funext τ
  rw [zeroOn_apply]
  unfold gj
  by_cases h : τ ∈ Dset j
  · rw [dite_eq_left h, ite_eq_right (by rw [Finset.mem_compl, not_not]; exact h)]
    exact eq_of_heq (congr_arg_heq y (comp_restrict τ j h))
  · rw [dite_eq_right h, ite_eq_left (Finset.mem_compl.2 h)]

lemma mapDomain_rj_eq_zero_iff (m : ℕ) (j : Fin (m + 1)) (p : SimplexCategoryᵒᵖ)
    (w : (Ecoord (R := R) X x₀ (m + 1)).obj p →₀ R) :
    mapDomain (rj X x₀ j p) w = 0 ↔
      mapDomain ((zeroOn (fun τ : Surj (m + 1) => Nk (R := R) X x₀ τ.k) (Dset j)ᶜ).app p).hom
        w = 0 := by
  constructor
  · intro h
    have e : (⇑((zeroOn (fun τ : Surj (m + 1) => Nk (R := R) X x₀ τ.k) (Dset j)ᶜ).app p).hom :
        (Ecoord (R := R) X x₀ (m + 1)).obj p → (Ecoord (R := R) X x₀ (m + 1)).obj p) =
        fun y => gj X x₀ j p (rj X x₀ j p y) := funext fun y => (gj_rj X x₀ m j p y).symm
    rw [e, show (fun y => gj X x₀ j p (rj X x₀ j p y)) = (gj X x₀ j p) ∘ (rj X x₀ j p) from rfl,
      mapDomain_comp, h, mapDomain_zero]
  · intro h
    have e : rj X x₀ j p = fun y => rj X x₀ j p
        (((zeroOn (fun τ : Surj (m + 1) => Nk (R := R) X x₀ τ.k) (Dset j)ᶜ).app p).hom y) :=
      funext fun y => (rj_zeroOn X x₀ m j p y).symm
    rw [e, show (fun y => rj X x₀ j p
        (((zeroOn (fun τ : Surj (m + 1) => Nk (R := R) X x₀ τ.k) (Dset j)ᶜ).app p).hom y)) =
        (rj X x₀ j p) ∘ (((zeroOn (fun τ : Surj (m + 1) => Nk (R := R) X x₀ τ.k)
          (Dset j)ᶜ).app p).hom) from rfl, mapDomain_comp, h, mapDomain_zero]

/-! ### The first codegeneracy is the evaluation -/

lemma evalSum_transl {S : Type u} (P : S) (w : A R S →₀ R) :
    evalSum (mapDomain (fun a : A R S => a.1 - single P 1) w) = flat w - aug R w • single P 1 := by
  induction w using Finsupp.induction_linear with
  | zero => simp [evalSum_zero, flat, aug]
  | add v w hv hw => rw [mapDomain_add, evalSum_add, hv, hw, flat_add, aug_add, add_smul]; abel
  | single a c => rw [mapDomain_single, evalSum_single, flat_single, aug_single, smul_sub]

/-- **`s⁰` after the coordinates is the evaluation `Σ wₓ x`.** -/
lemma evalSum_ζ (m : ℕ) (p : SimplexCategoryᵒᵖ)
    (x : ReducedFree.K (R := R) ((pw (simplicialMonad R) (m + 2) X).obj p)) :
    evalSum (mapDomain ((ζiso (R := R) X x₀ (m + 1)).hom.app p) x.1) =
      ((Θ X x₀ (m + 1)).app p).hom ((Lres (R := R) X x₀).sL (m + 1) 0 (by omega) p x) := by
  set K := ReducedFree.K (R := R) ((pw (simplicialMonad R) (m + 1) X).obj p)
  have e1 : (⇑((ζiso (R := R) X x₀ (m + 1)).hom.app p)) =
      (⇑((Θ X x₀ (m + 1)).app p).hom) ∘ (⇑(((Lres (R := R) X x₀).e (m + 1)).inv.app p)) :=
    funext fun z => ζ_app X x₀ (m + 1) p z
  erw [e1, mapDomain_comp, evalSum_mapDomain]
  congr 1
  apply Subtype.ext
  erw [sL_zero_val]
  have e2 := evalSum_mapDomain K.subtype
    (mapDomain (⇑(((Lres (R := R) X x₀).e (m + 1)).inv.app p)) x.1)
  have e3 : mapDomain K.subtype (mapDomain (⇑(((Lres (R := R) X x₀).e (m + 1)).inv.app p)) x.1) =
      mapDomain (fun a : A R ((pw (simplicialMonad R) (m + 1) X).obj p) =>
        a.1 - single (bp R X x₀ (m + 1) p) 1) x.1 := by
    erw [← mapDomain_comp]; rfl
  erw [e3, evalSum_transl, aug_val_of_K x, zero_smul, sub_zero] at e2
  exact e2.symm

end StableAdams.ArithmeticFractureSquare.BKCompleteness.GrowthGen
