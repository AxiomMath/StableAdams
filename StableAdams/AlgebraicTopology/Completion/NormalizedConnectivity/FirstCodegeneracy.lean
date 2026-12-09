module

public import StableAdams.AlgebraicTopology.Completion.LinearCosimplicial.NormalizedPiece
public import StableAdams.AlgebraicTopology.Completion.StableRange.Basic
import Mathlib.Tactic.Basify
import Mathlib.Tactic.ENatToNat
import Mathlib.Tactic.Lemma
import StableAdams.AlgebraicTopology.Completion.StableRange.Connectivity
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The first codegeneracy of the affine resolution and its kernel

For the affine resolution `C^n = A_R^{n+1} X` with its linear structure
`L = AffineResolution.linearStructure R X x₀` (levels `M n = KMod R (A_R^n X)`, the augmentation
kernels, identified with `C^n` by translation at the iterated basepoint):

* `sL_zero_val`: the first codegeneracy `s⁰ : M (m+1) ⟶ M m` is `w ↦ Σₐ wₐ a` (`flat`);
* `kerCodeg L m` (`Q_1 = ker s⁰ ⊆ M (m+1)`) and **`kerCodegIso`**: `ker s⁰ ≅ kerS (V (A_R^m X))`,
  the kernel of the linear algebra map of the simplicial module `V (A_R^m X)`, by
  translation `a ↦ a - [basepoint]`;
* `kmodIso`: `KMod R S ≅ V R S` (two presentations of the augmentation-ideal module);
* `Viso`: `V` sends isomorphisms of simplicial sets to isomorphisms;
* **`moore_V_pw_vanishing`**: over the prime field, if `H_k(N (V X)) = 0` for `k ≤ c` then
  `H_k(N (V (A_R^m X))) = 0` for `k ≤ c` and every `m`.
-/

open CategoryTheory Opposite Simplicial AlgebraicTopology Finsupp

universe u

noncomputable section

namespace StableAdams.ArithmeticFractureSquare.BKCompleteness.Normalized

open StableAdams.ArithmeticFractureSquare.Reedy StableAdams.ArithmeticFractureSquare.Reedy.AffineResolution StableAdams.ArithmeticFractureSquare.SimplicialModel
  StableAdams.ArithmeticFractureSquare.SimplicialModel.AffineFree StableAdams.ArithmeticFractureSquare.Affine StableAdams.ArithmeticFractureSquare.MonadResolution
  StableAdams.ArithmeticFractureSquare.BKCompleteness.StableRange

variable {R : Type u} [CommRing R]

/-! ### `V` of an isomorphism, and `KMod = V` -/

section V

lemma Vmap_comp' {S S' S'' : SSet.{u}} (f : S ⟶ S') (g : S' ⟶ S'') :
    Vmap R (f ≫ g) = Vmap R f ≫ Vmap R g := by
  ext p a
  apply Subtype.ext
  change mapDomain ((f ≫ g).app p) a.1 = mapDomain (g.app p) (mapDomain (f.app p) a.1)
  rw [← mapDomain_comp]
  rfl

lemma Vmap_id' (S : SSet.{u}) : Vmap R (𝟙 S) = 𝟙 _ := by
  ext p a
  apply Subtype.ext
  change mapDomain (𝟙 (S.obj p) : S.obj p → S.obj p) a.1 = a.1
  exact mapDomain_id

variable (R) in
/-- `V` sends isomorphisms of simplicial sets to isomorphisms of simplicial modules. -/
def Viso {S S' : SSet.{u}} (e : S ≅ S') : V R S ≅ V R S' where
  hom := Vmap R e.hom
  inv := Vmap R e.inv
  hom_inv_id := by rw [← Vmap_comp', e.hom_inv_id, Vmap_id']
  inv_hom_id := by rw [← Vmap_comp', e.inv_hom_id, Vmap_id']

lemma K_eq_Vsub (S : Type u) : ReducedFree.K (R := R) S = Vsub R S := by
  ext a
  rw [LinearMap.mem_ker, ReducedFree.augL_apply, mem_Vsub]

variable (R) in
/-- The two presentations of the augmentation-ideal simplicial module agree. -/
def kmodIso (S : SSet.{u}) : KMod R S ≅ V R S :=
  NatIso.ofComponents (fun p => (LinearEquiv.ofEq _ _ (K_eq_Vsub (S.obj p))).toModuleIso)
    fun _ => rfl

end V

/-! ### The prime field: `V` of the iterates stays connected -/

section Connected

variable {F : Type u} [Field F] (hF : ∀ c : F, ∃ q : ℚ, (q : F) = c)
include hF

/-- `V (U G)` is `c`-acyclic when `G` is (prime field). -/
theorem moore_VU_vanishing {G : SimplicialObject (ModuleCat.{u} F)} {c : ℕ}
    (hG : ∀ k ≤ c, Subsingleton ((moore G).homology k)) :
    ∀ k ≤ c, Subsingleton ((moore (V F (U G))).homology k) := by
  intro k hk
  have h := isMooreConnected_eps_of_connected hF hG
  have : IsIso (HomologicalComplex.homologyMap
      ((normalizedMooreComplex (ModuleCat.{u} F)).map (eps G)) k) := h.isIso k (by omega)
  have := hG k hk
  exact ((ConcreteCategory.bijective_of_isIso (HomologicalComplex.homologyMap
    ((normalizedMooreComplex (ModuleCat.{u} F)).map (eps G)) k)).1).subsingleton

/-- `V (A_F Y)` is `c`-acyclic when `V Y` is (prime field), for any vertex `y₀`. -/
theorem moore_V_affine_vanishing {Y : SSet.{u}} (y₀ : Y _⦋0⦌) {c : ℕ}
    (hY : ∀ k ≤ c, Subsingleton ((moore (V F Y)).homology k)) :
    ∀ k ≤ c, Subsingleton ((moore (V F ((simplicialMonad F).obj Y))).homology k) := fun k hk =>
  subsingleton_homology_of_iso (Viso F (transl F Y y₀)) k (moore_VU_vanishing hF hY k hk)

/-- **The iterates `A_F^m X` stay `c`-acyclic** (prime field): if `H_k(N (V X)) = 0` for `k ≤ c`
then `H_k(N (V (A_F^m X))) = 0` for `k ≤ c`, for every `m`. -/
theorem moore_V_pw_vanishing {X : SSet.{u}} (x₀ : X _⦋0⦌) {c : ℕ}
    (hX : ∀ k ≤ c, Subsingleton ((moore (V F X)).homology k)) (m : ℕ) :
    ∀ k ≤ c, Subsingleton ((moore (V F (pw (simplicialMonad F) m X))).homology k) := by
  induction m with
  | zero => exact hX
  | succ m ih => exact moore_V_affine_vanishing hF (bp F X x₀ m (op ⦋0⦌)) ih

end Connected

/-! ### The first codegeneracy -/

section Codeg

variable (X : SSet.{u}) (x₀ : X _⦋0⦌)

/-- The linear structure of the affine resolution. -/
abbrev Lres : LinearStructure R (resolution (simplicialMonad R) X) := linearStructure R X x₀

lemma wordMap_σ_zero_succ (m : ℕ) :
    wordMap (simplicialMonad R) X (m + 1) (m + 1)
        ((SimplexCategory.σ (0 : Fin (m + 1))).toOrderHom ∘ Fin.succ)
        (monotone_comp_succ (SimplexCategory.σ (0 : Fin (m + 1))).toOrderHom.monotone) = 𝟙 _ := by
  rw [← wordMap_id (simplicialMonad R) X (m + 1)]
  exact wordMap_congr _ X (funext fun i => by simp [SimplexCategory.σ, SimplexCategory.mkHom]) _ _

/-- **The first codegeneracy is `flat`**: `s⁰ w = Σₐ wₐ a`. -/
lemma sL_zero_val (m : ℕ) (p : SimplexCategoryᵒᵖ) (x : ((Lres (R := R) X x₀).M (m + 1)).obj p) :
    ((Lres (R := R) X x₀).sL m 0 (Nat.succ_pos m) p x).1 = flat x.1 := by
  change flat (mapDomain ((wordMap (simplicialMonad R) X (m + 1) (m + 1)
    ((SimplexCategory.σ (0 : Fin (m + 1))).toOrderHom ∘ Fin.succ) _).app p) x.1) = flat x.1
  rw [wordMap_σ_zero_succ]
  exact congrArg flat mapDomain_id

/-- `Q₁ = ker s⁰ ⊆ M (m+1)`. -/
abbrev kerCodeg (m : ℕ) : SimplicialObject (ModuleCat.{u} R) :=
  kerObj ((Lres (R := R) X x₀).s m ⟨0, Nat.succ_pos m⟩)

lemma mem_kerCodeg_iff (m : ℕ) (p : SimplexCategoryᵒᵖ)
    (x : ((Lres (R := R) X x₀).M (m + 1)).obj p) :
    x ∈ LinearMap.ker (((Lres (R := R) X x₀).s m ⟨0, Nat.succ_pos m⟩).app p).hom ↔
      flat x.1 = 0 := by
  rw [LinearMap.mem_ker]
  constructor
  · intro h
    rw [← sL_zero_val X x₀ m p x]
    exact congrArg Subtype.val h
  · intro h
    apply Subtype.ext
    exact (sL_zero_val X x₀ m p x).trans h

/-- `N^{m+1} ⊆ ker s⁰`. -/
def normToKerCodeg (m : ℕ) : normS (Lres (R := R) X x₀) m ⟶ kerCodeg X x₀ m :=
  kerLift _ (normι _ m) fun p x =>
    ((mem_ker_matchingMapMod_iff _ m p x.1).1 x.2) 0 (Nat.succ_pos m)

lemma normToKerCodeg_comp (m : ℕ) :
    normToKerCodeg (R := R) X x₀ m ≫ kerι _ = normι _ m := rfl

/-! ### `ker s⁰ ≅ kerS (V (A^m X))` -/

lemma mapDomain_symm_mapDomain {α β : Type u} (e : α ≃ β) (w : α →₀ R) :
    mapDomain e.symm (mapDomain e w) = w := by
  rw [← mapDomain_comp, Equiv.symm_comp_self, mapDomain_id]

lemma mapDomain_mapDomain_symm {α β : Type u} (e : α ≃ β) (w : β →₀ R) :
    mapDomain e (mapDomain e.symm w) = w := by
  rw [← mapDomain_comp, Equiv.self_comp_symm, mapDomain_id]

lemma evalSum_mapDomain_transl {S : Type u} (P : S) (w : A R S →₀ R) :
    ((evalSum (mapDomain (translEquiv R P) w) : Vsub R S) : S →₀ R) =
      flat w - aug R w • single P 1 := by
  induction w using Finsupp.induction_linear with
  | zero => simp [evalSum_zero, flat, aug]
  | add v w hv hw =>
    rw [mapDomain_add, evalSum_add, Submodule.coe_add, hv, hw, flat_add, aug_add, add_smul]
    abel
  | single a c =>
    rw [mapDomain_single, evalSum_single, flat_single, aug_single, Submodule.coe_smul]
    change c • (a.1 - single P 1) = _
    rw [smul_sub]

variable {X x₀}

/-- The vertex `η^m(x₀)` of `A_R^m X`. -/
abbrev bv (m : ℕ) : (pw (simplicialMonad R) m X) _⦋0⦌ := bp R X x₀ m (op ⦋0⦌)

lemma aug_val_of_K {S : Type u} (a : ReducedFree.K (R := R) S) : aug R (a : S →₀ R) = 0 :=
  LinearMap.mem_ker.1 a.2

lemma mem_K_of_aug {S : Type u} {a : S →₀ R} (h : aug R a = 0) :
    a ∈ ReducedFree.K (R := R) S :=
  LinearMap.mem_ker.2 h

lemma mapDomain_comm {α β γ δ : Type u} (f : α → β) (g : β → δ) (f' : γ → δ) (g' : α → γ)
    (h : ∀ a, g (f a) = f' (g' a)) (w : α →₀ R) :
    mapDomain g (mapDomain f w) = mapDomain f' (mapDomain g' w) := by
  rw [← mapDomain_comp, ← mapDomain_comp]
  congr 1
  funext a
  exact h a

lemma evalSum_transl_eq_zero {S : Type u} (P : S) (w : A R S →₀ R) (h1 : aug R w = 0)
    (h2 : flat w = 0) : ((evalSum (mapDomain (translEquiv R P) w) : Vsub R S) : S →₀ R) = 0 := by
  rw [evalSum_mapDomain_transl, h1, h2, zero_smul, sub_zero]

lemma flat_transl_symm_eq_zero {S : Type u} (P : S) (v : Vsub R S →₀ R) (h0 : aug R v = 0)
    (hv : ((evalSum v : Vsub R S) : S →₀ R) = 0) :
    flat (mapDomain (translEquiv R P).symm v) = 0 := by
  have h := evalSum_mapDomain_transl P (mapDomain (translEquiv R P).symm v)
  rw [mapDomain_mapDomain_symm, aug_mapDomain, h0, zero_smul, sub_zero] at h
  rw [← h, hv]

/-- Degreewise, translation identifies `ker s⁰` with `kerS (V (A^m X))`. -/
def kerCodegEquiv (m : ℕ) (p : SimplexCategoryᵒᵖ) :
    (kerCodeg (R := R) X x₀ m).obj p ≃ₗ[R] (kerS (V R (pw (simplicialMonad R) m X))).obj p where
  toFun x := ⟨⟨mapDomain (translEquiv R (pt _ (bv (x₀ := x₀) m) p)) x.1.1,
      (mem_Vsub R _).2 ((aug_mapDomain R _ _).trans (aug_val_of_K x.1))⟩,
    LinearMap.mem_ker.2 (Subtype.ext (evalSum_transl_eq_zero _ _ (aug_val_of_K x.1)
      ((mem_kerCodeg_iff X x₀ m p x.1).1 x.2)))⟩
  invFun v := ⟨⟨mapDomain (translEquiv R (pt _ (bv (x₀ := x₀) m) p)).symm v.1.1,
      mem_K_of_aug ((aug_mapDomain R _ _).trans ((mem_Vsub R _).1 v.1.2))⟩,
    (mem_kerCodeg_iff X x₀ m p _).2 (flat_transl_symm_eq_zero _ _ ((mem_Vsub R _).1 v.1.2)
      (by have hv := LinearMap.mem_ker.1 v.2; exact congrArg Subtype.val hv))⟩
  map_add' x y := by
    apply Subtype.ext; apply Subtype.ext
    exact mapDomain_add
  map_smul' c x := by
    apply Subtype.ext; apply Subtype.ext
    exact mapDomain_smul c _
  left_inv x := by
    apply Subtype.ext; apply Subtype.ext
    exact mapDomain_symm_mapDomain _ x.1.1
  right_inv v := by
    apply Subtype.ext; apply Subtype.ext
    exact mapDomain_mapDomain_symm _ v.1.1

/-- **`ker s⁰ ≅ kerS (V (A_R^m X))`**: the kernel of the first codegeneracy of the affine
resolution at level `m+1` is the kernel of the linear algebra map of `V (A_R^m X)`. -/
def kerCodegIso (m : ℕ) :
    kerCodeg (R := R) X x₀ m ≅ kerS (V R (pw (simplicialMonad R) m X)) :=
  NatIso.ofComponents (fun p => (kerCodegEquiv m p).toModuleIso) fun {p p'} θ => by
    ext x
    apply Subtype.ext; apply Subtype.ext
    change mapDomain (translEquiv R _) (mapDomain (((simplicialMonad R).obj
        (pw (simplicialMonad R) m X)).map θ) x.1.1) =
      mapDomain ((U (V R (pw (simplicialMonad R) m X))).map θ)
        (mapDomain (translEquiv R _) x.1.1)
    exact mapDomain_comm _ _ _ _ (fun a => NatTrans.naturality_apply
      (transl R (pw (simplicialMonad R) m X) (bv (x₀ := x₀) m)).hom θ a) _

end Codeg

end StableAdams.ArithmeticFractureSquare.BKCompleteness.Normalized
