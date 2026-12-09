module

public import StableAdams.AlgebraicTopology.SimplexCategory.Surjection
public import StableAdams.AlgebraicTopology.Completion.NormalizedConnectivity.FirstCodegeneracy
public import StableAdams.AlgebraicTopology.Completion.NormalizedConnectivity.CrossEffectIdempotent
import Mathlib.Tactic.Lemma
import StableAdams.AlgebraicTopology.GammaSpace.FinitePointedSet.Basic
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Dual Dold–Kan coordinates for the affine resolution

For the affine resolution of `(X, x₀)` with its linear structure `L = Lres X x₀` (levels
`M m = KMod R (A_R^m X)`):

* `lw f`: the linear structure map of a monotone `f : [a] → [b]` with `f 0 = 0`
  (`AffineResolution.linWord`); `lw_comp`, `lw_id`; the codegeneracy `sⁱ` is `lw σᵢ`;
* `Nk k`: the normalized pieces (`Nk 0 = M 0`, `Nk (k+1) = normS L k = N^{k+1}`), with the
  dual Dold–Kan projection `πk` and inclusion `ιk`;
* **`Θ m : M m ⟶ ∏_{τ : [m] ↠ [k]} Nk k`**, `x ↦ (πk (lw τ x))_τ`, and
  `Θ_s`: `Θ_n (sʲ x) σ = Θ_{n+1} x (σ ∘ σ_j)` (codegeneracies act by reindexing coordinates);
* **`Θ_injective`, `Θ_surjective`**, hence **`Θiso m : M m ≅ ∏_τ Nk k_τ`** (the dual Dold–Kan
  decomposition of every level), proved by induction on `m` with the matching section
  `secAux` of the linear structure.
-/

open CategoryTheory Opposite Simplicial AlgebraicTopology Finsupp

universe u

noncomputable section

namespace StableAdams.ArithmeticFractureSquare.BKCompleteness.GrowthGen

open StableAdams.ArithmeticFractureSquare.Reedy StableAdams.ArithmeticFractureSquare.Reedy.AffineResolution StableAdams.ArithmeticFractureSquare.SimplicialModel
  StableAdams.ArithmeticFractureSquare.SimplicialModel.AffineFree StableAdams.ArithmeticFractureSquare.Affine StableAdams.ArithmeticFractureSquare.MonadResolution
  StableAdams.ArithmeticFractureSquare.BKCompleteness.StableRange StableAdams.ArithmeticFractureSquare.BKCompleteness.Normalized

variable {R : Type u} [CommRing R] (X : SSet.{u}) (x₀ : X _⦋0⦌)

lemma natApply {G H : SimplicialObject (ModuleCat.{u} R)} (f : G ⟶ H)
    {p p' : SimplexCategoryᵒᵖ} (θ : p ⟶ p') (x : G.obj p) :
    (f.app p').hom ((G.map θ).hom x) = (H.map θ).hom ((f.app p).hom x) :=
  congrArg (fun t => t.hom x) (f.naturality θ)

/-! ### Linear structure maps -/

/-- The linear structure map of a monotone `f : [a] → [b]`. -/
abbrev lw {a b : ℕ} (f : Fin (a + 1) → Fin (b + 1)) (hf : Monotone f) :
    (Lres (R := R) X x₀).M a ⟶ (Lres (R := R) X x₀).M b := linWord R X f hf

lemma lw_E {a b : ℕ} (f : Fin (a + 1) → Fin (b + 1)) (hf : Monotone f) (h0 : f 0 = 0)
    (p : SimplexCategoryᵒᵖ) (x : ((Lres (R := R) X x₀).M a).obj p) :
    (Lres (R := R) X x₀).E b p (((lw X x₀ f hf).app p).hom x) =
      (wordMap (simplicialMonad R) X (a + 1) (b + 1) f hf).app p
        ((Lres (R := R) X x₀).E a p x) :=
  congrArg (fun t => t.app p x) (linWord_comm R X x₀ f hf h0)

lemma lw_comp {a b c : ℕ} (f : Fin (a + 1) → Fin (b + 1)) (g : Fin (b + 1) → Fin (c + 1))
    (hf : Monotone f) (hg : Monotone g) (hf0 : f 0 = 0) (hg0 : g 0 = 0) :
    lw (R := R) X x₀ f hf ≫ lw X x₀ g hg = lw X x₀ (g ∘ f) (hg.comp hf) := by
  apply NatTrans.ext; funext p
  apply ModuleCat.hom_ext; apply LinearMap.ext; intro x
  apply (Lres (R := R) X x₀).E_injective c p
  change (Lres (R := R) X x₀).E c p (((lw X x₀ g hg).app p).hom
    (((lw X x₀ f hf).app p).hom x)) = _
  rw [lw_E X x₀ g hg hg0, lw_E X x₀ f hf hf0, lw_E X x₀ (g ∘ f) _ (by simp [hf0, hg0])]
  exact (congrArg (fun t => t.app p ((Lres (R := R) X x₀).E a p x))
    (wordMap_comp (simplicialMonad R) X f g hf hg))

lemma lw_id (a : ℕ) : lw (R := R) X x₀ (id : Fin (a + 1) → Fin (a + 1)) monotone_id = 𝟙 _ := by
  apply NatTrans.ext; funext p
  apply ModuleCat.hom_ext; apply LinearMap.ext; intro x
  apply (Lres (R := R) X x₀).E_injective a p
  rw [lw_E X x₀ _ _ rfl, wordMap_id]
  rfl

lemma s_eq_lw (n : ℕ) (i : Fin (n + 1)) :
    (Lres (R := R) X x₀).s n i =
      lw X x₀ (SimplexCategory.σ i).toOrderHom (SimplexCategory.σ i).toOrderHom.monotone := rfl

lemma σ_zero {n : ℕ} (i : Fin (n + 1)) : (SimplexCategory.σ i).toOrderHom 0 = 0 :=
  Fin.ext (by rw [σ_apply_val]; simp)

/-! ### The normalized pieces -/

/-- `Nk 0 = M 0`, `Nk (k+1) = N^{k+1} = normS L k`. -/
def Nk (k : ℕ) : SimplicialObject (ModuleCat.{u} R) :=
  match k with
  | 0 => (Lres (R := R) X x₀).M 0
  | k + 1 => normS (Lres (R := R) X x₀) k

/-- The dual Dold–Kan projection `M k ⟶ Nk k`. -/
def πk (k : ℕ) : (Lres (R := R) X x₀).M k ⟶ Nk (R := R) X x₀ k :=
  match k with
  | 0 => 𝟙 _
  | k + 1 => normProj (Lres (R := R) X x₀) k

/-- The inclusion `Nk k ⟶ M k`. -/
def ιk (k : ℕ) : Nk (R := R) X x₀ k ⟶ (Lres (R := R) X x₀).M k :=
  match k with
  | 0 => 𝟙 _
  | k + 1 => normι (Lres (R := R) X x₀) k

lemma ιk_πk (k : ℕ) : ιk (R := R) X x₀ k ≫ πk X x₀ k = 𝟙 _ := by
  cases k with
  | zero => exact Category.id_comp _
  | succ k => exact normι_normProj _ k

lemma πk_ιk_apply (k : ℕ) (p : SimplexCategoryᵒᵖ) (v : (Nk (R := R) X x₀ k).obj p) :
    ((πk X x₀ k).app p).hom (((ιk X x₀ k).app p).hom v) = v :=
  congrArg (fun t => (t.app p).hom v) (ιk_πk X x₀ k)

lemma ιk_πk_of_mem (k : ℕ) (p : SimplexCategoryᵒᵖ) (x : ((Lres (R := R) X x₀).M (k + 1)).obj p)
    (hx : ∀ i (hi : i < k + 1), (Lres (R := R) X x₀).sL k i hi p x = 0) :
    ((ιk X x₀ (k + 1)).app p).hom (((πk X x₀ (k + 1)).app p).hom x) = x :=
  projAux_of_mem _ k p x hx (k + 1)

lemma sL_ιk (k : ℕ) (p : SimplexCategoryᵒᵖ) (v : (Nk (R := R) X x₀ (k + 1)).obj p) (i : ℕ)
    (hi : i < k + 1) : (Lres (R := R) X x₀).sL k i hi p (((ιk X x₀ (k + 1)).app p).hom v) = 0 :=
  ((mem_ker_matchingMapMod_iff _ k p v.1).1 v.2) i hi

/-! ### The coordinates -/

/-- The product `∏_{τ : [m] ↠ [k]} Nk k`. -/
abbrev Ecoord (m : ℕ) : SimplicialObject (ModuleCat.{u} R) :=
  piS (fun τ : Surj m => Nk (R := R) X x₀ τ.k)

/-- **The dual Dold–Kan coordinates** `Θ m : M m ⟶ ∏_τ Nk k_τ`, `x ↦ (πk (lw τ x))_τ`. -/
def Θ (m : ℕ) : (Lres (R := R) X x₀).M m ⟶ Ecoord (R := R) X x₀ m where
  app p := ModuleCat.ofHom (LinearMap.pi fun τ : Surj m =>
    ((πk X x₀ τ.k).app p).hom ∘ₗ ((lw X x₀ τ.f τ.mono).app p).hom)
  naturality p p' θ := by
    ext x : 2
    funext τ
    change ((πk X x₀ τ.k).app p').hom (((lw X x₀ τ.f τ.mono).app p').hom
        ((((Lres (R := R) X x₀).M m).map θ).hom x)) =
      ((Nk X x₀ τ.k).map θ).hom (((πk X x₀ τ.k).app p).hom (((lw X x₀ τ.f τ.mono).app p).hom x))
    rw [natApply, natApply]

lemma Θ_apply (m : ℕ) (p : SimplexCategoryᵒᵖ) (x : ((Lres (R := R) X x₀).M m).obj p)
    (τ : Surj m) : ((Θ X x₀ m).app p).hom x τ =
      ((πk X x₀ τ.k).app p).hom (((lw X x₀ τ.f τ.mono).app p).hom x) := rfl

/-- **Codegeneracies reindex the coordinates**: `Θ_n (sʲ x) σ = Θ_{n+1} x (σ ∘ σ_j)`. -/
lemma Θ_s (n : ℕ) (j : Fin (n + 1)) (p : SimplexCategoryᵒᵖ)
    (x : ((Lres (R := R) X x₀).M (n + 1)).obj p) (σ : Surj n) :
    ((Θ X x₀ n).app p).hom ((((Lres (R := R) X x₀).s n j).app p).hom x) σ =
      ((Θ X x₀ (n + 1)).app p).hom x (σ.comp j) := by
  rw [Θ_apply, Θ_apply]
  congr 1
  rw [s_eq_lw]
  exact congrArg (fun t => (t.app p).hom x)
    (lw_comp X x₀ _ σ.f _ σ.mono (σ_zero j) σ.f_zero)

lemma Θ_idS (m : ℕ) (p : SimplexCategoryᵒᵖ) (x : ((Lres (R := R) X x₀).M m).obj p) :
    ((Θ X x₀ m).app p).hom x (Surj.idS m) = ((πk X x₀ m).app p).hom x := by
  rw [Θ_apply]
  congr 1
  exact congrArg (fun t => (t.app p).hom x) (lw_id X x₀ m)

lemma Surj.eq_idS_zero (τ : Surj 0) : τ = Surj.idS 0 := by
  obtain ⟨k, f, mono, surj⟩ := τ
  have hk : k = 0 := by have := Surj.k_le ⟨k, f, mono, surj⟩; simpa using this
  subst hk
  have : f = id := funext fun i => Subsingleton.elim _ _
  subst this
  rfl

/-- **Injectivity of the coordinates.** -/
theorem Θ_injective (m : ℕ) (p : SimplexCategoryᵒᵖ) :
    Function.Injective ((Θ (R := R) X x₀ m).app p).hom := by
  induction m with
  | zero =>
    intro x y h
    have := congrFun h (Surj.idS 0)
    rwa [Θ_idS, Θ_idS] at this
  | succ n ih =>
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro x hx
    have hs : ∀ j : Fin (n + 1), (((Lres (R := R) X x₀).s n j).app p).hom x = 0 := by
      intro j
      apply ih
      rw [map_zero]
      funext σ
      rw [Θ_s, hx]
      rfl
    have hmem : ∀ i (hi : i < n + 1), (Lres (R := R) X x₀).sL n i hi p x = 0 :=
      fun i hi => hs ⟨i, hi⟩
    rw [← ιk_πk_of_mem X x₀ n p x hmem, ← Θ_idS, hx]
    exact map_zero _

lemma comp_comp_eq {k : ℕ} (ρ : Surj k) (i j : ℕ) (hij : i < j) (hj : j < k + 2) :
    (ρ.comp ⟨i, by omega⟩).comp ⟨j, hj⟩ = (ρ.comp ⟨j - 1, by omega⟩).comp ⟨i, by omega⟩ := by
  ext
  · rfl
  · apply heq_of_eq
    funext x
    change ρ.f ((SimplexCategory.σ (⟨i, _⟩ : Fin (k + 1))).toOrderHom
        ((SimplexCategory.σ (⟨j, hj⟩ : Fin (k + 2))).toOrderHom x)) =
      ρ.f ((SimplexCategory.σ (⟨j - 1, _⟩ : Fin (k + 1))).toOrderHom
        ((SimplexCategory.σ (⟨i, _⟩ : Fin (k + 2))).toOrderHom x))
    have := congrArg (fun φ => φ.toOrderHom x) (σ_comp_σ_lt k i j hij hj)
    simp only [SimplexCategory.comp_toOrderHom, OrderHom.comp_coe, Function.comp_apply] at this
    rw [this]

/-- **Surjectivity of the coordinates.** -/
theorem Θ_surjective (m : ℕ) (p : SimplexCategoryᵒᵖ) :
    Function.Surjective ((Θ (R := R) X x₀ m).app p).hom := by
  induction m with
  | zero =>
    intro y
    refine ⟨y (Surj.idS 0), ?_⟩
    funext τ
    obtain rfl := Surj.eq_idS_zero τ
    exact (Θ_idS X x₀ 0 p (y (Surj.idS 0))).trans rfl
  | succ n ih =>
    intro y
    choose xs hxs using fun j : Fin (n + 1) => ih (fun σ : Surj n => y (σ.comp j))
    have hmatch : xs ∈ (Lres (R := R) X x₀).matchingSub n p := by
      rcases n with _ | k
      · exact Submodule.mem_top
      · rw [LinearStructure.mem_matchingSub_succ]
        intro i j hij hj
        apply Θ_injective X x₀ k p
        funext ρ
        change ((Θ X x₀ k).app p).hom (((Lres (R := R) X x₀).s k ⟨i, by omega⟩).app p |>.hom
            (xs ⟨j, hj⟩)) ρ = ((Θ X x₀ k).app p).hom (((Lres (R := R) X x₀).s k
              ⟨j - 1, by omega⟩).app p |>.hom (xs ⟨i, by omega⟩)) ρ
        rw [Θ_s, Θ_s, hxs, hxs]
        exact eq_of_heq (congr_arg_heq y (comp_comp_eq ρ i j hij hj))
    set z := (Lres (R := R) X x₀).secAux n p xs (n + 1) with hz_def
    have hz : ∀ j (hj : j < n + 1), (Lres (R := R) X x₀).sL n j hj p z = xs ⟨j, hj⟩ :=
      fun j hj => (Lres (R := R) X x₀).secAux_spec n p xs hmatch (n + 1) le_rfl j hj
    set x := z - ((ιk X x₀ (n + 1)).app p).hom (((πk X x₀ (n + 1)).app p).hom z) +
      ((ιk X x₀ (n + 1)).app p).hom (y (Surj.idS (n + 1))) with hx_def
    have hsx : ∀ j : Fin (n + 1), (((Lres (R := R) X x₀).s n j).app p).hom x = xs j := by
      intro j
      have h1 := sL_ιk X x₀ n p (((πk X x₀ (n + 1)).app p).hom z) j.val j.isLt
      have h2 := sL_ιk X x₀ n p (y (Surj.idS (n + 1))) j.val j.isLt
      have h3 := hz j.val j.isLt
      simp only [LinearStructure.sL] at h1 h2 h3
      rw [hx_def, map_add, map_sub, h1, h2, h3, sub_zero, add_zero]
    refine ⟨x, ?_⟩
    funext τ
    by_cases hτ : ∃ j, τ ∈ Dset j
    · obtain ⟨j, hj⟩ := hτ
      obtain ⟨σ, rfl⟩ : ∃ σ : Surj n, σ.comp j = τ := ⟨_, comp_restrict τ j hj⟩
      rw [← Θ_s, hsx, hxs]
    · push Not at hτ
      obtain rfl := eq_idS_of_forall_not_mem τ hτ
      rw [Θ_idS, hx_def, map_add, map_sub, πk_ιk_apply, πk_ιk_apply X x₀ (n + 1) p
        (y (Surj.idS (n + 1))), sub_self]
      exact zero_add _

/-- **The dual Dold–Kan decomposition** `M m ≅ ∏_{τ : [m] ↠ [k]} Nk k`. -/
def Θiso (m : ℕ) : (Lres (R := R) X x₀).M m ≅ Ecoord (R := R) X x₀ m :=
  NatIso.ofComponents (fun p => (LinearEquiv.ofBijective ((Θ X x₀ m).app p).hom
    ⟨Θ_injective X x₀ m p, Θ_surjective X x₀ m p⟩).toModuleIso) fun θ => (Θ X x₀ m).naturality θ

lemma Θiso_hom (m : ℕ) : (Θiso (R := R) X x₀ m).hom = Θ X x₀ m := rfl

end StableAdams.ArithmeticFractureSquare.BKCompleteness.GrowthGen
