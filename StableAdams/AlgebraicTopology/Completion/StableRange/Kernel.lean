module

public import StableAdams.AlgebraicTopology.Completion.StableRange.Basic
public import StableAdams.AlgebraicTopology.Completion.AffineResolution.Connectivity
public import StableAdams.AlgebraicTopology.SimplicialModule.HomotopyGroup.MooreHomology
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar
import StableAdams.AlgebraicTopology.SimplicialModule.HomotopyGroup.Additive
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Connectivity of the algebra map is acyclicity of its kernel

For a simplicial `R`-module `G` (any commutative ring `R`), with `eps G : V (U G) ⟶ G` the linear
form of the algebra map and `kerS G = ker (eps G)`:

* `eps_surjective`: `H_k(eps G)` is surjective in every degree (split by `eta`);
* **`eps_injective_iff`**: `H_k(eps G)` is injective iff `H_k(N (kerS G)) = 0` (degree by degree);
* `isMooreConnected_eps_iff`: `eps G` is Moore-`n`-connected iff `H_k(kerS G) = 0` for `k < n`;
* **`isConnectedMap_a_iff`**: the algebra map `a : A_R (U G) ⟶ U G` is an `n`-connected map of Kan
  complexes (all vertices) iff `H_k(N (kerS G)) = 0` for all `k < n`.
-/

open CategoryTheory Opposite Simplicial AlgebraicTopology Finsupp

universe u

noncomputable section

namespace StableAdams.ArithmeticFractureSquare.BKCompleteness.StableRange

open StableAdams.ArithmeticFractureSquare.SimplicialModel StableAdams.ArithmeticFractureSquare.SimplicialModel.AffineFree StableAdams.ArithmeticFractureSquare.Affine
  StableAdams.ArithmeticFractureSquare.SimplicialModel.ModuleHomology SSet StableAdams.GammaSpaceHomotopyTheory KanCx

variable {R : Type u} [CommRing R]

/-- The homology map of a map of simplicial modules, on Moore homology. -/
abbrev HM {G H : SimplicialObject (ModuleCat.{u} R)} (f : G ⟶ H) (k : ℕ) :
    (moore G).homology k →ₗ[R] (moore H).homology k :=
  (HomologicalComplex.homologyMap ((normalizedMooreComplex (ModuleCat.{u} R)).map f) k).hom

/-! ### Zero classes -/

section Zero

variable {G : SimplicialObject (ModuleCat.{u} R)}

lemma cls_zero' {ι : Type*} {c : ComplexShape ι} (K : HomologicalComplex (ModuleCat.{u} R) c)
    (j : ι) (h : (K.d j (c.next j)).hom 0 = 0) : cls K j 0 h = 0 := by
  have e := cls_add K j 0 0 h h (by rw [add_zero]; exact h)
  rw [cls_congr K j (add_zero (0 : K.X j)) _ h] at e
  have e2 : cls K j 0 h + cls K j 0 h = cls K j 0 h + 0 := by rw [add_zero]; exact e.symm
  exact add_left_cancel e2

lemma clsOf_zero' {n : ℕ} (h : ∀ i : Fin (n + 2), (G.δ i).hom 0 = 0) : clsOf G 0 h = 0 := by
  unfold clsOf
  rw [cls_congr (moore G) (n + 1) ((mc_eq_iff G 0 _ 0).2 (map_zero _).symm) _
    (by rw [map_zero])]
  exact cls_zero' _ _ _

lemma clsOf₀_zero' : clsOf₀ G 0 = 0 := by
  unfold clsOf₀
  rw [cls_congr (moore G) 0 ((mc₀_eq_iff G 0 0).2 (map_zero _).symm) _ (by rw [map_zero])]
  exact cls_zero' _ _ _

lemma face_zero {n : ℕ} : ∀ i : Fin (n + 2), (G.δ i).hom (0 : G _⦋n + 1⦌) = 0 :=
  fun _ => map_zero _

lemma clsOf_eq_zero_iff {n : ℕ} (y : G _⦋n + 1⦌) (hy : ∀ i : Fin (n + 2), (G.δ i).hom y = 0) :
    clsOf G y hy = 0 ↔
      ∃ v : G _⦋n + 2⦌, (∀ i : Fin (n + 2), (G.δ i.succ).hom v = 0) ∧ (G.δ 0).hom v = y := by
  rw [← clsOf_zero' face_zero, clsOf_eq_iff]
  simp only [sub_zero]

lemma clsOf₀_eq_zero_iff (y : G _⦋0⦌) :
    clsOf₀ G y = 0 ↔ ∃ v : G _⦋1⦌, (G.δ 1).hom v = 0 ∧ (G.δ 0).hom v = y := by
  rw [← clsOf₀_zero', clsOf₀_eq_iff]
  simp only [sub_zero]

/-- Moore homology in degree `n + 1` vanishes iff every simplex with vanishing faces is the
zeroth face of a simplex whose other faces vanish. -/
lemma subsingleton_homology_succ_iff (n : ℕ) :
    Subsingleton ((moore G).homology (n + 1)) ↔
      ∀ (y : G _⦋n + 1⦌), (∀ i : Fin (n + 2), (G.δ i).hom y = 0) →
        ∃ v : G _⦋n + 2⦌, (∀ i : Fin (n + 2), (G.δ i.succ).hom v = 0) ∧ (G.δ 0).hom v = y := by
  constructor
  · intro hs y hy
    exact (clsOf_eq_zero_iff y hy).1 (Subsingleton.elim _ _)
  · intro h
    refine ⟨fun a b => ?_⟩
    obtain ⟨y, hy, rfl⟩ := clsOf_surjective a
    obtain ⟨y', hy', rfl⟩ := clsOf_surjective b
    rw [(clsOf_eq_zero_iff y hy).2 (h y hy), (clsOf_eq_zero_iff y' hy').2 (h y' hy')]

lemma subsingleton_homology_zero_iff :
    Subsingleton ((moore G).homology 0) ↔
      ∀ y : G _⦋0⦌, ∃ v : G _⦋1⦌, (G.δ 1).hom v = 0 ∧ (G.δ 0).hom v = y := by
  constructor
  · intro hs y
    exact (clsOf₀_eq_zero_iff y).1 (Subsingleton.elim _ _)
  · intro h
    refine ⟨fun a b => ?_⟩
    obtain ⟨y, rfl⟩ := clsOf₀_surjective a
    obtain ⟨y', rfl⟩ := clsOf₀_surjective b
    rw [(clsOf₀_eq_zero_iff y).2 (h y), (clsOf₀_eq_zero_iff y').2 (h y')]

end Zero

/-! ### Elementwise facts about `eps`, `eta` and the kernel -/

section Elements

variable (G : SimplicialObject (ModuleCat.{u} R))

lemma eps_δ {n : ℕ} (i : Fin (n + 2)) (u : (V R (U G)) _⦋n + 1⦌) :
    (G.δ i).hom (((eps G).app _).hom u) = ((eps G).app _).hom (((V R (U G)).δ i).hom u) := by
  have := congrArg (fun φ => φ.hom u) ((eps G).naturality (SimplexCategory.δ i).op)
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at this
  exact this.symm

lemma kerS_δ_val {n : ℕ} (i : Fin (n + 2)) (w : (kerS G) _⦋n + 1⦌) :
    (((kerS G).δ i).hom w).1 = ((V R (U G)).δ i).hom w.1 := rfl

/-- `u - eta (eps u)` lies in the kernel. -/
lemma sub_eta_mem {n : SimplexCategoryᵒᵖ} (u : (V R (U G)).obj n) :
    u - (eta G).app n (((eps G).app n).hom u) ∈ LinearMap.ker ((eps G).app n).hom := by
  rw [LinearMap.mem_ker, map_sub, eps_eta, sub_self]

/-- The projection `u ↦ u - eta (eps u)` to the kernel. -/
def toKer {n : SimplexCategoryᵒᵖ} (u : (V R (U G)).obj n) : (kerS G).obj n :=
  ⟨u - (eta G).app n (((eps G).app n).hom u), sub_eta_mem G u⟩

lemma toKer_δ {n : ℕ} (i : Fin (n + 2)) (u : (V R (U G)) _⦋n + 1⦌) :
    ((kerS G).δ i).hom (toKer G u) = toKer G (((V R (U G)).δ i).hom u) := by
  apply Subtype.ext
  rw [kerS_δ_val]
  change ((V R (U G)).δ i).hom (u - (eta G).app _ (((eps G).app _).hom u)) =
    ((V R (U G)).δ i).hom u - (eta G).app _ (((eps G).app _).hom (((V R (U G)).δ i).hom u))
  rw [map_sub, eta_δ, eps_δ]

lemma toKer_of_zero {n : SimplexCategoryᵒᵖ} : toKer G (0 : (V R (U G)).obj n) = 0 := by
  apply Subtype.ext
  change (0 : (V R (U G)).obj n) - (eta G).app n (((eps G).app n).hom 0) = 0
  rw [map_zero, eta_zero, sub_zero]

lemma toKer_val_of_mem {n : SimplexCategoryᵒᵖ} (u : (V R (U G)).obj n)
    (hu : ((eps G).app n).hom u = 0) : (toKer G u).1 = u := by
  change u - (eta G).app n (((eps G).app n).hom u) = u
  rw [hu, eta_zero, sub_zero]

end Elements

/-! ### Surjectivity -/

section Surj

variable (G : SimplicialObject (ModuleCat.{u} R))

theorem eps_surjective (k : ℕ) : Function.Surjective (HM (eps G) k) := by
  rcases k with _ | n
  · intro h
    obtain ⟨y, rfl⟩ := clsOf₀_surjective h
    refine ⟨clsOf₀ _ ((eta G).app _ y), ?_⟩
    rw [homologyMap_clsOf₀]
    exact congrArg (clsOf₀ G) (eps_eta G y)
  · intro h
    obtain ⟨y, hy, rfl⟩ := clsOf_surjective h
    have hy' : ∀ i : Fin (n + 2), ((V R (U G)).δ i).hom ((eta G).app _ y) = 0 := fun i => by
      rw [eta_δ, hy, eta_zero]
    refine ⟨clsOf _ _ hy', ?_⟩
    rw [homologyMap_clsOf _ _ _ (fun i => by rw [eps_eta]; exact hy i)]
    exact clsOf_congr (eps_eta G y) _ _

end Surj

/-! ### Injectivity versus the kernel -/

section Inj

variable (G : SimplicialObject (ModuleCat.{u} R))

theorem eps_injective_of_succ (n : ℕ) (hK : Subsingleton ((moore (kerS G)).homology (n + 1))) :
    Function.Injective (HM (eps G) (n + 1)) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro h hh
  obtain ⟨u, hu, rfl⟩ := clsOf_surjective h
  have hfu : ∀ i : Fin (n + 2), (G.δ i).hom (((eps G).app _).hom u) = 0 := fun i => by
    rw [eps_δ, hu, map_zero]
  rw [homologyMap_clsOf _ _ _ hfu, clsOf_eq_zero_iff] at hh
  obtain ⟨v, hv, hv0⟩ := hh
  have hz : ∀ i : Fin (n + 2), ((kerS G).δ i).hom (toKer G u) = 0 := fun i => by
    rw [toKer_δ, hu, toKer_of_zero]
  obtain ⟨w, hw, hw0⟩ := (subsingleton_homology_succ_iff n).1 hK _ hz
  rw [clsOf_eq_zero_iff]
  refine ⟨w.1 + (eta G).app _ v, fun i => ?_, ?_⟩
  · rw [map_add, eta_δ, hv i, eta_zero, add_zero, ← kerS_δ_val, hw i]; rfl
  · rw [map_add, eta_δ, hv0, ← kerS_δ_val, hw0]
    exact sub_add_cancel _ _

theorem eps_injective_of_zero (hK : Subsingleton ((moore (kerS G)).homology 0)) :
    Function.Injective (HM (eps G) 0) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro h hh
  obtain ⟨u, rfl⟩ := clsOf₀_surjective h
  rw [homologyMap_clsOf₀, clsOf₀_eq_zero_iff] at hh
  obtain ⟨v, hv, hv0⟩ := hh
  obtain ⟨w, hw, hw0⟩ := subsingleton_homology_zero_iff.1 hK (toKer G u)
  rw [clsOf₀_eq_zero_iff]
  refine ⟨w.1 + (eta G).app _ v, ?_, ?_⟩
  · rw [map_add, eta_δ, hv, eta_zero, add_zero, ← kerS_δ_val, hw]; rfl
  · rw [map_add, eta_δ, hv0, ← kerS_δ_val, hw0]
    exact sub_add_cancel _ _

theorem subsingleton_of_eps_injective_succ (n : ℕ)
    (hinj : Function.Injective (HM (eps G) (n + 1))) :
    Subsingleton ((moore (kerS G)).homology (n + 1)) := by
  refine (subsingleton_homology_succ_iff n).2 fun y hy => ?_
  have hy' : ∀ i : Fin (n + 2), ((V R (U G)).δ i).hom y.1 = 0 := fun i => by
    rw [← kerS_δ_val, hy i]; rfl
  have hfy : ∀ i : Fin (n + 2), (G.δ i).hom (((eps G).app _).hom y.1) = 0 := fun i => by
    rw [eps_δ, hy' i, map_zero]
  have h0 : HM (eps G) (n + 1) (clsOf _ y.1 hy') = HM (eps G) (n + 1) 0 := by
    rw [map_zero, homologyMap_clsOf _ _ _ hfy]
    rw [clsOf_congr (LinearMap.mem_ker.1 y.2) hfy face_zero]
    exact clsOf_zero' _
  obtain ⟨v, hv, hv0⟩ := (clsOf_eq_zero_iff _ hy').1 (hinj h0)
  refine ⟨toKer G v, fun i => ?_, ?_⟩
  · rw [toKer_δ, hv i, toKer_of_zero]
  · rw [toKer_δ, hv0]
    exact Subtype.ext (toKer_val_of_mem G _ y.2)

theorem subsingleton_of_eps_injective_zero (hinj : Function.Injective (HM (eps G) 0)) :
    Subsingleton ((moore (kerS G)).homology 0) := by
  refine subsingleton_homology_zero_iff.2 fun y => ?_
  have h0 : HM (eps G) 0 (clsOf₀ _ y.1) = HM (eps G) 0 0 := by
    rw [map_zero, homologyMap_clsOf₀, LinearMap.mem_ker.1 y.2]
    exact clsOf₀_zero'
  obtain ⟨v, hv, hv0⟩ := (clsOf₀_eq_zero_iff _).1 (hinj h0)
  refine ⟨toKer G v, ?_, ?_⟩
  · rw [toKer_δ, hv, toKer_of_zero]
  · rw [toKer_δ, hv0]
    exact Subtype.ext (toKer_val_of_mem G _ y.2)

/-- **`H_k(eps)` is injective iff the kernel is acyclic in degree `k`.** -/
theorem eps_injective_iff (k : ℕ) :
    Function.Injective (HM (eps G) k) ↔ Subsingleton ((moore (kerS G)).homology k) := by
  rcases k with _ | n
  · exact ⟨subsingleton_of_eps_injective_zero G, eps_injective_of_zero G⟩
  · exact ⟨subsingleton_of_eps_injective_succ G n, eps_injective_of_succ G n⟩

/-- `eps G` is Moore-`n`-connected iff `H_k(N (kerS G)) = 0` for all `k < n`. -/
theorem isMooreConnected_eps_iff (n : ℕ) :
    IsMooreConnected n (eps G) ↔ ∀ k < n, Subsingleton ((moore (kerS G)).homology k) := by
  constructor
  · intro h k hk
    have := h.isIso k hk
    exact (eps_injective_iff G k).1 (ConcreteCategory.bijective_of_isIso _).1
  · intro h
    refine ⟨fun k hk => (ConcreteCategory.isIso_iff_bijective _).2
      ⟨(eps_injective_iff G k).2 (h k hk), eps_surjective G k⟩,
      (ModuleCat.epi_iff_surjective _).2 (eps_surjective G n)⟩

end Inj

/-! ### The algebra map -/

section Algebra

variable (G : SimplicialObject (ModuleCat.{u} R))

/-- The algebra map `a = (moduleAlgebra G).a`, with its source and target spelled out. -/
abbrev aMap : (simplicialMonad R).obj (U G) ⟶ U G := (moduleAlgebra G).a

lemma aMap_eq : aMap G = (transl R (U G) (zeroV G)).hom ≫ Umap (eps G) := a_eq G

lemma transl_inv_a : (transl R (U G) (zeroV G)).inv ≫ aMap G = Umap (eps G) := by
  rw [aMap_eq, Iso.inv_hom_id_assoc]

/-- **The algebra map `a : A_R (U G) ⟶ U G` is `n`-connected (at every vertex) iff the kernel
`kerS G` of its linear form has vanishing Moore homology in degrees `< n`.** -/
theorem isConnectedMap_a_iff (n : ℕ) :
    letI := kanComplex_affine R (zeroV G)
    IsConnectedMap n (aMap G) ↔
      ∀ k < n, Subsingleton ((moore (kerS G)).homology k) := by
  let _ := kanComplex_affine R (zeroV G)
  rw [← isMooreConnected_eps_iff]
  constructor
  · intro h
    refine isMooreConnected_of_isConnectedMap_Umap _ ?_
    exact isConnectedMap_conj _ _ (transl R (U G) (zeroV G)).symm (Iso.refl _)
      (by rw [Iso.symm_hom, Iso.refl_hom, Category.comp_id, transl_inv_a]) h
  · intro h
    exact isConnectedMap_conj _ _ (transl R (U G) (zeroV G)) (Iso.refl _)
      (by rw [Iso.refl_hom, Category.comp_id, aMap_eq]) (isConnectedMap_Umap _ h)

end Algebra

end StableAdams.ArithmeticFractureSquare.BKCompleteness.StableRange
