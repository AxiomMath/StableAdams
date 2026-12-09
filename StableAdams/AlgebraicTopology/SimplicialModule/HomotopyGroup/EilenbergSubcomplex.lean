module

public import StableAdams.AlgebraicTopology.Completion.StableRange.Kernel
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.Linter.HaveILetI
import Mathlib.Tactic.TypeStar
import StableAdams.AlgebraicTopology.Completion.StableRange.MinimalKernel
import StableAdams.AlgebraicTopology.SimplicialSet.Homology.QuasiIso.WeakEquivalence
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The Eilenberg subcomplex and transfer of connectivity along quasi-isomorphisms

For a simplicial `R`-module `G` and `c : ℕ`:

* `eil G c ⊆ G` is the simplicial submodule of simplices all of whose iterated faces of dimension
  `≤ c` vanish (`G.map θ.op x = 0` for every `θ : Δ ⟶ ⦋n⦌` with `Δ.len ≤ c`); `(eil G c)_j = 0`
  for `j ≤ c` (`eil_trivial`);
* **`quasiIso_eilι`**: if `H_k(N G) = 0` for all `k ≤ c` then the inclusion `eil G c ⟶ G` is a
  Moore quasi-isomorphism;
* **`isMooreConnected_eps_of_quasiIso`**: Moore connectivity of the linear algebra map `eps` is
  transported along a quasi-isomorphism `G' ⟶ G` of simplicial modules (through `A_R` preserving
  homology equivalences: `mooreHomology_Vmap`).
-/

open CategoryTheory Opposite Simplicial AlgebraicTopology Finsupp

universe u

noncomputable section

namespace StableAdams.ArithmeticFractureSquare.BKCompleteness.StableRange

open StableAdams.ArithmeticFractureSquare.SimplicialModel StableAdams.ArithmeticFractureSquare.SimplicialModel.AffineFree StableAdams.ArithmeticFractureSquare.Affine
  StableAdams.ArithmeticFractureSquare.SimplicialModel.ModuleHomology StableAdams.GammaSpaceHomotopyTheory

variable {R : Type u} [CommRing R] (G : SimplicialObject (ModuleCat.{u} R)) (c : ℕ)

/-! ### The subcomplex -/

/-- Simplices whose iterated faces of dimension `≤ c` all vanish. -/
def eilS (n : SimplexCategoryᵒᵖ) : Submodule R (G.obj n) where
  carrier := {x | ∀ (Δ : SimplexCategory) (θ : Δ ⟶ n.unop), Δ.len ≤ c → (G.map θ.op).hom x = 0}
  add_mem' {a b} ha hb Δ θ h := by rw [map_add, ha Δ θ h, hb Δ θ h, add_zero]
  zero_mem' Δ θ h := map_zero _
  smul_mem' r x hx Δ θ h := by
    change (G.map θ.op).hom (r • x) = 0
    rw [map_smul, hx Δ θ h, smul_zero]

lemma eilS_stable {m n : SimplexCategoryᵒᵖ} (φ : m ⟶ n) (x : G.obj m) (hx : x ∈ eilS G c m) :
    (G.map φ).hom x ∈ eilS G c n := by
  intro Δ θ h
  have e : (G.map θ.op).hom ((G.map φ).hom x) = (G.map (θ ≫ φ.unop).op).hom x := by
    rw [op_comp, Quiver.Hom.op_unop, G.map_comp]; rfl
  rw [e]
  exact hx Δ _ h

/-- **The Eilenberg subcomplex** `eil G c`. -/
def eil : SimplicialObject (ModuleCat.{u} R) := subObj G (eilS G c) (eilS_stable G c)

/-- The inclusion `eil G c ⟶ G`. -/
def eilι : eil G c ⟶ G := subι G (eilS G c) (eilS_stable G c)

lemma eil_trivial {j : ℕ} (hj : j ≤ c) (x : (eil G c) _⦋j⦌) : x = 0 := by
  apply Subtype.ext
  have := x.2 ⦋j⦌ (𝟙 _) hj
  rw [op_id, G.map_id] at this
  exact this

/-- A map into `⦋n + 1⦌` from a simplex of dimension `≤ n` factors through a face. -/
lemma exists_δ_factor {n : ℕ} {Δ : SimplexCategory} (θ : Δ ⟶ ⦋n + 1⦌) (h : Δ.len ≤ n) :
    ∃ (i : Fin (n + 2)) (θ' : Δ ⟶ ⦋n⦌), θ = θ' ≫ SimplexCategory.δ i := by
  refine SimplexCategory.eq_comp_δ_of_not_surjective θ fun hs => ?_
  have := Fintype.card_le_of_surjective _ hs
  simp only [Fintype.card_fin, SimplexCategory.len_mk] at this
  omega

lemma map_factor {n : ℕ} {Δ : SimplexCategory} (θ' : Δ ⟶ ⦋n⦌) (i : Fin (n + 2))
    (x : G _⦋n + 1⦌) :
    (G.map (θ' ≫ SimplexCategory.δ i).op).hom x = (G.map θ'.op).hom ((G.δ i).hom x) := by
  rw [op_comp, G.map_comp]; rfl

lemma mem_eilS_of_faces {n : ℕ} (hn : c ≤ n) (y : G _⦋n + 1⦌)
    (hy : ∀ i : Fin (n + 2), (G.δ i).hom y = 0) : y ∈ eilS G c (op ⦋n + 1⦌) := by
  intro Δ θ h
  obtain ⟨i, θ', rfl⟩ := exists_δ_factor θ (h.trans hn)
  rw [map_factor, hy i, map_zero]

/-! ### The inclusion is a quasi-isomorphism -/

variable {G c}

lemma bijective_of_subsingleton {A B : Type*} [Zero A] [Zero B] [Subsingleton A] [Subsingleton B]
    (f : A → B) : Function.Bijective f :=
  ⟨fun _ _ _ => Subsingleton.elim _ _, fun _ => ⟨0, Subsingleton.elim _ _⟩⟩

theorem bijective_homology_eilι (hG : ∀ k ≤ c, Subsingleton ((moore G).homology k)) (k : ℕ) :
    Function.Bijective (HM (eilι G c) k) := by
  rcases Nat.lt_or_ge c k with hk | hk
  · obtain ⟨n, rfl⟩ : ∃ n, k = n + 1 := ⟨k - 1, by omega⟩
    have hn : c ≤ n := by omega
    refine ⟨?_, ?_⟩
    · rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
      intro h hh
      obtain ⟨y, hy, rfl⟩ := clsOf_surjective h
      have hy' : ∀ i : Fin (n + 2), (G.δ i).hom ((eilι G c).app _ |>.hom y) = 0 := fun i =>
        congrArg Subtype.val (hy i)
      rw [homologyMap_clsOf _ _ _ hy', clsOf_eq_zero_iff] at hh
      obtain ⟨v, hv, hv0⟩ := hh
      have hvm : v ∈ eilS G c (op ⦋n + 2⦌) := by
        intro Δ θ h
        obtain ⟨i, θ', rfl⟩ := exists_δ_factor θ (by omega)
        rw [map_factor]
        refine Fin.cases ?_ (fun j => ?_) i
        · rw [hv0]; exact y.2 Δ θ' h
        · rw [hv j, map_zero]
      rw [clsOf_eq_zero_iff]
      exact ⟨⟨v, hvm⟩, fun i => Subtype.ext (hv i), Subtype.ext hv0⟩
    · intro h
      obtain ⟨y, hy, rfl⟩ := clsOf_surjective h
      let y' : (eil G c) _⦋n + 1⦌ := ⟨y, mem_eilS_of_faces G c hn y hy⟩
      have hy' : ∀ i : Fin (n + 2), ((eil G c).δ i).hom y' = 0 := fun i => Subtype.ext (hy i)
      exact ⟨clsOf _ y' hy', by rw [homologyMap_clsOf _ _ _ hy]; rfl⟩
  · have : Subsingleton ((moore (eil G c)).homology k) :=
      homology_subsingleton_of_X k (moore_X_subsingleton k
        ⟨fun a b => (eil_trivial G c hk a).trans (eil_trivial G c hk b).symm⟩)
    have := hG k hk
    exact bijective_of_subsingleton _

/-- **The Eilenberg subcomplex of a `c`-connected simplicial module is quasi-isomorphic to it.** -/
theorem quasiIso_eilι (hG : ∀ k ≤ c, Subsingleton ((moore G).homology k)) :
    QuasiIso ((normalizedMooreComplex (ModuleCat.{u} R)).map (eilι G c)) :=
  ⟨fun k => (quasiIsoAt_iff_isIso_homologyMap _ k).2
    ((ConcreteCategory.isIso_iff_bijective _).2 (bijective_homology_eilι hG k))⟩

/-! ### Transfer along quasi-isomorphisms -/

/-- **Transfer.** If `f : G' ⟶ G` is a Moore quasi-isomorphism and `eps G'` is Moore-`n`-connected,
so is `eps G`. -/
theorem isMooreConnected_eps_of_quasiIso {G' : SimplicialObject (ModuleCat.{u} R)} (f : G' ⟶ G)
    (hf : QuasiIso ((normalizedMooreComplex (ModuleCat.{u} R)).map f)) (n : ℕ)
    (h : IsMooreConnected n (eps G')) : IsMooreConnected n (eps G) := by
  have hW : SSetW.IsWeakEquivalence (Umap f) := isWeakEquivalence_of_quasiIso f
  have hq := quasiIso_chainComplexMap_of_weakEquivalence (Umap f) hW R
  have hH : ∀ k, IsIso (SSet.homologyMap (Umap f) (ModuleCat.of R R) k) := fun k =>
    (quasiIsoAt_iff_isIso_homologyMap _ k).1 (hq.quasiIsoAt k)
  have hV : ∀ k, IsIso (HomologicalComplex.homologyMap
      ((normalizedMooreComplex (ModuleCat.{u} R)).map (Vmap R (Umap f))) k) := fun k =>
    (mooreHomology_Vmap R (Umap f) (x₀ := zeroV G') rfl k).1 (hH k)
  have hF : ∀ k, IsIso (HomologicalComplex.homologyMap
      ((normalizedMooreComplex (ModuleCat.{u} R)).map f) k) := fun k =>
    (quasiIsoAt_iff_isIso_homologyMap _ k).1 (hf.quasiIsoAt k)
  have w : (normalizedMooreComplex (ModuleCat.{u} R)).map (eps G') ≫
      (normalizedMooreComplex (ModuleCat.{u} R)).map f =
      (normalizedMooreComplex (ModuleCat.{u} R)).map (Vmap R (Umap f)) ≫
      (normalizedMooreComplex (ModuleCat.{u} R)).map (eps G) := by
    rw [← Functor.map_comp, ← Functor.map_comp, eps_naturality]
  have T := fun k => by
    haveI := hV k
    haveI := hF k
    exact BKCompleteness.homologyMap_transfer _ _ _ _ w k
  exact ⟨fun k hk => (T k).1.1 (h.isIso k hk), (T n).2.1 h.epi⟩

end StableAdams.ArithmeticFractureSquare.BKCompleteness.StableRange
