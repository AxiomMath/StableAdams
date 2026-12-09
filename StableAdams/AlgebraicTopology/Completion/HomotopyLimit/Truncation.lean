module

public import StableAdams.AlgebraicTopology.Completion.HomotopyLimit.ReducedFreeHomology
public import StableAdams.AlgebraicTopology.HomotopyLimit.SimplicialModule.PostnikovQuotient
import Mathlib.Tactic.Lemma
import StableAdams.AlgebraicTopology.Completion.HomotopyLimit.AugmentationKernelHomology
import StableAdams.AlgebraicTopology.HomotopyLimit.SimplicialModule.PostnikovInduction
import StableAdams.AlgebraicTopology.Completion.HomotopyLimit.ProInverse
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Truncation: equal homology in degrees `≤ N` suffices for the reduced free functor

* **`Hm_bijective_of_levelwise`**: a map of simplicial modules injective in degrees `≤ N` and
  surjective in degrees `≤ N + 1` is a Moore homology isomorphism in degrees `≤ N`;
* `postQ_homology_subsingleton`: the Postnikov quotient `postQ G N` has zero Moore homology
  above `N`;
* `KMap_injective_of_injective`, `KMap_surjective_of_surjective`: levelwise behaviour of `KMap`;
* **`ΦH_eq_of_Hm_eq_upTo`**: if `u, v : M ⟶ M'` of simplicial `k`-vector spaces induce the same
  Moore homology maps in degrees `≤ N`, then so do `Φ u` and `Φ v` (`Φ = KMod k ∘ U`). Proof: pass
  to `postQ (-) N`, where the homology maps agree in every degree, apply `ΦH_eq_of_Hm_eq`, and come
  back along `Φ (postq M' N)`, a homology isomorphism in degrees `≤ N`.
-/

noncomputable section

universe u w

open CategoryTheory Opposite Simplicial AlgebraicTopology Finsupp

namespace StableAdams.EtaleHomotopyType

namespace HolimTot

open StableAdams.ArithmeticFractureSquare.SimplicialModel ModuleHomology StableAdams.ArithmeticFractureSquare.Reedy.AffineResolution
  StableAdams.ArithmeticFractureSquare.ReducedFree StableAdams.ArithmeticFractureSquare.Affine

section levelwise

variable {R : Type u} [Ring R] {A B : SimplicialObject (ModuleCat.{w} R)} (φ : A ⟶ B)

/-- **Levelwise bijectivity through degree `N` (and surjectivity in degree `N + 1`) gives Moore
homology isomorphisms through degree `N`.** -/
theorem Hm_bijective_of_levelwise (N : ℕ)
    (hinj : ∀ m ≤ N, Function.Injective ((φ.app (op ⦋m⦌)).hom))
    (hsurj : ∀ m ≤ N + 1, Function.Surjective ((φ.app (op ⦋m⦌)).hom)) (i : ℕ) (hi : i ≤ N) :
    Function.Bijective (Hm φ i) := by
  refine ⟨(injective_iff_map_eq_zero _).2 fun c hc => ?_, fun d => ?_⟩
  · cases i with
    | zero =>
      obtain ⟨a, rfl⟩ := clsOf₀_surjective c
      rw [homologyMap_clsOf₀, ← clsOf₀_zero, clsOf₀_eq_iff] at hc
      obtain ⟨v, hv1, hv0⟩ := hc
      obtain ⟨v', rfl⟩ := hsurj 1 (by omega) v
      rw [← clsOf₀_zero, clsOf₀_eq_iff]
      refine ⟨v', hinj 0 (Nat.zero_le _) ?_, hinj 0 (Nat.zero_le _) ?_⟩
      · rw [← app_δ_apply, hv1, map_zero]
      · rw [← app_δ_apply, hv0, sub_zero, sub_zero]
    | succ q =>
      obtain ⟨y, hy, rfl⟩ := clsOf_surjective c
      rw [homologyMap_clsOf _ y hy (cyc_map _ hy), ← clsOf_zero, clsOf_eq_iff] at hc
      obtain ⟨v, hv, hv0⟩ := hc
      obtain ⟨v', rfl⟩ := hsurj (q + 2) (by omega) v
      rw [← clsOf_zero, clsOf_eq_iff]
      refine ⟨v', fun j => hinj (q + 1) hi ?_, hinj (q + 1) hi ?_⟩
      · rw [← app_δ_apply, hv j, map_zero]
      · rw [← app_δ_apply, hv0, sub_zero, sub_zero]
  · cases i with
    | zero =>
      obtain ⟨b, rfl⟩ := clsOf₀_surjective d
      obtain ⟨a, rfl⟩ := hsurj 0 (Nat.zero_le _) b
      exact ⟨clsOf₀ A a, homologyMap_clsOf₀ φ a⟩
    | succ q =>
      obtain ⟨z, hz, rfl⟩ := clsOf_surjective d
      obtain ⟨y, rfl⟩ := hsurj (q + 1) (by omega) z
      have hy : ∀ j : Fin (q + 2), (A.δ j).hom y = 0 := fun j =>
        hinj q (by omega) (by rw [← app_δ_apply, hz j, map_zero])
      exact ⟨clsOf A y hy, homologyMap_clsOf φ y hy hz⟩

end levelwise

section postnikov

variable {R : Type u} [Ring R] (G : SimplicialObject (ModuleCat.{w} R)) (N : ℕ)

/-- **The Postnikov quotient has no Moore homology above `N`.** -/
lemma postQ_homology_subsingleton (q : ℕ) (hq : N ≤ q) :
    Subsingleton ((moore (postQ G N)).homology (q + 1)) := by
  refine ⟨fun c c' => ?_⟩
  suffices h : ∀ c : (moore (postQ G N)).homology (q + 1), c = 0 by rw [h c, h c']
  intro c
  obtain ⟨y, hy, rfl⟩ := clsOf_surjective c
  obtain ⟨x, rfl⟩ := postq_surjective G N _ y
  have hx : x ∈ truncSub G N (op ⦋q + 1⦌) := mem_truncSub_of_faces G N hq x fun i => by
    have := hy i
    rw [app_δ_apply] at this
    exact (Submodule.Quotient.mk_eq_zero _).1 this
  have h0 : ((postq G N).app (op ⦋q + 1⦌)).hom x = 0 := (Submodule.Quotient.mk_eq_zero _).2 hx
  rw [← clsOf_zero]
  exact clsOf_congr h0 _ _

lemma postq_Hm_bijective (i : ℕ) (hi : i ≤ N) : Function.Bijective (Hm (postq G N) i) :=
  Hm_bijective_of_levelwise _ N (fun _ hm => postq_injective G N hm)
    (fun _ _ => postq_surjective G N _) i hi

end postnikov

section kmap

variable {k : Type u} [Field k]

lemma KMap_injective_of_injective {X Y : SSet.{u}} (f : X ⟶ Y) (m : SimplexCategoryᵒᵖ)
    (hf : Function.Injective (f.app m)) : Function.Injective ((KMap (R := k) f).app m).hom :=
  fun _ _ h => Subtype.ext (Finsupp.mapDomain_injective hf (congrArg Subtype.val h))

lemma KMap_surjective_of_surjective {X Y : SSet.{u}} (f : X ⟶ Y) (m : SimplexCategoryᵒᵖ)
    (hf : Function.Surjective (f.app m)) : Function.Surjective ((KMap (R := k) f).app m).hom := by
  intro b
  let s := Function.surjInv hf
  refine ⟨mkK (X := X) (mapDomain s (kv b)) (by rw [aug_mapDomain]; exact kv_aug b), ?_⟩
  apply kv_injective
  change mapDomain (f.app m) (mapDomain s (kv b)) = kv b
  rw [← mapDomain_comp, show (f.app m ∘ s) = id from funext (Function.surjInv_eq hf), mapDomain_id]

lemma ΦH_postq_bijective (M : SimplicialObject (ModuleCat.{u} k)) (N i : ℕ) (hi : i ≤ N) :
    Function.Bijective (ΦH (postq M N) i) :=
  Hm_bijective_of_levelwise _ N
    (fun _ hm => KMap_injective_of_injective _ _ (postq_injective M N hm))
    (fun _ _ => KMap_surjective_of_surjective _ _ (postq_surjective M N _)) i hi

/-- **Equal Moore homology maps in degrees `≤ N` give equal homology of the reduced free functor
in degrees `≤ N`.** -/
theorem ΦH_eq_of_Hm_eq_upTo {M M' : SimplicialObject (ModuleCat.{u} k)} (u v : M ⟶ M') (N : ℕ)
    (h : ∀ i ≤ N, Hm u i = Hm v i) (i : ℕ) (hi : i ≤ N) : ΦH u i = ΦH v i := by
  have hT : ∀ j, Hm (postMap N u) j = Hm (postMap N v) j := fun j => by
    by_cases hj : j ≤ N
    · refine LinearMap.ext fun c => ?_
      obtain ⟨c', rfl⟩ := (postq_Hm_bijective M N j hj).2 c
      have e : ∀ f : M ⟶ M', Hm (postMap N f) j (Hm (postq M N) j c') =
          Hm (postq M' N) j (Hm f j c') := fun f => by
        rw [← LinearMap.comp_apply, ← Hm_comp, ← postq_naturality, Hm_comp, LinearMap.comp_apply]
      rw [e, e, h j hj]
    · obtain ⟨q, rfl⟩ : ∃ q, j = q + 1 := ⟨j - 1, by omega⟩
      have := postQ_homology_subsingleton M N q (by omega)
      exact LinearMap.ext fun c => by rw [Subsingleton.elim c 0, map_zero, map_zero]
  have hΦ := ΦH_eq_of_Hm_eq _ _ hT i
  have e : ∀ f : M ⟶ M', ΦH (postq M' N) i ∘ₗ ΦH f i = ΦH (postMap N f) i ∘ₗ ΦH (postq M N) i :=
    fun f => by rw [← ΦH_comp, ← ΦH_comp, postq_naturality]
  refine LinearMap.ext fun x => (ΦH_postq_bijective M' N i hi).1 ?_
  have h1 := LinearMap.congr_fun (e u) x
  have h2 := LinearMap.congr_fun (e v) x
  rw [LinearMap.comp_apply] at h1 h2
  rw [h1, h2, LinearMap.comp_apply, LinearMap.comp_apply, hΦ]

end kmap

end HolimTot

end StableAdams.EtaleHomotopyType
