module

public import StableAdams.Topology.Covering.ContractibleFactor
public import StableAdams.AlgebraicGeometry.EtaleCohomology.ArtinComparison.ElementaryFibration.MovingPointsComplement
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar
import StableAdams.AlgebraicGeometry.EtaleCohomology.ArtinComparison.FiniteProjection.MultisectionLocalGraphs

@[expose] public section

/-!
# Trivializations of the base including a moving finite point set

Used in the singular dévissage: extending elementary-fibration trivializations across the branch locus with `exists_homeomorph_extension` needs the base trivialization on all of `V × ℂ`, not only on the complement of the
multisection, and the fibre coordinate of the covering trivialization.

* **`coverTriv_snd`**: the covering trivialization `coverTriv` preserves the fibre coordinate of the base;
* `fullTriv`: `(v, z) ↦ (v, push (a v₀) r (a v - a v₀) z)` as a homeomorphism `V₀ × ℂ ≃ₜ V₀ × ℂ` over `V₀`;
* **`fullTriv_mem_graph`**: it maps `V₀ × {a v₀ i}` exactly onto the graphs `{z = aᵢ v}`;
* **`full_locally_trivial`**: a finite covering multisection `D ⊆ V × ℂ` is, near every point, the image of a
  product `W × {n points}` under a homeomorphism of `W × ℂ` over `W`.
-/

noncomputable section

open Topology unitInterval

namespace StableAdams.AlgebraicPermutativeCategories.HigherKilling

section cover

variable {E W F : Type*} [TopologicalSpace E] [TopologicalSpace W] [TopologicalSpace F]
  {p : E → W × F} (cov : IsCoveringMap p) (w₀ : W) (c : C(I × W, W)) (hc0 : ∀ w, c (0, w) = w₀)
  (hc1 : ∀ w, c (1, w) = w)

include hc1 in
/-- **The covering trivialization preserves the fibre coordinate.** -/
theorem coverTriv_snd (x : W × Fib0 p w₀) : (p (coverTriv cov w₀ c hc0 hc1 x)).2 = (p x.2.1).2 := by
  change (p (fwdL cov w₀ c hc0 (1, x))).2 = (p x.2.1).2
  rw [p_fwdL cov w₀ c hc0]

end cover

section full

variable {V : Type*} [TopologicalSpace V] {n : ℕ} (a : V → Fin n → ℂ) (v₀ : V) (r : ℝ)

/-- **The push trivialization of the whole base strip.** -/
def fullTriv (hr : 0 < r) (ha : Continuous a) :
    (nbhdV a v₀ r) × ℂ ≃ₜ {p : V × ℂ // p.1 ∈ nbhdV a v₀ r} where
  toFun x := ⟨(x.1.1, push (a v₀) r (a x.1.1 - a v₀) x.2), x.1.2⟩
  invFun p := (⟨p.1.1, p.2⟩, invPush (a v₀) r (a p.1.1 - a v₀) p.1.2)
  left_inv x := by
    ext
    · rfl
    · exact invPush_push _ _ (adm_of_mem a v₀ r hr x.1.2) _
  right_inv p := by
    ext
    · rfl
    · exact push_invPush _ _ (adm_of_mem a v₀ r hr p.2) _
  continuous_toFun := by
    refine Continuous.subtype_mk ?_ _
    refine (continuous_subtype_val.comp continuous_fst).prodMk ?_
    exact ((continuous_push (a v₀) r hr).comp
      (((ha.comp (continuous_subtype_val.comp continuous_fst)).fun_sub continuous_const).prodMk continuous_snd) :)
  continuous_invFun := by
    refine Continuous.prodMk ((continuous_fst.comp continuous_subtype_val).subtype_mk _) ?_
    refine ((continuousOn_invPush (a v₀) r).comp_continuous
      (((ha.comp (continuous_fst.comp continuous_subtype_val)).fun_sub continuous_const).prodMk
        (continuous_snd.comp continuous_subtype_val))
        fun p : {p : V × ℂ // p.1 ∈ nbhdV a v₀ r} => adm_of_mem a v₀ r hr p.2 :)

lemma fullTriv_fst (hr : 0 < r) (ha : Continuous a) (x : (nbhdV a v₀ r) × ℂ) :
    (fullTriv a v₀ r hr ha x).1.1 = x.1.1 := rfl

/-- **The push trivialization carries the constant points onto the graphs.** -/
theorem fullTriv_mem_graph (hr : 0 < r) (hsep : ∀ i j, i ≠ j → r ≤ ‖a v₀ i - a v₀ j‖) (ha : Continuous a)
    (x : (nbhdV a v₀ r) × ℂ) (i : Fin n) :
    (fullTriv a v₀ r hr ha x).1.2 = a x.1.1 i ↔ x.2 = a v₀ i := by
  have := push_ne_iff a v₀ r hr hsep x.1.2 x.2 i
  exact not_iff_not.1 this

end full

variable {V : Type*} [TopologicalSpace V] (D : Set (V × ℂ))

/-- **A finite covering multisection is locally the image of a product of finitely many points.** -/
theorem full_locally_trivial (hcov : IsCoveringMap (fun x : D => x.1.1))
    (hfin : ∀ v : V, ((fun x : D => x.1.1) ⁻¹' {v}).Finite) (v₀ : V) :
    ∃ (U : Set V) (_ : IsOpen U) (u₀ : U) (_ : u₀.1 = v₀) (W : Set U) (_ : IsOpen W) (_ : u₀ ∈ W)
      (n : ℕ) (b : Fin n → ℂ) (Φ : W × ℂ ≃ₜ {p : U × ℂ // p.1 ∈ W}),
      (∀ x, (Φ x).1.1 = x.1.1) ∧ ∀ x, (((Φ x).1.1.1, (Φ x).1.2) ∈ D ↔ ∃ i, x.2 = b i) := by
  obtain ⟨U, hU, hv₀, n, a, ha, hinj, hD⟩ := multisection_local_graphs D hcov hfin v₀
  let u₀ : U := ⟨v₀, hv₀⟩
  obtain ⟨r, hr, hsep⟩ := exists_sep (a u₀) (hinj u₀)
  refine ⟨U, hU, u₀, rfl, nbhdV a u₀ r, isOpen_nbhdV a u₀ r ha, mem_nbhdV a u₀ r hr, n, a u₀,
    fullTriv a u₀ r hr ha, fun x => rfl, fun x => ?_⟩
  rw [hD]
  constructor
  · rintro ⟨i, hi⟩
    exact ⟨i, (fullTriv_mem_graph a u₀ r hr hsep ha x i).1 hi⟩
  · rintro ⟨i, hi⟩
    exact ⟨i, (fullTriv_mem_graph a u₀ r hr hsep ha x i).2 hi⟩

end StableAdams.AlgebraicPermutativeCategories.HigherKilling
