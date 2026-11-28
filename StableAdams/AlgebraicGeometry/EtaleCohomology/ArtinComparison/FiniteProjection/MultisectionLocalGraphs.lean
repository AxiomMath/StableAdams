module

public import Mathlib.Topology.Covering.Basic
public import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.TypeStar

@[expose] public section

/-!
# Finite covering multisections are locally unions of graphs

* **`multisection_local_graphs`**: if `D ⊆ V × ℂ` and the projection `D → V` is a covering map with finite fibres,
  then every `v₀` has an open neighbourhood `U` and continuous `a : U → Fin n → ℂ` with injective values such that
  over `U`, `D` is the union of the graphs of the `aᵢ`.
-/

noncomputable section

namespace StableAdams.AlgebraicPermutativeCategories.HigherKilling

variable {V : Type*} [TopologicalSpace V] (D : Set (V × ℂ))

/-- **Local graphs of a finite covering multisection.** -/
theorem multisection_local_graphs (hcov : IsCoveringMap (fun x : D => x.1.1))
    (hfin : ∀ v : V, ((fun x : D => x.1.1) ⁻¹' {v}).Finite) (v₀ : V) :
    ∃ (U : Set V) (_ : IsOpen U) (_ : v₀ ∈ U) (n : ℕ) (a : U → Fin n → ℂ), Continuous a ∧
      (∀ u, Function.Injective (a u)) ∧ ∀ (u : U) (z : ℂ), (u.1, z) ∈ D ↔ ∃ i, z = a u i := by
  set f : D → V := fun x => x.1.1
  obtain ⟨-, U, hv₀U, hU, -, H, hH⟩ := hcov v₀
  have : Finite (f ⁻¹' {v₀}) := (hfin v₀).to_subtype
  let e := Finite.equivFin (f ⁻¹' {v₀})
  set n := Nat.card (f ⁻¹' {v₀})
  let pt : U → Fin n → (f ⁻¹' U) := fun u i => H.symm (u, e.symm i)
  have hpt : ∀ u i, ((pt u i : D) : V × ℂ).1 = u.1 := fun u i => by
    have := hH (pt u i)
    simp only [pt, Homeomorph.apply_symm_apply] at this
    exact this.symm
  let a : U → Fin n → ℂ := fun u i => ((pt u i : D) : V × ℂ).2
  refine ⟨U, hU, hv₀U, n, a, ?_, ?_, ?_⟩
  · refine continuous_pi fun i => ?_
    exact continuous_snd.comp (continuous_subtype_val.comp (continuous_subtype_val.comp
      (H.symm.continuous.comp (continuous_id.prodMk continuous_const))))
  · intro u i j hij
    have hpq : (pt u i : D) = (pt u j : D) := by
      apply Subtype.ext; apply Prod.ext
      · rw [hpt, hpt]
      · exact hij
    have h2 : pt u i = pt u j := Subtype.ext hpq
    have h3 := congrArg H h2
    simp only [pt, Homeomorph.apply_symm_apply, Prod.mk.injEq, true_and] at h3
    exact e.symm.injective h3
  · intro u z
    constructor
    · intro hz
      let d : f ⁻¹' U := ⟨⟨(u.1, z), hz⟩, u.2⟩
      have hd1 : (H d).1 = u := Subtype.ext (hH d)
      refine ⟨e (H d).2, ?_⟩
      have : pt u (e (H d).2) = d := by
        simp only [pt, Equiv.symm_apply_apply]
        rw [← hd1]
        exact H.symm_apply_apply d
      change z = ((pt u (e (H d).2) : D) : V × ℂ).2
      rw [this]
    · rintro ⟨i, rfl⟩
      have h := (pt u i : D).2
      have hx : ((pt u i : D) : V × ℂ) = (u.1, a u i) := Prod.ext (hpt u i) rfl
      rw [hx] at h
      exact h

end StableAdams.AlgebraicPermutativeCategories.HigherKilling
