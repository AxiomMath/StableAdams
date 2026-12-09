module

public import Mathlib.Basic.Complex.Basic
public import Mathlib.Topology.Connected.Basic
import Mathlib.Tactic.TypeStar
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Constancy of the identification pattern of a quotient along a trivialization

Input to `quotient_triv` for non-normal surfaces.

Let `Ψ : N × F ≃ₜ X̃` be a trivialization over a preconnected `N`, `π : X̃ → X` continuous into a Hausdorff space,
`κ : F → ℂ` a fibre coordinate and `Bs ⊆ ℂ`. Suppose `π` identifies points along `Ψ` only over `Bs`, and that the
points of `X` coming from `κ⁻¹(Bs)` are locally separated by the base. Then **`pattern_const`**: whether
`π (Ψ (n, a)) = π (Ψ (n, a'))` does not depend on `n`.
-/

noncomputable section

namespace StableAdams.AlgebraicPermutativeCategories.HigherKilling

variable {N F X Xt : Type*} [TopologicalSpace N] [PreconnectedSpace N] [TopologicalSpace F]
  [TopologicalSpace X] [T2Space X] [TopologicalSpace Xt]

/-- **The identification pattern is constant.** -/
theorem pattern_const (π : Xt → X) (hπc : Continuous π) (Ψ : N × F ≃ₜ Xt) (κ : F → ℂ) (Bs : Set ℂ)
    (hid : ∀ n a a', π (Ψ (n, a)) = π (Ψ (n, a')) → κ a ∉ Bs → a = a')
    (hsep : ∀ x, ∃ W ∈ nhds x, ∀ n a n' a', κ a ∈ Bs → κ a' ∈ Bs → π (Ψ (n, a)) ∈ W →
      π (Ψ (n', a')) ∈ W → n = n' → π (Ψ (n, a)) = π (Ψ (n', a')))
    (n n' : N) (a a' : F) : π (Ψ (n, a)) = π (Ψ (n, a')) ↔ π (Ψ (n', a)) = π (Ψ (n', a')) := by
  by_cases ha : κ a ∈ Bs
  · by_cases ha' : κ a' ∈ Bs
    · let S : Set N := {m | π (Ψ (m, a)) = π (Ψ (m, a'))}
      have hca : Continuous fun m : N => π (Ψ (m, a)) :=
        hπc.comp (Ψ.continuous.comp (Continuous.prodMk_left a))
      have hca' : Continuous fun m : N => π (Ψ (m, a')) :=
        hπc.comp (Ψ.continuous.comp (Continuous.prodMk_left a'))
      have hcl : IsClosed S := isClosed_eq hca hca'
      have hop : IsOpen S := by
        refine isOpen_iff_mem_nhds.2 fun m hm => ?_
        obtain ⟨W, hW, hWsep⟩ := hsep (π (Ψ (m, a)))
        have h1 : (fun m : N => π (Ψ (m, a))) ⁻¹' W ∈ nhds m := hca.continuousAt.preimage_mem_nhds hW
        have h2 : (fun m : N => π (Ψ (m, a'))) ⁻¹' W ∈ nhds m :=
          hca'.continuousAt.preimage_mem_nhds (by rw [← (hm : π (Ψ (m, a)) = π (Ψ (m, a')))]; exact hW)
        filter_upwards [h1, h2] with k hk1 hk2
        exact hWsep k a k a' ha ha' hk1 hk2 rfl
      have hclo : IsClopen S := ⟨hcl, hop⟩
      rcases isClopen_iff.1 hclo with h | h
      · have hn : n ∉ S := by rw [h]; exact id
        have hn' : n' ∉ S := by rw [h]; exact id
        exact ⟨fun h1 => absurd h1 hn, fun h1 => absurd h1 hn'⟩
      · have hn : n ∈ S := by rw [h]; trivial
        have hn' : n' ∈ S := by rw [h]; trivial
        exact ⟨fun _ => hn', fun _ => hn⟩
    · constructor
      · intro h
        rw [hid n a' a h.symm ha']
      · intro h
        rw [hid n' a' a h.symm ha']
  · constructor
    · intro h
      rw [hid n a a' h ha]
    · intro h
      rw [hid n' a a' h ha]

end StableAdams.AlgebraicPermutativeCategories.HigherKilling
