module

public import Mathlib.AlgebraicTopology.SimplicialSet.Basic
import Mathlib.AlgebraicTopology.SimplicialSet.Degenerate
import Mathlib.Tactic.Lemma

@[expose] public section

/-!
# Degenerate simplices are determined by their faces

In a simplicial set `K`, let `x = e^* y` and `x' = e'^* y'` be degenerate `(N+1)`-simplices
(`e, e'` epimorphisms onto `[b], [b']` with `b, b' ≤ N`). If all their faces of dimension `≤ N`
agree, i.e. `β^* x = β^* x'` for every `β : [a] ⟶ [N+1]` with `a ≤ N`, then `x = x'`.

Proof: by Eilenberg–Zilber (`SSet.exists_nonDegenerate`), `x = E^* y₀` and `x' = E'^* y₀'` with
`y₀, y₀'` nondegenerate. Restricting along sections of `E` and `E'`, which have low dimension,
shows `y₀ = y₀'` and `τ ≫ E' = 𝟙` for every section `τ` of `E`. Since every point of `[N+1]`
lies in the image of some section of `E`, this gives `E = E'`.
-/

universe u

open CategoryTheory Opposite Simplicial

namespace StableAdams.EtaleHomotopyType

variable {K : SSet.{u}}

/-- A section of a monotone surjection passing through a prescribed point. -/
lemma exists_section_through {n m : ℕ} (E : ⦋n⦌ ⟶ ⦋m⦌) [Epi E] (j : Fin (n + 1)) :
    ∃ τ : ⦋m⦌ ⟶ ⦋n⦌, τ ≫ E = 𝟙 _ ∧ τ.toOrderHom (E.toOrderHom j) = j := by
  obtain ⟨⟨hf⟩⟩ := isSplitEpi_of_epi E
  let σ := hf.section_
  have hσ : ∀ y, E.toOrderHom (σ.toOrderHom y) = y := fun y =>
    SimplexCategory.congr_toOrderHom_apply hf.id y
  let α (y : Fin (m + 1)) : Fin (n + 1) := if y = E.toOrderHom j then j else σ.toOrderHom y
  have hα : ∀ y, E.toOrderHom (α y) = y := by
    intro y
    dsimp only [α]
    split_ifs with hy
    · rw [hy]
    · exact hσ y
  have hmono : Monotone α := by
    intro y₁ y₂ h
    rcases h.lt_or_eq with h | h
    · by_contra hc
      have := E.toOrderHom.monotone (le_of_lt (not_le.1 hc))
      rw [hα, hα] at this
      exact absurd (lt_of_lt_of_le h this) (lt_irrefl _)
    · rw [h]
  refine ⟨SimplexCategory.mkHom ⟨α, hmono⟩, ?_, ?_⟩
  · ext y : 3
    exact hα y
  · change α (E.toOrderHom j) = j
    simp [α]

/-- Two epimorphisms of `SimplexCategory` agreeing after precomposition with every section of the
first are equal. -/
lemma eq_of_sections {n m : ℕ} (E E' : ⦋n⦌ ⟶ ⦋m⦌) [Epi E]
    (h : ∀ τ : ⦋m⦌ ⟶ ⦋n⦌, τ ≫ E = 𝟙 _ → τ ≫ E' = 𝟙 _) : E = E' := by
  ext j : 3
  obtain ⟨τ, hτ, hj⟩ := exists_section_through E j
  have := SimplexCategory.congr_toOrderHom_apply (h τ hτ) (E.toOrderHom j)
  simp only [SimplexCategory.comp_toOrderHom, OrderHom.comp_coe, Function.comp_apply,
    SimplexCategory.id_toOrderHom, OrderHom.id_coe, id_eq, hj] at this
  exact this.symm

/-- **Degenerate simplices with the same low-dimensional faces are equal.** -/
theorem degenerate_eq_of_faces {N b b' : ℕ} (hb : b ≤ N) (hb' : b' ≤ N)
    (e : ⦋N + 1⦌ ⟶ ⦋b⦌) [Epi e] (e' : ⦋N + 1⦌ ⟶ ⦋b'⦌) [Epi e']
    (y : K _⦋b⦌) (y' : K _⦋b'⦌)
    (h : ∀ (a : ℕ), a ≤ N → ∀ β : ⦋a⦌ ⟶ ⦋N + 1⦌,
      K.map β.op (K.map e.op y) = K.map β.op (K.map e'.op y')) :
    K.map e.op y = K.map e'.op y' := by
  obtain ⟨d, p, hp, y₀, hy₀⟩ := K.exists_nonDegenerate y
  obtain ⟨d', p', hp', y₀', hy₀'⟩ := K.exists_nonDegenerate y'
  have hd : d ≤ b := SimplexCategory.le_of_epi p
  have hd' : d' ≤ b' := SimplexCategory.le_of_epi p'
  set E := e ≫ p
  set E' := e' ≫ p'
  have hx : K.map e.op y = K.map E.op y₀ := by
    rw [hy₀, ← Functor.map_comp_apply, ← op_comp]
  have hx' : K.map e'.op y' = K.map E'.op y₀' := by
    rw [hy₀', ← Functor.map_comp_apply, ← op_comp]
  rw [hx, hx'] at h ⊢
  have key : ∀ (c c' : ℕ) (hc : c ≤ N) (F : ⦋N + 1⦌ ⟶ ⦋c⦌) [Epi F] (F' : ⦋N + 1⦌ ⟶ ⦋c'⦌)
      (z : K.nonDegenerate c) (z' : K _⦋c'⦌),
      (∀ (a : ℕ), a ≤ N → ∀ β : ⦋a⦌ ⟶ ⦋N + 1⦌,
        K.map β.op (K.map F.op z) = K.map β.op (K.map F'.op z')) →
      ∀ τ : ⦋c⦌ ⟶ ⦋N + 1⦌, τ ≫ F = 𝟙 _ → Mono (τ ≫ F') ∧ (z : K _⦋c⦌) = K.map (τ ≫ F').op z' := by
    intro c c' hc F _ F' z z' hh τ hτ
    have e1 := hh c hc τ
    rw [← Functor.map_comp_apply, ← op_comp, hτ, op_id, Functor.map_id_apply,
      ← Functor.map_comp_apply, ← op_comp] at e1
    exact ⟨K.mono_of_nonDegenerate z (τ ≫ F') z' e1.symm, e1⟩
  obtain ⟨⟨hs⟩⟩ := isSplitEpi_of_epi E
  obtain ⟨⟨hs'⟩⟩ := isSplitEpi_of_epi E'
  have k1 := key d d' (hd.trans hb) E E' y₀ y₀' h hs.section_ hs.id
  have k2 := key d' d (hd'.trans hb') E' E y₀' y₀ (fun a ha β => (h a ha β).symm)
    hs'.section_ hs'.id
  have hdd : d = d' := le_antisymm (@SimplexCategory.le_of_mono _ _ _ k1.1)
    (@SimplexCategory.le_of_mono _ _ _ k2.1)
  subst hdd
  have hid : ∀ τ : ⦋d⦌ ⟶ ⦋N + 1⦌, τ ≫ E = 𝟙 _ → τ ≫ E' = 𝟙 _ := fun τ hτ => by
    have := (key d d (hd.trans hb) E E' y₀ y₀' h τ hτ).1
    exact SimplexCategory.eq_id_of_mono (τ ≫ E')
  have hy : (y₀ : K _⦋d⦌) = y₀' := by
    have := k1.2
    rw [hid _ hs.id, op_id, Functor.map_id_apply] at this
    exact this
  rw [eq_of_sections E E' hid, hy]

end StableAdams.EtaleHomotopyType
