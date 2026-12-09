module

public import Mathlib.Topology.Covering.Basic
public import Mathlib.Algebra.Group.End
import Mathlib.Tactic.Bound.Init
import Mathlib.Tactic.Lemma

@[expose] public section

/-!
# Locally constant families of sets as covering spaces

Application: the fibre
cohomology `b ↦ H¹(F_b; 𝔽_p)` of an elementary fibration, and its frames, as finite coverings of the base.

* `LocSys V`: stalks `F v`, a basis `B` of nonempty open sets, sections `S N` over each `N ∈ B` identified with every
  stalk over `N`, and restriction maps compatible with these identifications;
* `LocSys.Tot`: the total space `Σ v, F v`, topologised by the sheets `{(v, ρ_N(v) s) | v ∈ N}`;
* **`LocSys.isCoveringMap_proj`**: the projection is a covering map (each `proj⁻¹ N ≃ₜ N × S N`).
-/

noncomputable section

open Set Topology

namespace StableAdams.AlgebraicPermutativeCategories.HigherKilling

universe u

/-- A locally constant family of sets over `V`, presented on a basis. -/
structure LocSys (V : Type u) [TopologicalSpace V] where
  F : V → Type u
  B : Set (Set V)
  isOpen_of_mem : ∀ N ∈ B, IsOpen N
  nonempty_of_mem : ∀ N ∈ B, N.Nonempty
  basis : ∀ (v : V) (O : Set V), IsOpen O → v ∈ O → ∃ N ∈ B, v ∈ N ∧ N ⊆ O
  S : B → Type u
  ρ : ∀ (N : B) (v : V), v ∈ N.1 → S N ≃ F v
  r : ∀ (N N' : B), N'.1 ⊆ N.1 → S N → S N'
  compat : ∀ (N N' : B) (h : N'.1 ⊆ N.1) (v : V) (hv : v ∈ N'.1) (s : S N), ρ N' v hv (r N N' h s) = ρ N v (h hv) s

namespace LocSys

variable {V : Type u} [TopologicalSpace V] (L : LocSys V)

/-- The total space. -/
def Tot : Type u := Σ v, L.F v

/-- A sheet. -/
def sheet (N : L.B) (s : L.S N) : Set L.Tot := {e | ∃ hv : e.1 ∈ N.1, e.2 = L.ρ N e.1 hv s}

instance : TopologicalSpace L.Tot := TopologicalSpace.generateFrom {t | ∃ N s, t = L.sheet N s}

/-- The projection. -/
def proj : L.Tot → V := Sigma.fst

lemma isOpen_sheet (N : L.B) (s : L.S N) : IsOpen (L.sheet N s) :=
  TopologicalSpace.isOpen_generateFrom_of_mem ⟨N, s, rfl⟩

lemma mem_sheet_self (N : L.B) (v : V) (hv : v ∈ N.1) (x : L.F v) :
    (⟨v, x⟩ : L.Tot) ∈ L.sheet N ((L.ρ N v hv).symm x) :=
  ⟨hv, (Equiv.apply_symm_apply _ x).symm⟩

lemma continuous_proj : Continuous L.proj := by
  refine continuous_def.2 fun O hO => isOpen_iff_forall_mem_open.2 fun e he => ?_
  obtain ⟨N, hN, hv, hNO⟩ := L.basis e.1 O hO he
  refine ⟨L.sheet ⟨N, hN⟩ ((L.ρ ⟨N, hN⟩ e.1 hv).symm e.2), fun e' he' => hNO he'.1, L.isOpen_sheet _ _, ?_⟩
  exact L.mem_sheet_self ⟨N, hN⟩ e.1 hv e.2

/-- Two sections agreeing at one point of a common basic refinement agree on it. -/
lemma r_eq_of_point (N₁ N₂ N : L.B) (h₁ : N.1 ⊆ N₁.1) (h₂ : N.1 ⊆ N₂.1) (s₁ : L.S N₁) (s₂ : L.S N₂) (v : V)
    (hv : v ∈ N.1) (h : L.ρ N₁ v (h₁ hv) s₁ = L.ρ N₂ v (h₂ hv) s₂) : L.r N₁ N h₁ s₁ = L.r N₂ N h₂ s₂ := by
  apply (L.ρ N v hv).injective
  rw [L.compat, L.compat]
  exact h

/-- Sections agreeing at one point of a basic set agree on all of it. -/
lemma eq_on_of_point (N₁ N₂ N : L.B) (h₁ : N.1 ⊆ N₁.1) (h₂ : N.1 ⊆ N₂.1) (s₁ : L.S N₁) (s₂ : L.S N₂) (v : V)
    (hv : v ∈ N.1) (h : L.ρ N₁ v (h₁ hv) s₁ = L.ρ N₂ v (h₂ hv) s₂) (w : V) (hw : w ∈ N.1) :
    L.ρ N₁ w (h₁ hw) s₁ = L.ρ N₂ w (h₂ hw) s₂ := by
  rw [← L.compat N₁ N h₁ w hw, ← L.compat N₂ N h₂ w hw, L.r_eq_of_point N₁ N₂ N h₁ h₂ s₁ s₂ v hv h]

instance (N : L.B) : TopologicalSpace (L.S N) := ⊥

instance (N : L.B) : DiscreteTopology (L.S N) := ⟨rfl⟩

/-- The trivialisation over a basic set. -/
def triv (N : L.B) : L.proj ⁻¹' N.1 ≃ₜ N.1 × L.S N where
  toFun e := (⟨e.1.1, e.2⟩, (L.ρ N e.1.1 e.2).symm e.1.2)
  invFun p := ⟨⟨p.1.1, L.ρ N p.1.1 p.1.2 p.2⟩, p.1.2⟩
  left_inv e := by
    obtain ⟨⟨v, x⟩, hv⟩ := e
    simp only [Equiv.apply_symm_apply]
  right_inv p := by
    obtain ⟨⟨v, hv⟩, s⟩ := p
    simp only [Equiv.symm_apply_apply]
  continuous_toFun := by
    refine Continuous.prodMk ((L.continuous_proj.comp continuous_subtype_val).subtype_mk _) ?_
    refine continuous_discrete_rng.2 fun s => ?_
    have : (fun e : L.proj ⁻¹' N.1 => (L.ρ N e.1.1 e.2).symm e.1.2) ⁻¹' {s} =
        Subtype.val ⁻¹' L.sheet N s := by
      ext ⟨⟨v, x⟩, hv⟩
      simp only [mem_preimage, mem_singleton_iff, Equiv.symm_apply_eq]
      exact ⟨fun h => ⟨hv, h⟩, fun ⟨_, h⟩ => h⟩
    rw [this]
    exact (L.isOpen_sheet N s).preimage continuous_subtype_val
  continuous_invFun := by
    refine Continuous.subtype_mk ?_ _
    refine continuous_generateFrom_iff.2 ?_
    rintro _ ⟨N', s', rfl⟩
    refine isOpen_iff_forall_mem_open.2 ?_
    rintro ⟨⟨w₀, hw₀⟩, s₀⟩ ⟨hw₀', heq⟩
    obtain ⟨N'', hN'', hw₀'', hsub⟩ := L.basis w₀ (N.1 ∩ N'.1)
      ((L.isOpen_of_mem _ N.2).inter (L.isOpen_of_mem _ N'.2)) ⟨hw₀, hw₀'⟩
    refine ⟨{p | p.1.1 ∈ N'' ∧ p.2 = s₀}, ?_, ?_, ⟨hw₀'', rfl⟩⟩
    · rintro ⟨⟨w, hw⟩, s⟩ ⟨hwN, hs⟩
      change s = s₀ at hs
      refine ⟨(hsub hwN).2, ?_⟩
      change L.ρ N w hw s = L.ρ N' w (hsub hwN).2 s'
      rw [hs]
      exact (L.eq_on_of_point N N' ⟨N'', hN''⟩ (fun x hx => (hsub hx).1) (fun x hx => (hsub hx).2) s₀ s' w₀
        hw₀'' heq w hwN)
    · exact (((L.isOpen_of_mem _ hN'').preimage continuous_subtype_val).preimage continuous_fst).inter
        ((isOpen_discrete {s₀}).preimage continuous_snd)

lemma triv_fst (N : L.B) (e : L.proj ⁻¹' N.1) : ((L.triv N e).1 : V) = L.proj e.1 := rfl

/-- **The total space of a locally constant family is a covering space.** -/
theorem isCoveringMap_proj : IsCoveringMap L.proj := by
  intro v
  obtain ⟨N, hN, hv, -⟩ := L.basis v univ isOpen_univ (mem_univ v)
  have h : IsEvenlyCovered L.proj v (L.S ⟨N, hN⟩) :=
    ⟨inferInstance, N, hv, L.isOpen_of_mem N hN, (L.isOpen_of_mem N hN).preimage L.continuous_proj,
      L.triv ⟨N, hN⟩, fun e => L.triv_fst ⟨N, hN⟩ e⟩
  exact h.to_isEvenlyCovered_preimage

/-- The fibre of the projection is the stalk. -/
def fibreEquiv (v : V) : L.proj ⁻¹' {v} ≃ L.F v where
  toFun e := e.2 ▸ e.1.2
  invFun x := ⟨⟨v, x⟩, rfl⟩
  left_inv := by
    rintro ⟨⟨w, x⟩, hw⟩
    change w = v at hw
    subst hw
    rfl
  right_inv _ := rfl

lemma finite_fibre (hF : ∀ v, Finite (L.F v)) (v : V) : (L.proj ⁻¹' {v}).Finite :=
  Set.finite_coe_iff.1 (Finite.of_equiv _ (L.fibreEquiv v).symm)

lemma proj_surjective (hF : ∀ v, Nonempty (L.F v)) : Function.Surjective L.proj := fun v =>
  ⟨⟨v, Classical.choice (hF v)⟩, rfl⟩

lemma r_eq (N N' : L.B) (h : N'.1 ⊆ N.1) (w : V) (hw : w ∈ N'.1) (s : L.S N) :
    L.r N N' h s = (L.ρ N' w hw).symm (L.ρ N w (h hw) s) := by
  rw [← L.compat N N' h w hw, Equiv.symm_apply_apply]

lemma r_surjective (N N' : L.B) (h : N'.1 ⊆ N.1) : Function.Surjective (L.r N N' h) := by
  obtain ⟨w, hw⟩ := L.nonempty_of_mem _ N'.2
  intro s'
  refine ⟨(L.ρ N w (h hw)).symm (L.ρ N' w hw s'), ?_⟩
  rw [L.r_eq N N' h w hw, Equiv.apply_symm_apply, Equiv.symm_apply_apply]

/-- Surjective `m`-tuples ("frames") of a locally constant family form a locally constant family. -/
def frames (m : ℕ) : LocSys V where
  F v := {t : Fin m → L.F v // Function.Surjective t}
  B := L.B
  isOpen_of_mem := L.isOpen_of_mem
  nonempty_of_mem := L.nonempty_of_mem
  basis := L.basis
  S N := {t : Fin m → L.S N // Function.Surjective t}
  ρ N v hv := Equiv.subtypeEquiv (Equiv.arrowCongr (Equiv.refl _) (L.ρ N v hv)) fun t =>
    ⟨fun ht => (L.ρ N v hv).surjective.comp ht, fun ht => by
      have := (L.ρ N v hv).symm.surjective.comp ht
      simpa [Function.comp_def] using this⟩
  r N N' h t := ⟨L.r N N' h ∘ t.1, (L.r_surjective N N' h).comp t.2⟩
  compat N N' h v hv t := by
    apply Subtype.ext
    funext i
    exact L.compat N N' h v hv (t.1 i)

lemma frames_F (m : ℕ) (v : V) : (L.frames m).F v = {t : Fin m → L.F v // Function.Surjective t} := rfl

end LocSys

end StableAdams.AlgebraicPermutativeCategories.HigherKilling
