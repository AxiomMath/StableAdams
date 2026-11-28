module

public import StableAdams.Topology.Homotopy.Excision.SubspacePair
public import Mathlib.Order.CompletePartialOrder
public import StableAdams.Topology.Homotopy.RelativeHomotopyGroup.Triple.Maps
import Mathlib.Tactic.TypeStar
import StableAdams.Topology.Homotopy.RelativeHomotopyGroup.Triple.Exactness
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The skeletal induction step: triple exactness and the weak five lemma

* `four_surj`, `four_inj`: the two weak four lemmas for groups (`Function.MulExact`), exactly in
  the form needed: surjectivity of the middle map from surjectivity of its left neighbour and of
  the next map and injectivity of the one after; injectivity from surjectivity at the far left
  and injectivity of the two neighbours. No isomorphism is demanded at the boundary of the
  range.
* `PR_step`: for `P ⊆ Q₁ ⊆ Q₂` and `P' ⊆ Q₁' ⊆ Q₂'` (compatibly included), if `(Q₁, P) → (Q₁', P')`
  has range `N`, `(Q₂, Q₁) → (Q₂', Q₁')` has range `M ≥ N` and `π₂(Q₁, P)` is trivial, then
  `(Q₂, P) → (Q₂', P')` has range `N`. The rows are the actual triple sequences
  (`exact_top`, `exact_middle`, `exact_bottom`) of `(Q₂, Q₁, P)` and `(Q₂', Q₁', P')` and the ladder is their
  naturality for the inclusion of triples; the `(Q₁, P)` terms are identified with the
  subspace-of-subspace pairs by the identity homeomorphisms `ψ`.
-/

open Set Topology
open scoped unitInterval Topology.Homotopy

universe u

noncomputable section

namespace StableAdams.GammaSpaceHomotopyTheory.HighCellRelativeExcision

open StableAdams.GammaSpaceHomotopyTheory.Whitehead StableAdams.GammaSpaceHomotopyTheory.RelativeHomotopyGroupStructure.RelGroup StableAdams.GammaSpaceHomotopyTheory.TwoCellRelativeExcision StableAdams.GammaSpaceHomotopyTheory.TriangularSuspensionDiagram.Triple
  StableAdams.GammaSpaceHomotopyTheory.SignedWordHammockDiagram.Nested

/-! ### Weak four lemmas -/

theorem four_surj {G₂ G₃ G₄ G₅ H₂ H₃ H₄ H₅ : Type*} [Group G₂] [Group G₃] [Group G₄] [Group G₅]
    [Group H₂] [Group H₃] [Group H₄] [Group H₅]
    (i : G₂ →* G₃) (q : G₃ →* G₄) (d : G₄ →* G₅) (i' : H₂ →* H₃) (q' : H₃ →* H₄)
    (d' : H₄ →* H₅) (v₂ : G₂ →* H₂) (v₃ : G₃ →* H₃) (v₄ : G₄ →* H₄) (v₅ : G₅ →* H₅)
    (c₂ : v₃.comp i = i'.comp v₂) (c₃ : v₄.comp q = q'.comp v₃) (c₄ : v₅.comp d = d'.comp v₄)
    (ex₄ : Function.MulExact q d) (ex₃' : Function.MulExact i' q')
    (ex₄' : Function.MulExact q' d')
    (s₂ : Function.Surjective v₂) (s₄ : Function.Surjective v₄) (i₅ : Function.Injective v₅) :
    Function.Surjective v₃ := by
  intro y
  obtain ⟨x, hx⟩ := s₄ (q' y)
  have h1 : d' (q' y) = 1 := (ex₄' (q' y)).2 ⟨y, rfl⟩
  have h2 : v₅ (d x) = 1 := by
    have := congrArg (fun φ => φ x) c₄
    simp only [MonoidHom.coe_comp, Function.comp_apply] at this
    rw [this, hx, h1]
  have h3 : d x = 1 := i₅ (h2.trans (map_one v₅).symm)
  obtain ⟨z, rfl⟩ := (ex₄ x).1 h3
  have h4 : q' (v₃ z) = q' y := by
    have := congrArg (fun φ => φ z) c₃
    simp only [MonoidHom.coe_comp, Function.comp_apply] at this
    rw [← this, hx]
  have h5 : q' (y * (v₃ z)⁻¹) = 1 := by rw [map_mul, map_inv, ← h4, mul_inv_cancel]
  obtain ⟨w, hw⟩ := (ex₃' _).1 h5
  obtain ⟨u, rfl⟩ := s₂ w
  refine ⟨i u * z, ?_⟩
  have := congrArg (fun φ => φ u) c₂
  simp only [MonoidHom.coe_comp, Function.comp_apply] at this
  rw [map_mul, this, hw, inv_mul_cancel_right]

theorem four_inj {G₁ G₂ G₃ G₄ H₁ H₂ H₃ H₄ : Type*} [Group G₁] [Group G₂] [Group G₃] [Group G₄]
    [Group H₁] [Group H₂] [Group H₃] [Group H₄]
    (d : G₁ →* G₂) (i : G₂ →* G₃) (q : G₃ →* G₄) (d' : H₁ →* H₂) (i' : H₂ →* H₃)
    (q' : H₃ →* H₄) (v₁ : G₁ →* H₁) (v₂ : G₂ →* H₂) (v₃ : G₃ →* H₃) (v₄ : G₄ →* H₄)
    (c₁ : v₂.comp d = d'.comp v₁) (c₂ : v₃.comp i = i'.comp v₂) (c₃ : v₄.comp q = q'.comp v₃)
    (ex₂ : Function.MulExact d i) (ex₃ : Function.MulExact i q) (ex₂' : Function.MulExact d' i')
    (s₁ : Function.Surjective v₁) (i₂ : Function.Injective v₂) (i₄ : Function.Injective v₄) :
    Function.Injective v₃ := by
  refine (injective_iff_map_eq_one v₃).2 fun z hz => ?_
  have h1 : v₄ (q z) = 1 := by
    have := congrArg (fun φ => φ z) c₃
    simp only [MonoidHom.coe_comp, Function.comp_apply] at this
    rw [this, hz, map_one]
  have h2 : q z = 1 := i₄ (h1.trans (map_one v₄).symm)
  obtain ⟨u, rfl⟩ := (ex₃ z).1 h2
  have h3 : i' (v₂ u) = 1 := by
    have := congrArg (fun φ => φ u) c₂
    simp only [MonoidHom.coe_comp, Function.comp_apply] at this
    rw [← this, hz]
  obtain ⟨w, hw⟩ := (ex₂' _).1 h3
  obtain ⟨t, rfl⟩ := s₁ w
  have h4 : v₂ (d t) = v₂ u := by
    have := congrArg (fun φ => φ t) c₁
    simp only [MonoidHom.coe_comp, Function.comp_apply] at this
    rw [this, hw]
  rw [← i₂ h4]
  exact (ex₂ _).2 ⟨t, rfl⟩

/-! ### Transfer along bijective comparisons -/

theorem transfer {Y₁ Y₂ Z₁ Z₂ : Type u} [TopologicalSpace Y₁] [TopologicalSpace Y₂]
    [TopologicalSpace Z₁] [TopologicalSpace Z₂] {A₁ : Set Y₁} {A₂ : Set Y₂} {B₁ : Set Z₁}
    {B₂ : Set Z₂} {a₁ : A₁} {a₂ : A₂} {b₁ : B₁} {b₂ : B₂} (L : BasedPairMap A₁ B₁ a₁ b₁)
    (e : BasedPairMap A₂ B₂ a₂ b₂) (ψ : BasedPairMap A₁ A₂ a₁ a₂) (ψ' : BasedPairMap B₁ B₂ b₁ b₂)
    (h : ψ'.comp L = e.comp ψ) (n : ℕ) (hψ : Function.Bijective (RelHomotopyGroup.mapHom n ψ))
    (hψ' : Function.Bijective (RelHomotopyGroup.mapHom n ψ')) :
    (Function.Surjective (RelHomotopyGroup.mapHom n e) →
        Function.Surjective (RelHomotopyGroup.mapHom n L)) ∧
      (Function.Injective (RelHomotopyGroup.mapHom n e) →
        Function.Injective (RelHomotopyGroup.mapHom n L)) := by
  have key : ∀ x, RelHomotopyGroup.mapHom n ψ' (RelHomotopyGroup.mapHom n L x) =
      RelHomotopyGroup.mapHom n e (RelHomotopyGroup.mapHom n ψ x) := by
    intro x
    have h1 := congrArg (fun φ => φ x) (RelHomotopyGroup.mapHom_comp (n := n) ψ' L)
    have h2 := congrArg (fun φ => φ x) (RelHomotopyGroup.mapHom_comp (n := n) e ψ)
    simp only [MonoidHom.coe_comp, Function.comp_apply] at h1 h2
    rw [h1, h2, h]
  refine ⟨fun hs y => ?_, fun hi x x' hxx' => ?_⟩
  · obtain ⟨w, hw⟩ := hs (RelHomotopyGroup.mapHom n ψ' y)
    obtain ⟨x, rfl⟩ := hψ.2 w
    exact ⟨x, hψ'.1 ((key x).trans hw)⟩
  · have := congrArg (RelHomotopyGroup.mapHom n ψ') hxx'
    rw [key, key] at this
    exact hψ.1 (hi this)

/-! ### The induction step -/

section Step

variable {X : Type u} [TopologicalSpace X] {P Q₁ Q₂ P' Q₁' Q₂' : Set X}

/-- The identification `(↥(rel Q₁ Q₂), BA) ≅ (Q₁, P)`. -/
def psi (hPQ₁ : P ⊆ Q₁) (hQ : Q₁ ⊆ Q₂) (p : X) (hp : p ∈ P) :
    BasedPairMap (BA (rel Q₁ Q₂) (rel P Q₂)) (rel P Q₁)
      (bA (rel Q₁ Q₂) (rel P Q₂) (fun z hz => hPQ₁ hz) (bp (hPQ₁.trans hQ) p hp))
      (bp hPQ₁ p hp) where
  toContinuousMap := ⟨fun z => ⟨(z : Q₂), z.2⟩,
    (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _⟩
  mapsTo' := fun _ hz => hz
  map_basepoint' := rfl

/-- Its inverse. -/
def psiInv (hPQ₁ : P ⊆ Q₁) (hQ : Q₁ ⊆ Q₂) (p : X) (hp : p ∈ P) :
    BasedPairMap (rel P Q₁) (BA (rel Q₁ Q₂) (rel P Q₂)) (bp hPQ₁ p hp)
      (bA (rel Q₁ Q₂) (rel P Q₂) (fun z hz => hPQ₁ hz) (bp (hPQ₁.trans hQ) p hp)) where
  toContinuousMap := ⟨fun z => ⟨⟨z, hQ z.2⟩, z.2⟩,
    (continuous_inclusion hQ).subtype_mk _⟩
  mapsTo' := fun _ hz => hz
  map_basepoint' := rfl

theorem psi_bijective (hPQ₁ : P ⊆ Q₁) (hQ : Q₁ ⊆ Q₂) (p : X) (hp : p ∈ P) (n : ℕ) :
    Function.Bijective (RelHomotopyGroup.mapHom n (psi hPQ₁ hQ p hp)) :=
  mapHom_bijective_of_inverse _ (psiInv hPQ₁ hQ p hp) (by apply BasedPairMap.ext; ext; rfl)
    (by apply BasedPairMap.ext; ext; rfl) n

/-- **The skeletal induction step.** -/
theorem PR_step {N M : ℕ} (hPQ₁ : P ⊆ Q₁) (hQ : Q₁ ⊆ Q₂) (hPQ₁' : P' ⊆ Q₁') (hQ' : Q₁' ⊆ Q₂')
    (hQ₁ : Q₁ ⊆ Q₁') (hQ₂ : Q₂ ⊆ Q₂') (hP : P ⊆ P')
    (h₁ : PR P Q₁ P' Q₁' N) (h₂ : PR Q₁ Q₂ Q₁' Q₂' M) (hNM : N ≤ M)
    (h₀ : ∀ (p : X) (hp : p ∈ P) (x : π_rel 2 Q₁ (rel P Q₁) (bp hPQ₁ p hp)), x = 1) :
    PR P Q₂ P' Q₂' N := by
  intro hPQ₂ hPQ₂' _ _ p hp
  -- the triples
  set A : Set Q₂ := rel Q₁ Q₂
  set B : Set Q₂ := rel P Q₂
  have hBA : B ⊆ A := fun z hz => hPQ₁ hz
  let b : B := bp hPQ₂ p hp
  set A' : Set Q₂' := rel Q₁' Q₂'
  set B' : Set Q₂' := rel P' Q₂'
  have hBA' : B' ⊆ A' := fun z hz => hPQ₁' hz
  let b' : B' := bp hPQ₂' p (hP hp)
  let F : TripleMap A B b A' B' b' :=
    ⟨⟨Set.inclusion hQ₂, continuous_inclusion hQ₂⟩, fun _ hz => hQ₁ hz, fun _ hz => hP hz, rfl⟩
  have hM : F.mapM = incl hPQ₂ hPQ₂' hQ₂ hP p hp := by apply BasedPairMap.ext; ext; rfl
  have hN : F.mapN (h := hBA) (h' := hBA') =
      incl hQ hQ' hQ₂ hQ₁ p (hPQ₁ hp) := by apply BasedPairMap.ext; ext; rfl
  have hL : (psi hPQ₁' hQ' p (hP hp)).comp (F.mapL (h := hBA) (h' := hBA')) =
      (incl hPQ₁ hPQ₁' hQ₁ hP p hp).comp (psi hPQ₁ hQ p hp) := by
    apply BasedPairMap.ext; ext; rfl
  have tL := fun n => transfer _ _ _ _ hL n (psi_bijective hPQ₁ hQ p hp n)
    (psi_bijective hPQ₁' hQ' p (hP hp) n)
  have E₁ := h₁ hPQ₁ hPQ₁' hQ₁ hP p hp
  have E₂ := h₂ hQ hQ' hQ₂ hQ₁ p (hPQ₁ hp)
  rw [← hN] at E₂
  rw [← hM]
  refine ⟨fun n hn => ?_, fun n hn => ?_⟩
  · -- surjectivity
    refine four_surj (homI A B hBA b (n + 1)) (homQ A B hBA b (n + 1)) (homD A B hBA b n)
      (homI A' B' hBA' b' (n + 1)) (homQ A' B' hBA' b' (n + 1)) (homD A' B' hBA' b' n)
      (RelHomotopyGroup.mapHom (n + 1) (F.mapL (h := hBA) (h' := hBA')))
      (RelHomotopyGroup.mapHom (n + 1) F.mapM)
      (RelHomotopyGroup.mapHom (n + 1) (F.mapN (h := hBA) (h' := hBA')))
      (RelHomotopyGroup.mapHom n (F.mapL (h := hBA) (h' := hBA')))
      (natural_I F (n + 1)) (natural_Q F (n + 1)) (natural_D F n)
      (exact_top A B hBA b n) (exact_middle A' B' hBA' b' n) (exact_top A' B' hBA' b' n)
      ((tL (n + 1)).1 (E₁.1 n hn)) (E₂.1 n (hn.trans hNM)) ?_
    rcases n with _ | n
    · intro x y _
      have hx := h₀ p hp (RelHomotopyGroup.mapHom 0 (psi hPQ₁ hQ p hp) x)
      have hy := h₀ p hp (RelHomotopyGroup.mapHom 0 (psi hPQ₁ hQ p hp) y)
      exact (psi_bijective hPQ₁ hQ p hp 0).1 (hx.trans hy.symm)
    · exact (tL (n + 1)).2 (E₁.2 n (by omega))
  · -- injectivity
    exact four_inj (homD A B hBA b (n + 1)) (homI A B hBA b (n + 1)) (homQ A B hBA b (n + 1))
      (homD A' B' hBA' b' (n + 1)) (homI A' B' hBA' b' (n + 1)) (homQ A' B' hBA' b' (n + 1))
      (RelHomotopyGroup.mapHom (n + 2) (F.mapN (h := hBA) (h' := hBA')))
      (RelHomotopyGroup.mapHom (n + 1) (F.mapL (h := hBA) (h' := hBA')))
      (RelHomotopyGroup.mapHom (n + 1) F.mapM)
      (RelHomotopyGroup.mapHom (n + 1) (F.mapN (h := hBA) (h' := hBA')))
      (natural_D F (n + 1)) (natural_I F (n + 1)) (natural_Q F (n + 1))
      (exact_bottom A B hBA b (n + 1)) (exact_middle A B hBA b n)
      (exact_bottom A' B' hBA' b' (n + 1))
      (E₂.1 (n + 1) (by omega)) ((tL (n + 1)).2 (E₁.2 n hn)) (E₂.2 n (by omega))

end Step

end StableAdams.GammaSpaceHomotopyTheory.HighCellRelativeExcision
