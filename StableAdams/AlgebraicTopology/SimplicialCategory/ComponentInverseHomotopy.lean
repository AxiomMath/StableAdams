module

public import StableAdams.AlgebraicTopology.SimplicialCategory.ComponentInverse
public import StableAdams.AlgebraicTopology.SimplicialSet.WeakHomotopyEquivalence.SimplicialHomotopy
import Mathlib.Tactic.Lemma
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Component inverses without a Kan hypothesis

In an arbitrary simplicial category `C` (objects `O`, hom simplicial sets `C(a, b)`), an edge
`e : p → q` of `C(a, a)` gives an actual product-cylinder homotopy `pre p ≃ pre q`
(composition with `e(t)`), and similarly on the other side. Hence a component equality
`[p] = [q]` (a finite zigzag of edges) gives a finite zigzag of homotopies. If `f : a → b` is
invertible in `π₀ C` with inverse represented by `g`, the composites `g^* f^*`, `f^* g^*`, `f_* g_*`,
`g_* f_*` are joined to identities by such zigzags, so the retained theorem
`simplicial_homotopy_equivalence_weak` (realization + three-composite cancellation) proves that all
four maps are Kan–Quillen weak equivalences. No Kan hypothesis is used.
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite

namespace StableAdams.SectionedFibrationClassification

namespace CompCat

universe v u

open SSet Binerve SimpComp SimpWeak StableAdams.GammaSpaceHomotopyTheory

variable {O : Type u} [EnrichedCategory SSet.{v} O]


/-- An edge `p → q` of `C(a, a)` gives a homotopy `pre p ≃ pre q` on `C(a, z)`. -/
def preHomotopy {a : O} {p q : (H a a) _⦋0⦌} (e : (H a a).Edge p q) (z : O) :
    SSet.Homotopy (pre p z) (pre q z) :=
  ⟨preHom e z, preHom_zero e z, preHom_one e z, by ext U ⟨⟨x, hx⟩, _⟩; exact hx.elim⟩

/-- An edge `p → q` of `C(b, b)` gives a homotopy `post p ≃ post q` on `C(z, b)`. -/
def postHomotopy {b : O} {p q : (H b b) _⦋0⦌} (e : (H b b).Edge p q) (z : O) :
    SSet.Homotopy (post p z) (post q z) :=
  ⟨postHom e z, postHom_zero e z, postHom_one e z, by ext U ⟨⟨x, hx⟩, _⟩; exact hx.elim⟩

/-- **Component equality gives a zigzag of homotopies** (precomposition). -/
lemma pre_simpHomotopic {a : O} {p q : (H a a) _⦋0⦌} (h : SSet.π₀.mk p = SSet.π₀.mk q) (z : O) :
    SimpHomotopic (pre p z) (pre q z) := by
  rw [SSet.π₀.mk_eq_mk_iff] at h
  induction h with
  | rel x y e => exact SimpHomotopic.of_homotopy (preHomotopy e.some z)
  | refl x => exact Relation.EqvGen.refl _
  | symm x y _ ih => exact Relation.EqvGen.symm _ _ ih
  | trans x y w _ _ ih ih' => exact Relation.EqvGen.trans _ _ _ ih ih'

/-- **Component equality gives a zigzag of homotopies** (postcomposition). -/
lemma post_simpHomotopic {b : O} {p q : (H b b) _⦋0⦌} (h : SSet.π₀.mk p = SSet.π₀.mk q) (z : O) :
    SimpHomotopic (post p z) (post q z) := by
  rw [SSet.π₀.mk_eq_mk_iff] at h
  induction h with
  | rel x y e => exact SimpHomotopic.of_homotopy (postHomotopy e.some z)
  | refl x => exact Relation.EqvGen.refl _
  | symm x y _ ih => exact Relation.EqvGen.symm _ _ ih
  | trans x y w _ _ ih ih' => exact Relation.EqvGen.trans _ _ _ ih ih'

/-- **Component inverses give weak equivalences, without a Kan hypothesis.** For any simplicial
category and a vertex `f : a → b` with a component inverse represented by `g`
(`[f ∘ g] = [1_a]`, `[g ∘ f] = [1_b]`, diagrammatic order), `f^*, g^*, f_*, g_*` are Kan–Quillen
weak equivalences, and the composites are joined to identities by zigzags of actual homotopies. -/
theorem component_inverse_weak_nonKan {a b : O} (f : (H a b) _⦋0⦌) (g : (H b a) _⦋0⦌)
    (h₁ : π₀comp (SSet.π₀.mk f) (SSet.π₀.mk g) = SSet.π₀.mk (lid 0 a))
    (h₂ : π₀comp (SSet.π₀.mk g) (SSet.π₀.mk f) = SSet.π₀.mk (lid 0 b)) (z : O) :
    (SimpHomotopic (pre g z ≫ pre f z) (𝟙 _) ∧ SimpHomotopic (pre f z ≫ pre g z) (𝟙 _) ∧
      SimpHomotopic (post f z ≫ post g z) (𝟙 _) ∧ SimpHomotopic (post g z ≫ post f z) (𝟙 _)) ∧
    (SSetW.IsWeakEquivalence (pre f z) ∧ SSetW.IsWeakEquivalence (pre g z)) ∧
    (SSetW.IsWeakEquivalence (post f z) ∧ SSetW.IsWeakEquivalence (post g z)) := by
  have e₁ : SimpHomotopic (pre g z ≫ pre f z) (𝟙 _) := by
    rw [pre_pre, ← pre_lid a z]; exact pre_simpHomotopic h₁ z
  have e₂ : SimpHomotopic (pre f z ≫ pre g z) (𝟙 _) := by
    rw [pre_pre, ← pre_lid b z]; exact pre_simpHomotopic h₂ z
  have e₃ : SimpHomotopic (post f z ≫ post g z) (𝟙 _) := by
    rw [post_post, ← post_lid z a]; exact post_simpHomotopic h₁ z
  have e₄ : SimpHomotopic (post g z ≫ post f z) (𝟙 _) := by
    rw [post_post, ← post_lid z b]; exact post_simpHomotopic h₂ z
  exact ⟨⟨e₁, e₂, e₃, e₄⟩, simplicial_homotopy_equivalence_weak _ _ e₂ e₁,
    simplicial_homotopy_equivalence_weak _ _ e₃ e₄⟩

/-- An object of `C` as an object of `π₀ C`. -/
def P (a : O) : Pi0Cat O := a

/-- The arrow of `π₀ C` represented by a vertex. -/
def vArr {a b : O} (f : (H a b) _⦋0⦌) : P a ⟶ P b := SSet.π₀.mk f

lemma vArr_comp {a b c : O} (f : (H a b) _⦋0⦌) (g : (H b c) _⦋0⦌) :
    vArr f ≫ vArr g = vArr (lcomp 0 f g) := rfl

lemma vArr_id (a : O) : 𝟙 (P a) = vArr (lid 0 a) := rfl

/-- Invertibility in the category `π₀ C` is the existence of a component inverse vertex. -/
lemma isIso_vArr_iff {a b : O} (f : (H a b) _⦋0⦌) :
    IsIso (vArr f) ↔ ∃ g : (H b a) _⦋0⦌, π₀comp (SSet.π₀.mk f) (SSet.π₀.mk g) = SSet.π₀.mk (lid 0 a) ∧
      π₀comp (SSet.π₀.mk g) (SSet.π₀.mk f) = SSet.π₀.mk (lid 0 b) := by
  constructor
  · intro hf
    obtain ⟨g, hg⟩ := SSet.π₀.mk_surjective (inv (vArr f))
    refine ⟨g, ?_, ?_⟩
    · change vArr f ≫ SSet.π₀.mk g = 𝟙 (P a)
      rw [hg]; exact IsIso.hom_inv_id _
    · change SSet.π₀.mk g ≫ vArr f = 𝟙 (P b)
      rw [hg]; exact IsIso.inv_hom_id _
  · rintro ⟨g, h₁, h₂⟩
    exact ⟨⟨SSet.π₀.mk g, h₁, h₂⟩⟩

/-- **Composition with a vertex invertible in `π₀ C` is weak on every hom**, in any simplicial
category (no local Kan hypothesis). -/
theorem pre_post_weak_of_isIso {a b : O} (f : (H a b) _⦋0⦌) (hf : IsIso (vArr f)) (z : O) :
    SSetW.IsWeakEquivalence (pre f z) ∧ SSetW.IsWeakEquivalence (post f z) := by
  obtain ⟨g, h₁, h₂⟩ := (isIso_vArr_iff f).1 hf
  obtain ⟨-, ⟨h, -⟩, ⟨h', -⟩⟩ := component_inverse_weak_nonKan f g h₁ h₂ z
  exact ⟨h, h'⟩

end CompCat

end StableAdams.SectionedFibrationClassification
