module

public import Mathlib.Topology.Homotopy.Basic
public import StableAdams.Topology.Homotopy.Cofibration.CompactlyGenerated
import Mathlib.Algebra.Order.Algebra
import Mathlib.Geometry.Convex.ConvexSpace.Defs
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar

@[expose] public section

/-!
# Transport of based mapping spaces along fixed based homeomorphisms

For fixed based homeomorphisms `a : A ≅ A'` and `b : B ≅ B'`, conjugation `f ↦ b f a⁻¹` is a
homeomorphism between the k-ified based compact-open mapping spaces `Map_*(A, B)` and
`Map_*(A', B')`, with inverse `g ↦ b⁻¹ g a` (no local compactness is used: it is the compact-open
arrow congruence, restricted to based maps and k-ified). For `A = B`, `A' = B'`, `a = b` it restricts to
an isomorphism of monoids and homeomorphism of the based homotopy self-equivalence spaces
`hAut_*(A) ≅ hAut_*(A')` (conjugating based inverse homotopies by `a`), and so transports their
value-unit subspaces and inverse-pair spaces by homeomorphisms.
-/

open TopologicalSpace Set ContinuousMap

namespace StableAdams.SectionedFibrationClassification

universe u

namespace PtTransport

variable {A B A' B' : Type u} [TopologicalSpace A] [TopologicalSpace B] [TopologicalSpace A']
  [TopologicalSpace B']

variable (a₀ : A) (b₀ : B)

variable {a₀ b₀} {a₀' : A'} {b₀' : B'}

/-! ### Based homotopy self-equivalences -/

/-- Precomposition of a relative homotopy. -/
lemma homotopicRel_precomp {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    {f₀ f₁ : C(Y, Z)} {S : Set Y} {T : Set X} (h : f₀.HomotopicRel f₁ S) (g : C(X, Y)) (hg : MapsTo g T S) :
    (f₀.comp g).HomotopicRel (f₁.comp g) T :=
  h.map fun F => ⟨F.toHomotopy.compContinuousMap g, fun t x hx => F.prop t (g x) (hg hx)⟩

variable (a₀)

/-- `f` is a based homotopy equivalence: a based `g` with `g f ≃ 1 ≃ f g` relative to the basepoint. -/
def IsBasedHEq (f : C(A, A)) : Prop :=
  ∃ g : C(A, A), g a₀ = a₀ ∧ (g.comp f).HomotopicRel (ContinuousMap.id A) {a₀} ∧
    (f.comp g).HomotopicRel (ContinuousMap.id A) {a₀}

variable {a₀}

lemma isBasedHEq_comp {f g : C(A, A)} (hg₀ : g a₀ = a₀) (hf : IsBasedHEq a₀ f) (hg : IsBasedHEq a₀ g) :
    IsBasedHEq a₀ (f.comp g) := by
  obtain ⟨f', hf'₀, hf₁, hf₂⟩ := hf
  obtain ⟨g', hg'₀, hg₁, hg₂⟩ := hg
  have hfix : ∀ {h : C(A, A)}, h a₀ = a₀ → MapsTo h {a₀} {a₀} := fun hh x hx => by
    rw [Set.mem_singleton_iff.1 hx, hh]; rfl
  refine ⟨g'.comp f', by change g' (f' a₀) = a₀; rw [hf'₀, hg'₀], ?_, ?_⟩
  · have h1 := homotopicRel_precomp (hf₁.comp_continuousMap g') g (hfix hg₀)
    exact h1.trans hg₁
  · have h1 := homotopicRel_precomp (hg₂.comp_continuousMap f) f' (hfix hf'₀)
    exact h1.trans hf₂

variable (a₀)

/-- Based homotopy self-equivalences with the compact-open subspace topology. -/
def HAutSub : Type u := {f : C(A, A) // f a₀ = a₀ ∧ IsBasedHEq a₀ f}

instance : TopologicalSpace (HAutSub a₀) := inferInstanceAs (TopologicalSpace {f : C(A, A) // _})

instance : Monoid (HAutSub a₀) where
  mul f g := ⟨f.1.comp g.1, by change f.1 (g.1 a₀) = a₀; rw [g.2.1, f.2.1], isBasedHEq_comp g.2.1 f.2.2 g.2.2⟩
  one := ⟨ContinuousMap.id A, rfl, ContinuousMap.id A, rfl, HomotopicRel.refl _, HomotopicRel.refl _⟩
  mul_assoc _ _ _ := rfl
  one_mul _ := rfl
  mul_one _ := rfl

/-- **The based homotopy self-equivalence space** `hAut_*(A)`: k-ified, a monoid under composition. -/
def HAut : Type u := KSpace (HAutSub a₀)

instance : Monoid (HAut a₀) := inferInstanceAs (Monoid (HAutSub a₀))

instance : TopologicalSpace (HAut a₀) := inferInstanceAs (TopologicalSpace (KSpace (HAutSub a₀)))

instance : UCompactlyGeneratedSpace.{u} (HAut a₀) := inferInstanceAs (UCompactlyGeneratedSpace (KSpace _))

variable {a₀}

/-- Conjugation of a single map. -/
def conjMap (a : A ≃ₜ A') (f : C(A, A)) : C(A', A') := (a : C(A, A')).comp (f.comp (a.symm : C(A', A)))

lemma isBasedHEq_conj (a : A ≃ₜ A') (ha : a a₀ = a₀') {f : C(A, A)} (hf : IsBasedHEq a₀ f) :
    IsBasedHEq a₀' (conjMap a f) := by
  obtain ⟨g, hg₀, h₁, h₂⟩ := hf
  have ha' : a.symm a₀' = a₀ := by rw [← ha, Homeomorph.symm_apply_apply]
  have hmaps : MapsTo (a.symm : C(A', A)) {a₀'} {a₀} := fun x hx => by
    rw [Set.mem_singleton_iff.1 hx]; exact ha'
  have key : ∀ {p q : C(A, A)}, p.HomotopicRel q {a₀} →
      ((a : C(A, A')).comp (p.comp (a.symm : C(A', A)))).HomotopicRel
        ((a : C(A, A')).comp (q.comp (a.symm : C(A', A)))) {a₀'} := fun h =>
    homotopicRel_precomp (h.comp_continuousMap (a : C(A, A'))) _ hmaps
  have hid : (a : C(A, A')).comp ((ContinuousMap.id A).comp (a.symm : C(A', A))) = ContinuousMap.id A' := by
    ext x; exact a.apply_symm_apply x
  have hcomp : ∀ p q : C(A, A), (conjMap a p).comp (conjMap a q) = (a : C(A, A')).comp ((p.comp q).comp
      (a.symm : C(A', A))) := fun p q => by
    ext x; simp [conjMap]
  refine ⟨conjMap a g, by change a (g (a.symm a₀')) = a₀'; rw [ha', hg₀, ha], ?_, ?_⟩
  · rw [hcomp, ← hid]; exact key h₁
  · rw [hcomp, ← hid]; exact key h₂

end PtTransport

end StableAdams.SectionedFibrationClassification
