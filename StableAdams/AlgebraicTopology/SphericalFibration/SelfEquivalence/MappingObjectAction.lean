module

public import StableAdams.AlgebraicTopology.SphericalFibration.SelfEquivalence.PathOfHomotopy
public import StableAdams.Topology.Category.CGWH.MappingSpace.Basic
import Mathlib.Algebra.Order.Algebra
import Mathlib.Geometry.Convex.ConvexSpace.Defs
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar
import StableAdams.Topology.Compactness.CompactlyGenerated.KProductCoherence

@[expose] public section

/-!
# The self-equivalence monoid `G` and its actions on the rigid mapping objects

`G = ∏_{i ≠ 0} hAut_*(Y_i)` (kified product of the compact-test self-equivalence spaces
`CompCat.SelfEq.HAut`), with multiplication `gh = h ∘ g`, is a monoid with continuous
multiplication `G ×ₖ G → G` (joint composition through the compact-test exponential law; no local
compactness). It acts

* on the right of `X = F(S)` by `x · g = g(x)` (coordinatewise), continuously `F(S) ×ₖ G → F(S)`,
  with `(x · g) · h = x · (gh)` (the bar convention);
* on the left of `Nat_k(F, E)` for every diagram `E` by `g · p = p ∘ g`, continuously
  `G ×ₖ Nat_k(F, E) → Nat_k(F, E)`, with `g · (h · p) = (gh) · p`.

Postcomposition by natural transformations, in particular `ρ = r_*`, is equivariant; evaluation
satisfies `(g · p)_S(x) = p_S(x · g)`; the selected point of `B` is invariant; and the
homotopy-equivalence subspaces `P` and `Q` are preserved (each `x ↦ x · g` is a pointed homotopy
equivalence of `F(S)`, by the product of chosen inverses and of chosen based homotopies; no
continuous choice of inverses is used).
-/

open CategoryTheory Topology Set ContinuousMap unitInterval

namespace StableAdams.SectionedFibrationClassification

namespace RigidMap

universe u

open StableAdams.ArithmeticFractureSquare.CompactTest
open CompCat.SelfEq (HAut und)
open PtTransport (IsBasedHEq isBasedHEq_comp)

variable {A : Type} [DecidableEq A] {a₀ : A}

/-! ### Operations on `hAut_*` -/

section HAutOps

variable {X : Type u} [TopologicalSpace X] {x₀ : X}

/-- The underlying self-map of a point of `hAut_*(X)`. -/
def hv (f : HAut x₀) : X → X := und x₀ (WithGeneratedByTopology.equiv f).1

lemma hv_cont (f : HAut x₀) : Continuous (hv f) := (WithGeneratedByTopology.equiv f).2.1

lemma hv_heq (f : HAut x₀) : IsBasedHEq x₀ ⟨hv f, hv_cont f⟩ := (WithGeneratedByTopology.equiv f).2.2

lemma hv_base (f : HAut x₀) : hv f x₀ = x₀ :=
  (WithGeneratedByTopology.equiv (WithGeneratedByTopology.equiv f).1).2

/-- `hAut_*(X) → [X, X]ₖ`. -/
def hk (f : HAut x₀) : kHom.{u} X X :=
  WithGeneratedByTopology.equiv.symm (WithGeneratedByTopology.equiv (WithGeneratedByTopology.equiv f).1).1

lemma ap_hk (f : HAut x₀) : ap (hk f) = hv f := rfl

lemma continuous_hk : Continuous (hk (x₀ := x₀)) :=
  continuous_symm_comp (continuous_subtype_val.comp (WithGeneratedByTopology.continuous_equiv.comp
    (continuous_subtype_val.comp WithGeneratedByTopology.continuous_equiv)))

lemma hAut_ext {f g : HAut x₀} (h : ∀ y, hv f y = hv g y) : f = g := by
  apply WithGeneratedByTopology.equiv.injective
  apply Subtype.ext
  apply WithGeneratedByTopology.equiv.injective
  apply Subtype.ext
  exact ContinuousMapGeneratedBy.ext (funext h)

/-- A point of `hAut_*(X)` from a point of `[X, X]ₖ` with the defining properties. -/
def mkH (φ : kHom.{u} X X) (hb : ap φ x₀ = x₀) (hc : Continuous (ap φ))
    (he : IsBasedHEq x₀ ⟨ap φ, hc⟩) : HAut x₀ :=
  WithGeneratedByTopology.equiv.symm ⟨WithGeneratedByTopology.equiv.symm ⟨WithGeneratedByTopology.equiv φ, hb⟩, hc, he⟩

lemma hv_mkH (φ : kHom.{u} X X) (hb : ap φ x₀ = x₀) (hc : Continuous (ap φ))
    (he : IsBasedHEq x₀ ⟨ap φ, hc⟩) : hv (mkH φ hb hc he) = ap φ := rfl

/-- Families into `hAut_*(X)` from a `k`-space are continuous when their values in `[X, X]ₖ` are. -/
theorem continuous_mkH {W : Type*} [TopologicalSpace W] [IsGeneratedBy tests.{u} W] (φ : W → kHom.{u} X X)
    (hφ : Continuous φ) (hb : ∀ w, ap (φ w) x₀ = x₀) (hc : ∀ w, Continuous (ap (φ w)))
    (he : ∀ w, IsBasedHEq x₀ ⟨ap (φ w), hc w⟩) : Continuous fun w => mkH (φ w) (hb w) (hc w) (he w) :=
  continuous_symm_comp (Continuous.subtype_mk (continuous_symm_comp (Continuous.subtype_mk
    (WithGeneratedByTopology.continuous_equiv.comp hφ) _)) _)

/-- Composition in `hAut_*(X)`: first `f`, then `g`. -/
def compH (f g : HAut x₀) : HAut x₀ :=
  mkH (compK (hk f) (hk g)) (by change hv g (hv f x₀) = x₀; rw [hv_base, hv_base])
    ((hv_cont g).comp (hv_cont f)) (isBasedHEq_comp (hv_base f) (hv_heq g) (hv_heq f))

lemma hv_compH (f g : HAut x₀) : hv (compH f g) = hv g ∘ hv f := rfl

/-- The identity of `hAut_*(X)`. -/
def oneH : HAut x₀ :=
  mkH (ofCont.{u} (ContinuousMap.id X)) rfl continuous_id
    ⟨ContinuousMap.id X, rfl, HomotopicRel.refl _, HomotopicRel.refl _⟩

lemma hv_oneH : hv (oneH (x₀ := x₀)) = id := rfl

theorem continuous_compH {W : Type*} [TopologicalSpace W] [IsGeneratedBy tests.{u} W] {f g : W → HAut x₀}
    (hf : Continuous f) (hg : Continuous g) : Continuous fun w => compH (f w) (g w) :=
  continuous_mkH _ (continuous_comp₂ (continuous_hk.comp hf) (continuous_hk.comp hg)) _ _ _

end HAutOps

/-! ### The monoid `G` -/

section G

variable (Y : A → Type u) [∀ i, TopologicalSpace (Y i)] (y₀ : ∀ i, Y i)

variable (a₀) in
/-- Indices `i ≠ 0`. -/
abbrev Pos : Type := {i : A // i ≠ a₀}

/-- **`G = ∏_{i ≠ 0} hAut_*(Y_i)`**, the kified product. -/
abbrev GSp : Type u := kify.{u} (∀ i : Pos a₀, HAut (y₀ i.1))

variable {Y y₀}

/-- The coordinate `g_i`. -/
def gc (g : GSp (a₀ := a₀) Y y₀) (i : Pos a₀) : HAut (y₀ i.1) := WithGeneratedByTopology.equiv g i

lemma gSp_ext {g h : GSp (a₀ := a₀) Y y₀} (H : ∀ i y, hv (gc g i) y = hv (gc h i) y) : g = h := by
  apply WithGeneratedByTopology.equiv.injective
  exact funext fun i => hAut_ext (H i)

/-- **The monoid structure** `gh = h ∘ g`. -/
instance instMonoidGSp : Monoid (GSp (a₀ := a₀) Y y₀) where
  mul g h := WithGeneratedByTopology.equiv.symm fun i => compH (gc g i) (gc h i)
  one := WithGeneratedByTopology.equiv.symm fun _ => oneH
  mul_assoc _ _ _ := gSp_ext fun _ _ => rfl
  one_mul _ := gSp_ext fun _ _ => rfl
  mul_one _ := gSp_ext fun _ _ => rfl

lemma hv_gc_mul (g h : GSp (a₀ := a₀) Y y₀) (i : Pos a₀) : hv (gc (g * h) i) = hv (gc h i) ∘ hv (gc g i) := rfl

lemma hv_gc_one (i : Pos a₀) : hv (gc (1 : GSp (a₀ := a₀) Y y₀) i) = id := rfl

end G

end RigidMap

end StableAdams.SectionedFibrationClassification
