module

public import StableAdams.AlgebraicTopology.SphericalFibration.SelfEquivalence.MappingObjectAction
public import Mathlib.AlgebraicTopology.SingularSet
import Mathlib.Tactic.Lemma
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# `hAut_*(A)` as a one-object CGWH category and its singular enrichment

The compact-test self-equivalence space `hAut_*(A) = CompCat.SelfEq.HAut a₀` is a monoid
under composition `compH` (first `f`, then `g`), with continuous composition
`hAut_*(A) ×ₖ hAut_*(A) → hAut_*(A)` through the compact-test exponential law (no local compactness),
and CGWH when `A` is weak Hausdorff. Its singular enrichment is the one-object simplicial category
`HAutObj a₀` with hom `Sing hAut_*(A)` and composition of simplices `t ↦ σ(t) ∘ τ(t)` (continuous
because the topological simplices are compact Hausdorff, hence `k`-spaces); it is locally Kan.
Vertex composition is `compH`, the identity vertex is the identity.

**Final `π₀` invertibility.** For based maps `f, g` with based homotopies `g ∘ f ≃ 1`, `f ∘ g ≃ 1`,
the paths of `CompCat.SelfEq.inverse_pair_paths` (compact-test exponential; no continuous choice of
inverses) show that `[f]` is invertible in `π₀` of this singular enrichment with inverse `[g]`; pre-
and postcomposition are then simplicial homotopy equivalences and Kan–Quillen weak equivalences.
-/

open CategoryTheory Simplicial Opposite Topology unitInterval

namespace StableAdams.SectionedFibrationClassification

namespace RigidMap

universe u

open StableAdams.ArithmeticFractureSquare.CompactTest
open CompCat.SelfEq (HAut und)
open PtTransport (IsBasedHEq)
open SSet

variable {X : Type u} [TopologicalSpace X] {x₀ : X}

/-! ### Monoid laws and continuity -/

lemma compH_assoc (f g h : HAut x₀) : compH (compH f g) h = compH f (compH g h) := hAut_ext fun _ => rfl

lemma compH_oneH (f : HAut x₀) : compH f oneH = f := hAut_ext fun _ => rfl

lemma oneH_compH (f : HAut x₀) : compH oneH f = f := hAut_ext fun _ => rfl

/-- **Composition `hAut_*(A) ×ₖ hAut_*(A) → hAut_*(A)` is continuous.** -/
theorem continuous_compH_kProd :
    Continuous fun q : kProd.{u} (HAut x₀) (HAut x₀) =>
      compH (WithGeneratedByTopology.equiv q).1 (WithGeneratedByTopology.equiv q).2 :=
  continuous_compH continuous_kProd_fst continuous_kProd_snd

/-! ### The singular enrichment -/

variable (x₀) in
/-- The hom simplicial set `Sing hAut_*(A)`. -/
noncomputable abbrev SH : SSet.{u} := TopCat.toSSet.obj (TopCat.of (HAut x₀))

/-- A based map with a based homotopy inverse, as a point of `hAut_*(A)`. -/
def ofMap (f : C(X, X)) (hf : f x₀ = x₀) (he : IsBasedHEq x₀ f) : HAut x₀ :=
  mkH (ofCont.{u} f) hf f.continuous he

lemma hv_ofMap (f : C(X, X)) (hf : f x₀ = x₀) (he : IsBasedHEq x₀ f) : hv (ofMap f hf he) = f := rfl

/-- A path in `hAut_*(A)` with prescribed endpoint maps. -/
def pathOf (γ : C(I, HAut x₀)) {a b : HAut x₀} (h₀ : ∀ y, hv (γ 0) y = hv a y) (h₁ : ∀ y, hv (γ 1) y = hv b y) :
    Path a b where
  toContinuousMap := γ
  source' := hAut_ext h₀
  target' := hAut_ext h₁

end RigidMap

end StableAdams.SectionedFibrationClassification
