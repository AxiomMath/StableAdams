module

public import StableAdams.AlgebraicTopology.SphericalFibration.SelfEquivalence.HomeomorphConjugation
public import StableAdams.Topology.Compactness.CompactlyGenerated.Exponential
import Mathlib.Algebra.Order.Algebra
import Mathlib.Geometry.Convex.ConvexSpace.Defs
import Mathlib.Tactic.Lemma
import StableAdams.Topology.Compactness.CompactlyGenerated.KProductQuotientMap

@[expose] public section

/-!
# The self-equivalence example: based homotopies give paths in `hAut_*`

Compact-test conventions of `StableAdams.ArithmeticFractureSquare.CompactTest` (test universe `u`):
`Map_*(A, A) = k{f ∈ Hom_C(A, A) | f a₀ = a₀}` (`MapStar`), and the self-equivalence space
`hAut_*(A) = k{f ∈ Map_*(A, A) | f is a based homotopy equivalence}`, the `k`-ification of the ordinary
subspace. A based homotopy `F : I × A → A` from `φ` to `ψ` (relative to the basepoint) is a pointed
family on `A ×ₖ I`, so the pointed exponential law `pointedFamilyEquiv` turns it into a
continuous path `I → Map_*(A, A)` with value `F_t` at `t`. If `ψ` is a based homotopy equivalence,
then every `F_t` is one (restrict and reparametrize `[t, 1]` to get `F_t ≃ ψ`, and compose with an
inverse of `ψ`), so the path lies in the self-equivalence locus; the kified subspace map criterion
(`toKify`) gives continuity into `hAut_*(A)`. No continuous choice of inverses along the path is used.
-/

open Topology ContinuousMap unitInterval

namespace StableAdams.SectionedFibrationClassification

namespace CompCat

namespace SelfEq

universe u

open StableAdams.ArithmeticFractureSquare.CompactTest PtTransport

/-- The parameter interval in the test universe. -/
abbrev J : Type u := ULift.{u} I

instance : IsGeneratedBy tests.{u} J.{u} := isGeneratedBy_of_locallyCompact _

variable {A : Type u} [TopologicalSpace A] (a₀ : A)

/-- The underlying continuous self-map of a point of `Map_*(A, A)`. -/
def und (f : MapStar.{u} a₀ a₀) : A → A := (WithGeneratedByTopology.equiv f).1

/-- **The self-equivalence space** `hAut_*(A)`: the `k`-ified subspace of based homotopy
equivalences of `Map_*(A, A)`. -/
abbrev HAut : Type u :=
  kify.{u} {f : MapStar.{u} a₀ a₀ // ∃ hc : Continuous (und a₀ f), IsBasedHEq a₀ ⟨und a₀ f, hc⟩}

variable {a₀}

/-- The pointed family on `A ×ₖ I` of a based homotopy. -/
def family {φ ψ : C(A, A)} (F : HomotopyRel φ ψ {a₀}) (hφ : φ a₀ = a₀) : PointedFamily.{u} (T := J) a₀ a₀ :=
  ⟨⟨fun p => F ((WithGeneratedByTopology.equiv p).2.down, (WithGeneratedByTopology.equiv p).1),
    F.continuous.comp ((continuous_uliftDown.comp continuous_kProd_snd).prodMk continuous_kProd_fst)⟩,
    fun t => (F.eq_fst t.down rfl).trans hφ⟩

/-- **The path of maps of a based homotopy**, through the compact-test pointed exponential law. -/
def mapPath {φ ψ : C(A, A)} (F : HomotopyRel φ ψ {a₀}) (hφ : φ a₀ = a₀) : C(J, MapStar.{u} a₀ a₀) :=
  pointedFamilyEquiv a₀ a₀ (family F hφ)

lemma und_mapPath {φ ψ : C(A, A)} (F : HomotopyRel φ ψ {a₀}) (hφ : φ a₀ = a₀) (t : J) (a : A) :
    und a₀ (mapPath F hφ t) a = F (t.down, a) := rfl

/-- The stage `F_t` of a homotopy. -/
def stage {φ ψ : C(A, A)} (F : HomotopyRel φ ψ {a₀}) (t : I) : C(A, A) := F.toHomotopy.curry t

lemma stage_apply {φ ψ : C(A, A)} (F : HomotopyRel φ ψ {a₀}) (t : I) (a : A) : stage F t a = F (t, a) := rfl

/-- The reparametrization `s ↦ t + s (1 - t)` of `[0, 1]` onto `[t, 1]`. -/
def rep (t s : I) : I :=
  ⟨(t : ℝ) + s * (1 - t), by nlinarith [t.2.1, t.2.2, s.2.1, s.2.2], by nlinarith [t.2.1, t.2.2, s.2.1, s.2.2]⟩

lemma continuous_rep (t : I) : Continuous (rep t) :=
  (continuous_const.add (continuous_subtype_val.mul continuous_const)).subtype_mk _

/-- **Restricting and reparametrizing**: `F_t ≃ ψ` relative to the basepoint. -/
lemma stage_homotopicRel {φ ψ : C(A, A)} (F : HomotopyRel φ ψ {a₀}) (t : I) :
    (stage F t).HomotopicRel ψ {a₀} := by
  refine ⟨⟨⟨⟨fun p => F (rep t p.1, p.2), F.continuous.comp
      (((continuous_rep t).comp continuous_fst).prodMk continuous_snd)⟩, fun a => ?_, fun a => ?_⟩, ?_⟩⟩
  · change F (rep t 0, a) = F (t, a)
    congr 2; ext; simp [rep]
  · change F (rep t 1, a) = ψ a
    rw [show rep t 1 = 1 by ext; simp [rep]]; exact F.apply_one a
  · intro s x hx
    change F (rep t s, x) = F (t, x)
    rw [F.eq_fst _ hx, F.eq_fst _ hx]

lemma isBasedHEq_of_homotopicRel {f f' : C(A, A)} (h : f.HomotopicRel f' {a₀}) (hf' : IsBasedHEq a₀ f') :
    IsBasedHEq a₀ f := by
  obtain ⟨g, hg₀, h₁, h₂⟩ := hf'
  refine ⟨g, hg₀, (h.comp_continuousMap g).trans h₁, ?_⟩
  have hm : Set.MapsTo g {a₀} {a₀} := fun x hx => by rw [Set.mem_singleton_iff.1 hx, hg₀]; rfl
  exact (homotopicRel_precomp h g hm).trans h₂

/-- **Every stage of a based homotopy ending at a based homotopy equivalence is one.** -/
lemma isBasedHEq_stage {φ ψ : C(A, A)} (F : HomotopyRel φ ψ {a₀}) (hψ : IsBasedHEq a₀ ψ) (t : I) :
    IsBasedHEq a₀ (stage F t) :=
  isBasedHEq_of_homotopicRel (stage_homotopicRel F t) hψ

/-- **Based homotopies give paths in `hAut_*(A)`.** A based homotopy `F` from `φ` to a based homotopy
equivalence `ψ` gives a continuous map `γ : I → hAut_*(A)` with `γ(t) = F_t`, obtained from the
compact-test pointed exponential path `mapPath F` by the kified subspace criterion. In particular
`φ` is itself a based homotopy equivalence. -/
theorem hAut_path {φ ψ : C(A, A)} (F : HomotopyRel φ ψ {a₀}) (hφ : φ a₀ = a₀) (hψ : IsBasedHEq a₀ ψ) :
    ∃ γ : C(I, HAut a₀), (∀ t, (WithGeneratedByTopology.equiv (γ t)).1 = mapPath F hφ (ULift.up t)) ∧
      ∀ t a, und a₀ (WithGeneratedByTopology.equiv (γ t)).1 a = F (t, a) := by
  have hmem : ∀ s : J, ∃ hc : Continuous (und a₀ (mapPath F hφ s)),
      IsBasedHEq a₀ ⟨und a₀ (mapPath F hφ s), hc⟩ := fun s => ⟨(stage F s.down).continuous, isBasedHEq_stage F hψ s.down⟩
  let c : C(J, HAut a₀) := toKify.symm ⟨fun s => ⟨mapPath F hφ s, hmem s⟩,
    ((mapPath F hφ).continuous.subtype_mk _).continuousGeneratedBy⟩
  exact ⟨c.comp ⟨ULift.up, continuous_uliftUp⟩, fun _ => rfl, fun _ _ => rfl⟩

/-- **Inverse pairs give paths of composites to the identity in `hAut_*(A)`.** For based maps
`f, g` with based homotopies `F : g ∘ f ≃ 1` and `G : f ∘ g ≃ 1`, the maps `f, g, g ∘ f, f ∘ g`
are based homotopy equivalences and the compact-test exponential paths `t ↦ F_t`, `t ↦ G_t` lie in
`hAut_*(A)`, continuously for its stipulated kified subspace topology. -/
theorem inverse_pair_paths {f g : C(A, A)} (hf : f a₀ = a₀) (hg : g a₀ = a₀)
    (F : HomotopyRel (g.comp f) (ContinuousMap.id A) {a₀}) (G : HomotopyRel (f.comp g) (ContinuousMap.id A) {a₀}) :
    IsBasedHEq a₀ f ∧ IsBasedHEq a₀ g ∧
      (∃ γ : C(I, HAut a₀), ∀ t a, und a₀ (WithGeneratedByTopology.equiv (γ t)).1 a = F (t, a)) ∧
      (∃ γ : C(I, HAut a₀), ∀ t a, und a₀ (WithGeneratedByTopology.equiv (γ t)).1 a = G (t, a)) := by
  have hid : IsBasedHEq a₀ (ContinuousMap.id A) :=
    ⟨ContinuousMap.id A, rfl, HomotopicRel.refl _, HomotopicRel.refl _⟩
  have hgf : (g.comp f) a₀ = a₀ := by change g (f a₀) = a₀; rw [hf, hg]
  have hfg : (f.comp g) a₀ = a₀ := by change f (g a₀) = a₀; rw [hg, hf]
  obtain ⟨γ, -, hγ⟩ := hAut_path F hgf hid
  obtain ⟨δ, -, hδ⟩ := hAut_path G hfg hid
  exact ⟨⟨g, hg, ⟨F⟩, ⟨G⟩⟩, ⟨f, hf, ⟨G⟩, ⟨F⟩⟩, ⟨γ, hγ⟩, ⟨δ, hδ⟩⟩

end SelfEq

end CompCat

end StableAdams.SectionedFibrationClassification
