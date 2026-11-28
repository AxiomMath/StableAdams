module

public import StableAdams.Topology.MappingSpace.PushoutProductAdjunction
public import StableAdams.Topology.Homotopy.SerreFibration.TrivialFibration
import Mathlib.Data.Nat.Totient
import Mathlib.Data.Sym.Sym2.Init
import Mathlib.Geometry.Convex.ConvexSpace.Defs
import Mathlib.Tactic.ContinuousFunctionalCalculus
import Mathlib.Tactic.NormNum.GCD
import Mathlib.Tactic.Positivity.Finset
import StableAdams.Topology.Homotopy.HomotopyGroup.BasepointChange

@[expose] public section

/-!
# Homotopies of pointed mapping spaces and the compact-open comparison

* `precompStar_homotopic`: a pointed homotopy `f ≃ g` rel the basepoint induces a homotopy
  `f^* ≃ g^* : Map_*(B, Z) → Map_*(A, Z)`;
* `IsCubicalWeakEquivalence.of_homotopy`: cubical weak equivalences are invariant under homotopy;
* `homHomeomorphCompactOpen'`, `mapStarHomeomorph'`: for a compact Hausdorff `A` in any universe,
  the compact-test hom space `Hom_C(A, Z)` is `C(A, Z)` with the compact-open topology, so
  `Map_*(A, Z)` is `k C_*(A, Z)` (`CompactTest.homHomeomorphCompactOpen` requires
  `A` in the test universe; here `A : Type` and the test universe is arbitrary).
-/

open Topology Set unitInterval StableAdams.ArithmeticFractureSquare.Serre StableAdams.ArithmeticFractureSquare.CompactTest

noncomputable section

universe u v w x

namespace StableAdams.ArithmeticFractureSquare.SphereDegreeGen

/-! ### Homotopy invariance of cubical weak equivalences -/

section WeakEq

variable {X : Type v} {Y : Type w} [TopologicalSpace X] [TopologicalSpace Y]

/-- **Cubical weak equivalences are homotopy invariant.** -/
theorem IsCubicalWeakEquivalence.of_homotopy {f g : C(X, Y)} (H : f.Homotopy g)
    (hf : IsCubicalWeakEquivalence f) : IsCubicalWeakEquivalence g := by
  have tr : ∀ x, Joined (f x) (g x) := fun x => ⟨homotopyTrack H x⟩
  refine ⟨fun y => ?_, fun e e' h => ?_, fun n x => ?_⟩
  · obtain ⟨x, hx⟩ := hf.1 y
    exact ⟨x, (tr x).symm.trans hx⟩
  · exact hf.2.1 e e' ((tr e).trans (h.trans (tr e').symm))
  · have : StableAdams.CubicalRelativeHomotopy.HomotopyGroup.map (N := Fin n) g (rfl : g x = g x) =
        basepointChange (homotopyTrack H x) n ∘
          StableAdams.CubicalRelativeHomotopy.HomotopyGroup.map (N := Fin n) f (rfl : f x = f x) :=
      funext fun c => (basepointChange_homotopy H x n c).symm
    rw [this]
    exact (Equiv.bijective _).comp (hf.2.2 n x)

theorem IsCubicalWeakEquivalence.of_homotopic {f g : C(X, Y)} (H : f.Homotopic g)
    (hf : IsCubicalWeakEquivalence f) : IsCubicalWeakEquivalence g :=
  IsCubicalWeakEquivalence.of_homotopy H.some hf

end WeakEq

/-! ### Pointed homotopies act on pointed mapping spaces -/

section Precomp

variable {A : Type v} {B : Type w} [TopologicalSpace A] [TopologicalSpace B] {Z : Type x}
  [TopologicalSpace Z]

/-- Precomposition on the un-`k`-ified pointed hom spaces. -/
def precompSet {a₀ : A} {b₀ : B} (f : C(A, B)) (hf : f a₀ = b₀) (z₀ : Z) :
    C({φ : Hom.{u} B Z // φ b₀ = z₀}, {φ : Hom.{u} A Z // φ a₀ = z₀}) :=
  ⟨fun φ => ⟨precompHom.{u} f φ.1, (congrArg φ.1 hf).trans φ.2⟩,
    ((precompHom.{u} f).continuous.comp continuous_subtype_val).subtype_mk _⟩

theorem precompStar_eq_kifyMap {a₀ : A} {b₀ : B} (f : C(A, B)) (hf : f a₀ = b₀) (z₀ : Z) :
    precompStar.{u} f hf z₀ = kifyMap.{u} (precompSet.{u} f hf z₀) := rfl

/-- A homotopy `H : f ≃ g` rel `a₀` induces a homotopy `f^* ≃ g^*` of un-`k`-ified pointed hom
spaces, `(t, φ) ↦ φ ∘ H_t`. -/
def precompSetHomotopy {a₀ : A} {b₀ : B} {f g : C(A, B)} (hf : f a₀ = b₀) (hg : g a₀ = b₀)
    (H : f.HomotopyRel g {a₀}) (z₀ : Z) :
    (precompSet.{u} f hf z₀).Homotopy (precompSet.{u} g hg z₀) where
  toFun q := ⟨⟨fun a => q.2.1 (H (q.1, a)), fun _ ψ =>
      q.2.1.prop ((H.toContinuousMap.comp
        ((ContinuousMap.const _ q.1).prodMk (ContinuousMap.id A))).comp ψ)⟩, by
    change q.2.1 (H (q.1, a₀)) = z₀
    rw [H.eq_fst q.1 (mem_singleton a₀), hf]
    exact q.2.2⟩
  continuous_toFun := by
    refine Continuous.subtype_mk ?_ _
    rw [ContinuousMapGeneratedBy.continuous_iff]
    intro K ψ
    let M : CompHaus.{u} := CompHaus.of (I × tests K)
    let μ : C(tests M, B) := ⟨fun p : I × tests K => H (p.1, ψ p.2), by fun_prop⟩
    let G : C((I × {φ : Hom.{u} B Z // φ b₀ = z₀}) × tests K, Z) :=
      ⟨fun q => ContinuousMapGeneratedBy.precomp μ q.1.2.1 ((q.1.1, q.2) : I × tests K), by
        have h1 : Continuous fun q : (I × {φ : Hom.{u} B Z // φ b₀ = z₀}) × tests K =>
            ContinuousMapGeneratedBy.precomp (T := Z) μ q.1.2.1 :=
          (ContinuousMapGeneratedBy.continuous_precomp μ).comp
            (continuous_subtype_val.comp (continuous_snd.comp continuous_fst))
        have h2 : Continuous fun q : (I × {φ : Hom.{u} B Z // φ b₀ = z₀}) × tests K =>
            ((q.1.1, q.2) : tests M) :=
          (continuous_fst.comp continuous_fst).prodMk continuous_snd
        exact ContinuousEval.continuous_eval.comp (h1.prodMk h2)⟩
    convert (ContinuousMap.curry G).continuous using 1
    funext q
    ext l
    rfl
  map_zero_left φ := by
    apply Subtype.ext
    apply ContinuousMapGeneratedBy.ext
    funext a
    change φ.1 (H (0, a)) = φ.1 (f a)
    rw [H.apply_zero]
  map_one_left φ := by
    apply Subtype.ext
    apply ContinuousMapGeneratedBy.ext
    funext a
    change φ.1 (H (1, a)) = φ.1 (g a)
    rw [H.apply_one]

/-- **Pointed homotopies induce homotopies of pointed mapping spaces**: a homotopy `f ≃ g` rel the
basepoint gives `f^* ≃ g^* : Map_*(B, Z) → Map_*(A, Z)`. -/
theorem precompStar_homotopic {a₀ : A} {b₀ : B} {f g : C(A, B)} (hf : f a₀ = b₀)
    (hg : g a₀ = b₀) (H : f.HomotopyRel g {a₀}) (z₀ : Z) :
    (precompStar.{u} f hf z₀).Homotopic (precompStar.{u} g hg z₀) :=
  ⟨kifyHomotopy.{u} (precompSetHomotopy.{u} hf hg H z₀)⟩

end Precomp

/-! ### Compact Hausdorff sources: compact-test topology = compact-open topology -/

section CompactOpen

variable {A : Type} [TopologicalSpace A] [CompactSpace A] [T2Space A] {Z : Type x}
  [TopologicalSpace Z]

/-- For a compact Hausdorff `A` (in `Type`, any test universe), the compact-test topology on `Hom_C(A, Z)` is
the compact-open topology. -/
def homHomeomorphCompactOpen' : Hom.{u} A Z ≃ₜ C(A, Z) where
  toFun g := ⟨g, by
    have := isGeneratedBy_tests_of_compact.{u} A
    exact (IsGeneratedBy.continuous_iff (X := tests.{u}) _).mpr g.prop⟩
  invFun f := ⟨f, fun _ φ => f.continuous.comp φ.continuous⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := by
    rw [ContinuousMap.compactOpen_eq_iInf_induced, continuous_iInf_rng]
    intro K
    rw [continuous_iInf_rng]
    intro hK
    rw [continuous_induced_rng]
    have : CompactSpace K := isCompact_iff_compactSpace.mp hK
    let M : CompHaus.{u} := CompHaus.of (ULift.{u} K)
    let ψ : C(tests M, A) := ⟨fun k : ULift.{u} K => (k.down : A), by fun_prop⟩
    have h := (ContinuousMap.continuous_precomp (Z := Z)
      (⟨ULift.up, continuous_uliftUp⟩ : C(K, ULift.{u} K))).comp
      (ContinuousMapGeneratedBy.continuous_precomp (T := Z) ψ)
    convert h using 1
    funext g
    ext k
    rfl
  continuous_invFun := by
    rw [ContinuousMapGeneratedBy.continuous_iff]
    intro K f
    exact ContinuousMap.continuous_precomp f

/-- For a compact Hausdorff `A`, `Map_*(A, Z)` is the `k`-ification of the pointed compact-open
mapping space. -/
def mapStarHomeomorph' (a₀ : A) (z₀ : Z) :
    MapStar.{u} a₀ z₀ ≃ₜ kify.{u} {f : C(A, Z) // f a₀ = z₀} :=
  kifyHomeomorph ((homHomeomorphCompactOpen'.{u} (Z := Z)).subtype fun _ => Iff.rfl)

theorem mapStarHomeomorph'_apply (a₀ : A) (z₀ : Z) (f : MapStar.{u} a₀ z₀) (a : A) :
    ((WithGeneratedByTopology.equiv (mapStarHomeomorph'.{u} a₀ z₀ f)).1 : C(A, Z)) a =
      (WithGeneratedByTopology.equiv f).1 a := rfl

end CompactOpen

end StableAdams.ArithmeticFractureSquare.SphereDegreeGen
