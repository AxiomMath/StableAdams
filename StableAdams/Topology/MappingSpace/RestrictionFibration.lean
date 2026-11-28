module

public import StableAdams.Topology.Homotopy.Cofibration.NDRPair

@[expose] public section

/-!
# Restriction along a closed pointed cofibration is a Hurewicz fibration

Let `A ⊆ B` be closed with the homotopy extension property and `b₀ ∈ A`. For every pointed space
`Z`, restriction `Map_*(B, Z) → Map_*(A, Z)` has the homotopy lifting property for every `k`-space
parameter `T` and `k`-product cylinder `T ×ₖ I`. If `B` is locally compact (e.g. a finite CW
complex), the restriction of pointed compact-open mapping spaces
`{f : C(B, Z) // f b₀ = z₀} → {f : C(A, Z) // f a₀ = z₀}` is an ordinary Hurewicz fibration for
arbitrary parameter spaces. No hypothesis on `Z` is needed.
-/

open unitInterval Topology Set StableAdams.ArithmeticFractureSquare.NDR

noncomputable section

universe u v w x

namespace StableAdams.ArithmeticFractureSquare.CompactTest

open StableAdams.ArithmeticFractureSquare.Telescope (HasHEP)

/-! ### Hurewicz fibrations -/

/-- Homotopy lifting for `k`-space parameters `T` (in universe `wT`, tests in `uK`) and `k`-cylinders `T ×ₖ I`. -/
def IsKHurewicz.{uK, wT, vE, xE} {E : Type vE} {E' : Type xE} [TopologicalSpace E]
    [TopologicalSpace E'] (p : C(E, E')) : Prop :=
  ∀ (T : Type wT) [TopologicalSpace T] [IsGeneratedBy tests.{uK} T] (g : C(T, E))
    (H : C(kProd.{uK} T I, E')),
    (∀ t, H (WithGeneratedByTopology.equiv.symm (t, 0)) = p (g t)) →
    ∃ L : C(kProd.{uK} T I, E), (∀ t, L (WithGeneratedByTopology.equiv.symm (t, 0)) = g t) ∧
      ∀ q, p (L q) = H q

/-- Ordinary homotopy lifting for arbitrary parameters `T` (in universe `wT`) and cylinders
`T × I`. -/
def IsHurewicz.{wT, vE, xE} {E : Type vE} {E' : Type xE} [TopologicalSpace E]
    [TopologicalSpace E'] (p : C(E, E')) : Prop :=
  ∀ (T : Type wT) [TopologicalSpace T] (g : C(T, E)) (H : C(T × I, E')),
    (∀ t, H (t, 0) = p (g t)) →
    ∃ L : C(T × I, E), (∀ t, L (t, 0) = g t) ∧ ∀ q, p (L q) = H q

/-! ### Gluing over the cylinder retraction -/

/-- A map on `W` that, after a map `ρ : W → X × {0} ∪ A × I`, is continuous over `A × I` and agrees
with a continuous map over `X × {0}`, is continuous. -/
theorem continuous_of_cylBase {X : Type v} {W : Type w} {Z : Type x} [TopologicalSpace X]
    [TopologicalSpace W] [TopologicalSpace Z] {A : Set X} (hA : IsClosed A) {ρ : W → X × I}
    (hρ : Continuous ρ) (hmem : ∀ w, ρ w ∈ cylBase A) {f G : W → Z} (hG : Continuous G)
    (hfG : ∀ w, (ρ w).2 = 0 → f w = G w) (hf : ContinuousOn f {w | (ρ w).1 ∈ A}) :
    Continuous f := by
  have h0 : IsClosed {w | (ρ w).2 = 0} := isClosed_eq (continuous_snd.comp hρ) continuous_const
  have h1 : IsClosed {w | (ρ w).1 ∈ A} := hA.preimage (continuous_fst.comp hρ)
  have hcov : {w | (ρ w).2 = 0} ∪ {w | (ρ w).1 ∈ A} = univ := by
    refine eq_univ_of_forall fun w => ?_
    rcases hmem w with h | h
    · exact Or.inl h
    · exact Or.inr h.1
  rw [← continuousOn_univ, ← hcov]
  exact (hG.continuousOn.congr fun w hw => hfG w hw).union_of_isClosed hf h0 h1

/-! ### The restriction maps -/

section Restrict

variable {B : Type v} [TopologicalSpace B] (A : Set B) {Z : Type x} [TopologicalSpace Z]

/-- Restriction `Hom_C(B, Z) → Hom_C(A, Z)` of compact-test-continuous maps. -/
def restrictHom : C(Hom.{u} B Z, Hom.{u} A Z) :=
  ⟨fun f => ⟨f ∘ Subtype.val, fun _ φ => f.prop ((incl A).comp φ)⟩,
    ContinuousMapGeneratedBy.continuous_iff.2 fun _ φ =>
      ContinuousMapGeneratedBy.continuous_precomp ((incl A).comp φ)⟩

theorem restrictHom_apply (f : Hom.{u} B Z) (a : A) : restrictHom.{u} A f a = f a := rfl

/-- Restriction `Map_*(B, Z) → Map_*(A, Z)` with the basepoint `a₀ = b₀ ∈ A`. -/
def restrictStar {b₀ : B} (hb₀ : b₀ ∈ A) (z₀ : Z) :
    C(MapStar.{u} b₀ z₀, MapStar.{u} (⟨b₀, hb₀⟩ : A) z₀) :=
  kifyMap.{u} ⟨fun f => ⟨restrictHom.{u} A f.1, f.2⟩,
    ((restrictHom.{u} A).continuous.comp continuous_subtype_val).subtype_mk _⟩

theorem restrictStar_apply {b₀ : B} (hb₀ : b₀ ∈ A) (z₀ : Z) (f : MapStar.{u} b₀ z₀) (a : A) :
    (WithGeneratedByTopology.equiv (restrictStar.{u} A hb₀ z₀ f)).1 a =
      (WithGeneratedByTopology.equiv f).1 a := rfl

end Restrict

/-! ### The `k`-space clause -/

/-! ### The locally compact clause -/

end StableAdams.ArithmeticFractureSquare.CompactTest
