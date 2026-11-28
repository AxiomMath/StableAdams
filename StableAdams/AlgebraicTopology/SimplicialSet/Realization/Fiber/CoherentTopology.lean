module

public import StableAdams.AlgebraicTopology.SimplicialSet.Realization.Fiber.CharacteristicMap
public import StableAdams.AlgebraicTopology.SimplicialSet.Realization.CompactFactorization
public import Std.Internal.Order.Automation
public import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory Limits Opposite Simplicial Topology Set
open StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.RealizationPiZero

noncomputable section

universe u

namespace StableAdams.ArithmeticFractureSquare.SlicedFibre

variable {K L : SSet.{u}} (f : K ⟶ L) {m : ℕ}
    (σ : L.nonDegenerate m) (b : stdSimplex ℝ (Fin (m + 1)))

theorem isClosed_actualFibre :
    IsClosed ((SSet.toTop.map f) ⁻¹' ({simplex σ.1 b} : Set |L|)) :=
  (CompactFactor.isClosed_singleton (simplex σ.1 b)).preimage (SSet.toTop.map f).hom.continuous

abbrev OriginalSlice {n : ℕ} (s : K _⦋n⦌) :=
  {t : stdSimplex ℝ (Fin (n + 1)) //
    SSet.toTop.map f (simplex s t) = simplex σ.1 b}

def originalCharacteristic {n : ℕ} (s : K _⦋n⦌) :
    C(OriginalSlice f σ b s, ActualFibre f σ b) :=
  ⟨fun t ↦ ⟨simplex s t.1, t.2⟩,
    ((simplex s).continuous.comp continuous_subtype_val).subtype_mk _⟩

theorem isClosed_originalSlice {n : ℕ} (s : K _⦋n⦌) :
    IsClosed (simplex s ⁻¹' ((SSet.toTop.map f) ⁻¹' ({simplex σ.1 b} : Set |L|))) :=
  (isClosed_actualFibre f σ b).preimage (simplex s).continuous

theorem originalSlice_image_preimage {n : ℕ} (s : K _⦋n⦌)
    (A : Set (ActualFibre f σ b)) :
    Subtype.val '' (originalCharacteristic f σ b s ⁻¹' A) =
      simplex s ⁻¹' (Subtype.val '' A) := by
  ext t
  constructor
  · rintro ⟨t', ht', rfl⟩
    exact ⟨originalCharacteristic f σ b s t', ht', rfl⟩
  · rintro ⟨x, hx, he⟩
    have ht : SSet.toTop.map f (simplex s t) = simplex σ.1 b := he ▸ x.2
    refine ⟨⟨t, ht⟩, ?_, rfl⟩
    have h : originalCharacteristic f σ b s ⟨t, ht⟩ = x := Subtype.ext he.symm
    change originalCharacteristic f σ b s ⟨t, ht⟩ ∈ A
    rw [h]
    exact hx

theorem isClosed_iff_originalSlices (A : Set (ActualFibre f σ b)) :
    IsClosed A ↔ ∀ (n : ℕ) (s : K _⦋n⦌),
      IsClosed (originalCharacteristic f σ b s ⁻¹' A) := by
  constructor
  · intro h n s
    exact h.preimage (originalCharacteristic f σ b s).continuous
  · intro h
    have ha : IsClosed (Subtype.val '' A : Set |K|) := by
      rw [CompactFactor.isClosed_iff_simplex]
      intro n s
      rw [← originalSlice_image_preimage]
      exact (isClosed_originalSlice f σ b s).isClosedMap_subtype_val _ (h n s)
    have ht := ha.preimage (continuous_subtype_val : Continuous (Subtype.val :
      ActualFibre f σ b → |K|))
    simpa only [Subtype.val_injective.preimage_image] using ht

theorem fibreCell_eq_of_interior_eq {c c' : FibreCell f σ}
    {t : Slice c.α.toOrderHom b} {t' : Slice c'.α.toOrderHom b}
    (ht : ∀ i, 0 < t.1 i) (ht' : ∀ i, 0 < t'.1 i)
    (h : characteristic f σ b c t = characteristic f σ b c' t') : c = c' := by
  obtain ⟨hn, hτ, _⟩ := characteristic_disjoint f σ b ht ht' h
  cases c with
  | mk n τ α he hi =>
    cases c' with
    | mk n' τ' α' he' hi' =>
      dsimp at hn hτ
      subst n'
      have hτ' : τ = τ' := eq_of_heq hτ
      subst τ'
      have : Epi α := he
      have hα : α = α' := L.unique_nonDegenerate_map _ α σ hi α' σ hi'
      subst α'
      rfl

def sectionCell (s : L ⟶ K) (hs : s ≫ f = 𝟙 L) : FibreCell f σ := by
  have : Mono (s ≫ f) := by rw [hs]; infer_instance
  have : Mono s := mono_of_mono s f
  refine ⟨m, ⟨s.app _ σ.1, (SSet.nonDegenerate_iff_of_mono s σ.1).2 σ.2⟩,
    𝟙 _, inferInstance, ?_⟩
  have h := congrArg (fun g : L ⟶ L ↦ g.app _ σ.1) hs
  simpa using h

theorem sectionCell_dimension (s : L ⟶ K) (hs : s ≫ f = 𝟙 L) :
    (sectionCell f σ s hs).n - m = 0 := by
  simp [sectionCell]

end StableAdams.ArithmeticFractureSquare.SlicedFibre
