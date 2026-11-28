module

public import StableAdams.AlgebraicTopology.SimplicialSet.Realization.Fiber.CoherentTopology
public import StableAdams.AlgebraicTopology.SimplicialSet.Realization.CWComplex.Basic
import StableAdams.AlgebraicTopology.SimplicialSet.Realization.Fiber.CellBoundary
import StableAdams.AlgebraicTopology.SimplicialSet.Realization.CellNormalForm
import StableAdams.AlgebraicTopology.SimplicialSet.Realization.Hausdorff
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory Limits Opposite Simplicial Topology Set
open StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.RealizationPiZero StableAdams.GammaSpaceHomotopyTheory.CellForm StableAdams.GammaSpaceHomotopyTheory.RealizationCW StableAdams.GammaSpaceHomotopyTheory.ChainCoupling

noncomputable section

universe u

namespace StableAdams.ArithmeticFractureSquare.SlicedFibre

variable {K L : SSet.{u}} (f : K ⟶ L) {m : ℕ}
    (σ : L.nonDegenerate m) (b : stdSimplex ℝ (Fin (m + 1)))

def cellSource (c : FibreCell f σ) : Σ n, K.nonDegenerate n := ⟨c.n, c.τ⟩

theorem cellSource_injective : Function.Injective (cellSource f σ) := by
  rintro ⟨n, τ, α, he, hi⟩ ⟨n', τ', α', he', hi'⟩ h
  have hn := congrArg Sigma.fst h
  dsimp [cellSource] at hn
  subst n'
  have hτ : τ = τ' := eq_of_heq (Sigma.mk.inj_iff.mp h).2
  subst τ'
  have : Epi α := he
  have hα : α = α' := L.unique_nonDegenerate_map _ α σ hi α' σ hi'
  subst α'
  rfl

def faceCells {n : ℕ} (s : K _⦋n⦌) : Set (FibreCell f σ) :=
  {c | c.n ≤ n ∧ c.τ ∈ RealizationCW.faceSet s c.n}

theorem finite_faceCells {n : ℕ} (s : K _⦋n⦌) : (faceCells f σ s).Finite := by
  let S : Set (Σ k, K.nonDegenerate k) :=
    ⋃ k : Fin (n + 1), Sigma.mk k.1 '' RealizationCW.faceSet s k.1
  have hS : S.Finite :=
    Set.finite_iUnion fun k ↦ (RealizationCW.finite_faceSet s k.1).image (Sigma.mk k.1)
  refine (hS.preimage (cellSource_injective f σ).injOn).subset ?_
  intro c hc
  change c.n ≤ n ∧ _ at hc
  exact Set.mem_iUnion.mpr ⟨⟨c.n, by omega⟩, ⟨c.τ, hc.2, rfl⟩⟩

theorem original_point_in_faceCell {n : ℕ} (s : K _⦋n⦌) (hb : ∀ j, 0 < b j)
    (t : OriginalSlice f σ b s) :
    ∃ (c : FibreCell f σ) (w : Slice c.α.toOrderHom b),
      c ∈ faceCells f σ s ∧ originalCharacteristic f σ b s t = characteristic f σ b c w := by
  obtain ⟨k, η, z, θ, hz, he, hθ, hk⟩ := RealizationCW.exists_canon_le s t.1
  obtain ⟨c, w, hw, hc⟩ := characteristic_cover f σ b hb (originalCharacteristic f σ b s t)
  have he' : simplex η.1 z = simplex c.τ.1 w.1 :=
    he.symm.trans (congrArg Subtype.val hc).symm
  obtain ⟨hkc, hη, _⟩ := canon_unique η c.τ z w.1 hz hw he'
  subst k
  have hη' : η = c.τ := eq_of_heq hη
  subst η
  have hdim : gDim t.1 ≤ n := by
    have := (gEnum t.1).strictMono.injective
    have hc := Fintype.card_le_of_injective _ this
    simpa using hc
  exact ⟨c, w, ⟨hk.trans hdim, ⟨θ, hθ⟩⟩, hc.symm⟩

theorem characteristic_isClosedMap (c : FibreCell f σ) (hb : ∀ j, 0 < b j) :
    IsClosedMap (characteristic f σ b c) := by
  let : CompactSpace (Slice c.α.toOrderHom b) :=
    (originalSliceHomeo f σ b c hb).compactSpace
  exact (characteristic f σ b c).continuous.isClosedMap

theorem isClosed_iff_cells (hb : ∀ j, 0 < b j) (A : Set (ActualFibre f σ b)) :
    IsClosed A ↔ ∀ c : FibreCell f σ, IsClosed (characteristic f σ b c ⁻¹' A) := by
  constructor
  · intro h c
    exact h.preimage (characteristic f σ b c).continuous
  · intro h
    rw [isClosed_iff_originalSlices]
    intro n s
    let Z := ⋃ c ∈ faceCells f σ s,
      characteristic f σ b c '' (characteristic f σ b c ⁻¹' A)
    have hz : IsClosed Z := (finite_faceCells f σ s).isClosed_biUnion fun c _ ↦
      characteristic_isClosedMap f σ b c hb _ (h c)
    have he : originalCharacteristic f σ b s ⁻¹' A =
        originalCharacteristic f σ b s ⁻¹' Z := by
      ext t
      constructor
      · intro ht
        obtain ⟨c, w, hc, he⟩ := original_point_in_faceCell f σ b s hb t
        exact Set.mem_iUnion.mpr ⟨c, Set.mem_iUnion.mpr ⟨hc, ⟨w, by change characteristic f σ b c w ∈ A; rw [← he]; exact ht, he.symm⟩⟩⟩
      · intro ht
        obtain ⟨c, ht⟩ := Set.mem_iUnion.mp ht
        obtain ⟨_, w, hw, he⟩ := Set.mem_iUnion.mp ht
        change originalCharacteristic f σ b s t ∈ A
        rw [← he]
        exact hw
    rw [he]
    exact hz.preimage (originalCharacteristic f σ b s).continuous

end StableAdams.ArithmeticFractureSquare.SlicedFibre
