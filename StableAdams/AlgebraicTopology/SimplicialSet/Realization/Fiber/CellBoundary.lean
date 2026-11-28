module

public import StableAdams.AlgebraicTopology.SimplicialSet.Realization.Fiber.CoherentTopology
import StableAdams.AlgebraicTopology.SimplicialSet.Realization.CellNormalForm
import StableAdams.AlgebraicTopology.SimplicialSet.Realization.CWComplex.Basic
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory Limits Opposite Simplicial Topology Set
open StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.RealizationPiZero StableAdams.GammaSpaceHomotopyTheory.CellForm StableAdams.GammaSpaceHomotopyTheory.RealizationCW

noncomputable section

universe u

namespace StableAdams.ArithmeticFractureSquare.SlicedFibre

variable {K L : SSet.{u}} (f : K ⟶ L) {m : ℕ}
    (σ : L.nonDegenerate m) (b : stdSimplex ℝ (Fin (m + 1)))

theorem carrier_coordinates_eq (hb : ∀ j, 0 < b j)
    (z : stdSimplex ℝ (Fin (m + 1))) (h : simplex σ.1 z = simplex σ.1 b) : z = b := by
  have hz : z ∈ RealizationCW.inner m := by
    rw [← RealizationCW.preimage_image_inner σ]
    exact ⟨b, hb, h.symm⟩
  exact RealizationCW.injOn_inner σ hz hb h

theorem originalSlice_eq_slice (c : FibreCell f σ) (hb : ∀ j, 0 < b j)
    (t : stdSimplex ℝ (Fin (c.n + 1))) :
    (SSet.toTop.map f (simplex c.τ.1 t) = simplex σ.1 b) ↔
      stdSimplex.map c.α.toOrderHom t = b := by
  rw [simplex_naturality, c.image, simplex_map]
  constructor
  · exact carrier_coordinates_eq σ b hb _
  · intro h
    rw [h]

def originalSliceHomeo (c : FibreCell f σ) (hb : ∀ j, 0 < b j) :
    OriginalSlice f σ b c.τ.1 ≃ₜ Slice c.α.toOrderHom b where
  toFun t := ⟨t.1, (originalSlice_eq_slice f σ b c hb t.1).1 t.2⟩
  invFun t := ⟨t.1, (originalSlice_eq_slice f σ b c hb t.1).2 t.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := continuous_subtype_val.subtype_mk _
  continuous_invFun := continuous_subtype_val.subtype_mk _

theorem originalSliceHomeo_square (c : FibreCell f σ) (hb : ∀ j, 0 < b j) :
    (characteristic f σ b c).comp (originalSliceHomeo f σ b c hb : C(_, _)) =
      originalCharacteristic f σ b c.τ.1 := rfl

theorem boundary_lower_cell (c : FibreCell f σ) (hb : ∀ j, 0 < b j)
    (t : Slice c.α.toOrderHom b) (h0 : ∃ i, t.1 i = 0) :
    ∃ (d : FibreCell f σ) (w : Slice d.α.toOrderHom b)
      (θ : ⦋d.n⦌ ⟶ ⦋c.n⦌), (∀ i, 0 < w.1 i) ∧
        d.n < c.n ∧ d.n - m < c.n - m ∧
        K.map θ.op c.τ.1 = d.τ.1 ∧
        characteristic f σ b c t = characteristic f σ b d w := by
  obtain ⟨k, η, z, θ, hz, he, hθ, hk⟩ := RealizationCW.exists_canon_le c.τ.1 t.1
  have hlt : k < c.n := hk.trans_lt (RealizationCW.gDim_lt t.1 h0)
  obtain ⟨d, w, hw, hd⟩ := characteristic_cover f σ b hb (characteristic f σ b c t)
  have he' : simplex η.1 z = simplex d.τ.1 w.1 := by
    exact he.symm.trans (congrArg Subtype.val hd).symm
  obtain ⟨hkd, hη, _⟩ := canon_unique η d.τ z w.1 hz hw he'
  subst k
  have hη' : η = d.τ := eq_of_heq hη
  subst η
  have hm : m ≤ d.n := SimplexCategory.le_of_epi d.α
  refine ⟨d, w, θ, hw, hlt, by omega, hθ, hd.symm⟩

instance originalSlice_compact {n : ℕ} (s : K _⦋n⦌) :
    CompactSpace (OriginalSlice f σ b s) :=
  isCompact_iff_compactSpace.mp (isClosed_originalSlice f σ b s).isCompact

end StableAdams.ArithmeticFractureSquare.SlicedFibre
