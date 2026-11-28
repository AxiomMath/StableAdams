module

public import Mathlib.AlgebraicTopology.SimplicialSet.Homology.HomologyZero
public import StableAdams.AlgebraicTopology.BarConstruction.Shapiro.Transfer
public import StableAdams.AlgebraicTopology.SerreSpectralSequence.Simplicial.CellTrivialization.Basic
public import StableAdams.AlgebraicTopology.SerreSpectralSequence.Simplicial.SkeletalFiltration.ExactCouple
public import Mathlib.Analysis.Normed.Algebra.GelfandRadius
public import Mathlib.Tactic.Measurability.Init
public import StableAdams.AlgebraicTopology.BarConstruction.BorelConstruction.HomologySphereFiber
public import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The dimension bound for a cell-trivialized map with a homology-sphere fibre

For any cell trivialization `T : CellTriv f F` (no connectedness of a structure group is used)
whose fibre has the rational homology of a sphere of dimension `m ≥ 1`, the `E²`-page is
`H_p(Y; H_q(F))`, concentrated in the rows `0` and `m`, and the abutment gives
`dim H_N(X) ≤ dim H_N(Y) + dim H_{N-m}(Y)` (`finrank_le_of_sphereFibre`).
-/

noncomputable section

open CategoryTheory Limits Simplicial Opposite StableAdams.SectionedFibrationClassification
open StableAdams.ConnectiveComplexKTheory.SimplicialSerreSpectralSequence.Serre

namespace StableAdams.ConnectiveComplexKTheory

/-- `H_0(F) ≅ ℚ` when the map to the point is an isomorphism on `H_0`. -/
def homologyZeroIsoOfTerminal (F : SSet.{0})
    [IsIso (SSet.homologyMap (SSet.stdSimplex.isTerminalObj₀.from F) ratCoeff 0)] :
    F.homology ratCoeff 0 ≅ ratCoeff :=
  asIso (SSet.homologyMap (SSet.stdSimplex.isTerminalObj₀.from F) ratCoeff 0) ≪≫
    asIso ((Δ[0] : SSet.{0}).homology₀ε ratCoeff)

variable {X Y F : SSet.{0}} {f : X ⟶ Y} (T : CellTriv f F) (m : ℕ) (hm1 : 1 ≤ m)
  (hz : ∀ q, q ≠ 0 → q ≠ m → IsZero (F.homology ratCoeff q))
  (hm : F.homology ratCoeff m ≅ ratCoeff)
  [IsIso (SSet.homologyMap (SSet.stdSimplex.isTerminalObj₀.from F) ratCoeff 0)]

include T hz in
theorem isZero_E2_cell (q : ℕ) (hq0 : q ≠ 0) (hqm : q ≠ m) (p : ℕ) :
    IsZero (E2 ratCoeff (fil f) (fil_mono f) p q) :=
  (isZero_homology_of_isZero_coeff _ (hz q hq0 hqm) p).of_iso (T.e2IsoHomology ratCoeff q p)

include T hz hm hm1 in
/-- **The dimension bound.** -/
theorem finrank_le_of_sphereFibre (N : ℕ) (hY : ∀ p, p ≤ N → FiniteDimensional ℚ (ratH Y p)) :
    FiniteDimensional ℚ (ratH X N) ∧
      Module.finrank ℚ (ratH X N) ≤ Module.finrank ℚ (ratH Y N) +
        if m ≤ N then Module.finrank ℚ (ratH Y (N - m)) else 0 := by
  have e0 : ∀ p, E2 ratCoeff (fil f) (fil_mono f) p 0 ≅ Y.homology ratCoeff p := fun p =>
    T.e2IsoHomology ratCoeff 0 p ≪≫ homologyCoeffIso Y (homologyZeroIsoOfTerminal F) p
  have em : ∀ p, E2 ratCoeff (fil f) (fil_mono f) p m ≅ Y.homology ratCoeff p := fun p =>
    T.e2IsoHomology ratCoeff m p ≪≫ homologyCoeffIso Y hm p
  have hfd : ∀ p, p ≤ N → FiniteDimensional ℚ (E2 ratCoeff (fil f) (fil_mono f) p (N - p)) := by
    intro p hp
    by_cases h0 : N - p = 0
    · rw [h0]
      have := hY p hp
      exact Module.Finite.equiv (e0 p).symm.toLinearEquiv
    · by_cases hmm : N - p = m
      · rw [hmm]
        have := hY p hp
        exact Module.Finite.equiv (em p).symm.toLinearEquiv
      · have := ModuleCat.subsingleton_of_isZero (isZero_E2_cell T m hz (N - p) h0 hmm p)
        infer_instance
  obtain ⟨hfdX, hle⟩ := abutment_finrank ratCoeff (fil f) (fil_mono f) (fil_zero f) (fil_hfil f)
    N hfd
  refine ⟨hfdX, hle.trans ?_⟩
  have hterm : ∀ p ∈ Finset.range (N + 1), p ≠ N → p ≠ N - m ∨ ¬ m ≤ N →
      Module.finrank ℚ (E2 ratCoeff (fil f) (fil_mono f) p (N - p)) = 0 := by
    intro p hp hpN hpm
    have hp' : p < N + 1 := Finset.mem_range.1 hp
    have := ModuleCat.subsingleton_of_isZero (isZero_E2_cell T m hz (N - p) (by omega)
      (by rcases hpm with h | h <;> omega) p)
    exact Module.finrank_zero_of_subsingleton
  have hN : Module.finrank ℚ (E2 ratCoeff (fil f) (fil_mono f) N (N - N)) =
      Module.finrank ℚ (ratH Y N) := by
    rw [Nat.sub_self]
    exact (e0 N).toLinearEquiv.finrank_eq
  split_ifs with hmN
  · rw [← Finset.sum_erase_add _ _ (Finset.mem_range.2 (Nat.lt_succ_self N)), hN, add_comm]
    refine Nat.add_le_add_left ?_ _
    rw [← Finset.sum_erase_add _ _ (show N - m ∈ (Finset.range (N + 1)).erase N from
      Finset.mem_erase.2 ⟨by omega, Finset.mem_range.2 (by omega)⟩)]
    rw [Finset.sum_eq_zero fun p hp => hterm p (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hp))
      (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hp)) (Or.inl (Finset.ne_of_mem_erase hp)),
      zero_add, show N - (N - m) = m by omega]
    exact (em (N - m)).toLinearEquiv.finrank_eq.le
  · rw [← Finset.sum_erase_add _ _ (Finset.mem_range.2 (Nat.lt_succ_self N)), hN,
      Finset.sum_eq_zero fun p hp => hterm p (Finset.mem_of_mem_erase hp)
        (Finset.ne_of_mem_erase hp) (Or.inr hmN)]
    omega

end StableAdams.ConnectiveComplexKTheory
