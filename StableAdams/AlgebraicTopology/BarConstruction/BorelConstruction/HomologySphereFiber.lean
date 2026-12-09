module

public import StableAdams.AlgebraicTopology.BarConstruction.BorelConstruction.CellTrivialization
public import StableAdams.AlgebraicTopology.SerreSpectralSequence.Simplicial.CellTrivialization.SecondPage
public import StableAdams.AlgebraicTopology.BarConstruction.Shapiro.Transfer
import Mathlib.Analysis.Normed.Algebra.GelfandRadius
import Mathlib.Tactic.Measurability.Init
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The Serre spectral sequence of a bar bundle with a homology-sphere fibre

Let a path-connected group `G` act continuously on `X`, and suppose the rational homology of `X` is
that of a sphere of dimension `m ≥ 1`: `H_0(X) ≅ ℚ` (through the map to a point),
`H_m(X) ≅ ℚ`, and `H_q(X) = 0` otherwise.  The `E²`-page of `B(G, X) ⟶ B_sing G` is then
concentrated in the rows `0` and `m`, both equal to `H_*(B_sing G; ℚ)`, and we obtain:

* `isZero_base_of`: if `H_p(B(G, X)) = 0` and `H_{p-m-1}(B_sing G) = 0`, then `H_p(B_sing G) = 0`;
* `mono_bundleProj`: if `H_{p-m}(B_sing G) = 0`, then `H_p(B(G, X)) → H_p(B_sing G)` is injective;
* `finrank_base_le`: `dim H_p(B_sing G) ≤ dim H_p(B(G, X)) + dim H_{p-m-1}(B_sing G)`.
-/

noncomputable section

open CategoryTheory Limits Simplicial Opposite StableAdams.SectionedFibrationClassification
open StableAdams.ConnectiveComplexKTheory.SimplicialSerreSpectralSequence.Serre

namespace StableAdams.ConnectiveComplexKTheory

/-! ### Homology with coefficients -/

section Coefficients

theorem isZero_sigmaConst {β : Type} {M : ModuleCat.{0} ℚ} (hM : IsZero M) :
    IsZero ((sigmaConst.obj M).obj β) := by
  rw [IsZero.iff_id_eq_zero]
  exact Sigma.hom_ext _ _ fun b => hM.eq_of_src _ _

theorem isZero_homology_of_isZero_coeff (Y : SSet.{0}) {M : ModuleCat.{0} ℚ} (hM : IsZero M)
    (p : ℕ) : IsZero (Y.homology M p) :=
  ShortComplex.isZero_homology_of_isZero_X₂ _ (isZero_sigmaConst hM)

/-- Homology with isomorphic coefficients. -/
def homologyCoeffIso (Y : SSet.{0}) {M M' : ModuleCat.{0} ℚ} (e : M ≅ M') (p : ℕ) :
    Y.homology M p ≅ Y.homology M' p :=
  (HomologicalComplex.homologyFunctor _ _ p).mapIso
    (((SSet.chainComplexFunctor (ModuleCat.{0} ℚ)).mapIso e).app Y)

end Coefficients

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [SequentialSpace G]
  [T2Space G] [PathConnectedSpace G]
variable {X : Type} [TopologicalSpace X] (α : ContRightAction X G)
  (hact : Continuous fun p : X × G => α.act p.1 p.2)

include hact

/-- The singular simplicial set of the fibre. -/
abbrev fibreSSet (X : Type) [TopologicalSpace X] : SSet.{0} := TopCat.toSSet.obj (TopCat.of X)

theorem isZero_bE2 (q : ℕ) (hq : IsZero ((fibreSSet X).homology ratCoeff q)) (p : ℕ) :
    IsZero (E2 ratCoeff (fil (bundleProj α)) (fil_mono (bundleProj α)) p q) :=
  (isZero_homology_of_isZero_coeff _ hq p).of_iso ((barCellTriv α hact).e2IsoHomology ratCoeff q p)

/-- A row of `E²` with coefficient `ℚ` is the homology of the base. -/
def bE2Iso (q : ℕ) (e : (fibreSSet X).homology ratCoeff q ≅ ratCoeff) (p : ℕ) :
    E2 ratCoeff (fil (bundleProj α)) (fil_mono (bundleProj α)) p q ≅
      (singBar G).homology ratCoeff p :=
  (barCellTriv α hact).e2IsoHomology ratCoeff q p ≪≫ homologyCoeffIso _ e p

section SphereFibre

variable (m : ℕ) (hz : ∀ q, q ≠ 0 → q ≠ m → IsZero ((fibreSSet X).homology ratCoeff q))
  (hm : (fibreSSet X).homology ratCoeff m ≅ ratCoeff)
  [hF0 : IsIso (SSet.homologyMap (SSet.stdSimplex.isTerminalObj₀.from (fibreSSet X)) ratCoeff 0)]

include hz hm in
theorem isZero_bE2_of (hm1 : 1 ≤ m) (p b : ℕ) (hb : 1 ≤ b)
    (hB : b = m → IsZero ((singBar G).homology ratCoeff p)) :
    IsZero (E2 ratCoeff (fil (bundleProj α)) (fil_mono (bundleProj α)) p b) := by
  by_cases h : b = m
  · subst h
    exact (hB rfl).of_iso (bE2Iso α hact b hm p)
  · exact isZero_bE2 α hact b (hz b (by omega) h) p

include hz hm hF0 in
/-- **Propagation of vanishing to the base.** -/
theorem isZero_base_of (hm1 : 1 ≤ m) (p : ℕ)
    (hE : IsZero (α.actionCat.singNerve.homology ratCoeff p))
    (hB : ∀ a, a + m + 1 = p → IsZero ((singBar G).homology ratCoeff a)) :
    IsZero ((singBar G).homology ratCoeff p) := by
  have h := serre_baseEdge ratCoeff (fil (bundleProj α)) (fil_mono _) (fil_zero _) (fil_hfil _)
    isSerreClass_isZero p hE fun r hr hrp =>
      isZero_bE2_of α hact m hz hm hm1 (p - r) (r - 1) (by omega) fun h => hB _ (by omega)
  exact h.of_iso ((barCellTriv α hact).row0Iso ratCoeff p).symm

include hz hm hF0 in
/-- **Injectivity of the projection.** -/
theorem mono_bundleProj (hm1 : 1 ≤ m) (p : ℕ)
    (hB : ∀ a, a + m = p → IsZero ((singBar G).homology ratCoeff a)) :
    Mono (SSet.homologyMap (bundleProj α) ratCoeff p) := by
  have hk := serre_ker_edgeBase ratCoeff (fil (bundleProj α)) (fil_mono _) (fil_zero _)
    (fil_hfil _) isSerreClass_isZero ⟨ModuleCat.of ℚ PUnit, ModuleCat.isZero_of_subsingleton _⟩ p fun a q hpq hq =>
      isZero_bE2_of α hact m hz hm hm1 a q hq fun h => hB a (by omega)
  have hker : LinearMap.ker (edgeBase ratCoeff (fil (bundleProj α)) (fil_mono _) (fil_zero _)
      (fil_hfil _) p).hom = ⊥ := by
    have := ModuleCat.subsingleton_of_isZero hk
    exact (Submodule.eq_bot_iff _).2 fun x hx => by
      have := Subsingleton.elim (⟨x, hx⟩ : LinearMap.ker _) 0
      exact congrArg Subtype.val this
  have hmono : Mono (edgeBase ratCoeff (fil (bundleProj α)) (fil_mono _) (fil_zero _)
      (fil_hfil _) p) := (ModuleCat.mono_iff_ker_eq_bot _).2 hker
  rw [← (barCellTriv α hact).edgeBase_comp_row0Iso_hom ratCoeff p]
  infer_instance

include hz hm hF0 in
/-- **The dimension bound.** -/
theorem finrank_base_le (hm1 : 1 ≤ m) (p : ℕ)
    [FiniteDimensional ℚ (ratH α.actionCat.singNerve p)]
    (hfin : ∀ a, a + m + 1 ≤ p → FiniteDimensional ℚ (ratH (singBar G) a)) :
    FiniteDimensional ℚ (ratH (singBar G) p) ∧
      Module.finrank ℚ (ratH (singBar G) p) ≤
        Module.finrank ℚ (ratH α.actionCat.singNerve p) +
          if m + 1 ≤ p then Module.finrank ℚ (ratH (singBar G) (p - (m + 1)))
          else 0 := by
  have hfd : ∀ r, 2 ≤ r → r ≤ p →
      FiniteDimensional ℚ (E2 ratCoeff (fil (bundleProj α)) (fil_mono _) (p - r) (r - 1)) := by
    intro r hr hrp
    by_cases h : r - 1 = m
    · have := hfin (p - r) (by omega)
      exact Module.Finite.equiv (bE2Iso α hact (r - 1) (h ▸ hm) (p - r)).symm.toLinearEquiv
    · have := ModuleCat.subsingleton_of_isZero (isZero_bE2 α hact (r - 1)
        (hz (r - 1) (by omega) h) (p - r))
      infer_instance
  obtain ⟨hfd0, hle⟩ := baseEdge_finrank ratCoeff (fil (bundleProj α)) (fil_mono _) (fil_zero _)
    (fil_hfil _) p hfd
  have e0 := ((barCellTriv α hact).row0Iso ratCoeff p).toLinearEquiv
  refine ⟨Module.Finite.equiv e0, ?_⟩
  rw [← e0.finrank_eq]
  refine hle.trans (Nat.add_le_add_left ?_ _)
  have hterm : ∀ r ∈ Finset.Icc 2 p, r ≠ m + 1 →
      Module.finrank ℚ (E2 ratCoeff (fil (bundleProj α)) (fil_mono _) (p - r) (r - 1)) = 0 := by
    intro r hr hne
    have := ModuleCat.subsingleton_of_isZero (isZero_bE2 α hact (r - 1)
      (hz (r - 1) (by simp at hr; omega) (by omega)) (p - r))
    exact Module.finrank_zero_of_subsingleton
  split_ifs with hp
  · rw [Finset.sum_eq_single (m + 1) hterm (fun h => absurd (Finset.mem_Icc.2 ⟨by omega, hp⟩) h)]
    have := hfin (p - (m + 1)) (by omega)
    rw [show m + 1 - 1 = m by omega]
    exact (bE2Iso α hact m hm (p - (m + 1))).toLinearEquiv.finrank_eq.le
  · rw [Finset.sum_eq_zero fun r hr => hterm r hr (by simp at hr; omega)]

end SphereFibre

end StableAdams.ConnectiveComplexKTheory
