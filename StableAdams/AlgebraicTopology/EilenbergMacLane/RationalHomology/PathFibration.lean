module



public import StableAdams.AlgebraicTopology.EilenbergMacLane.RationalHomology.Defs
public import StableAdams.AlgebraicTopology.SerreSpectralSequence.SecondPage.HurewiczFibration.SimplyConnectedBase
import Mathlib.LinearAlgebra.FreeModule.StrongRankCondition
import Mathlib.Tactic.ContinuousFunctionalCalculus
import TauCeti.AlgebraicTopology.Singular.Contractible
import TauCeti.Topology.Homotopy.HomotopyGroup.LoopSpace

/-!
# The path fibration of a simply connected space and the rational homology of its loop space

Let `Z` be a simply connected space with base point `z₀`.  The path fibration
`π : P → Z`, `P = {γ : I → Z | γ 0 = z₀}`, `π γ = γ 1` (`evalOne Z z₀`), has contractible total space
(`contractibleSpace_pathSpace`, hence `H_p(P; ℚ) = 0` for `p ≥ 1`) and fibre `π⁻¹(z₀) ≅ Ω Z = Path z₀ z₀`
(`loopSpaceHomeomorph`).  Since `Z` is simply connected the `E²`-page of its Serre spectral sequence is
`E²_{d,q} ≅ H_d(Z; H_q(Ω Z; ℚ))` (`serreE2IsoOfSimplyConnected`), and since `Ω Z` is path connected the
bottom row is `E²_{d,0} ≅ H_d(Z; ℚ)`.

## Main results

* `finrank_hq_zero`: `H_0(Z; ℚ) ≅ ℚ` for a path connected space `Z`.
* `isZero_hq_pathSpace`: `H_p(P; ℚ) = 0` for `p ≥ 1`.
* `finite_finrank_le_of_loop_finite`: if all the rational homology groups of `Ω Z` are finite
  dimensional and so are those of `Z` in degrees `< p` (`p ≥ 1`), then `H_p(Z; ℚ)` is finite
  dimensional of dimension at most `∑_{r=2}^{p} dim H_{p-r}(Z; ℚ) · dim H_{r-1}(Ω Z; ℚ)`.
-/

@[expose] public section

open CategoryTheory StableAdams.EtaleHomotopyType.OddSphere.Fibration StableAdams.EtaleHomotopyType.OddSphere.Serre
  StableAdams.ConnectiveComplexKTheory.SimplicialSerreSpectralSequence.Serre

namespace StableAdams.OddSphereHomotopyType.Rational.EM

local notation "Sing" W:max => TopCat.toSSet.obj (TopCat.of W)
local notation "singMap" g:max => TopCat.toSSet.map (TopCat.ofHom g)

/-- **`H_0(Z; ℚ) ≅ ℚ` for a path connected space.**  The augmentation `H_0(Z; ℚ) → ℚ` is an
isomorphism since `Sing Z` is connected. -/
theorem finrank_hq_zero {Z : Type} [TopologicalSpace Z] [PathConnectedSpace Z] :
    Module.Finite ℚ (HQ Z 0) ∧ Module.finrank ℚ (HQ Z 0) = 1 := by
  let e := (asIso (SSet.homology₀ε (Sing Z) (ModuleCat.of ℚ ℚ))).toLinearEquiv
  refine ⟨Module.Finite.equiv e.symm, ?_⟩
  rw [e.finrank_eq]
  simp

/-- **The total space of the path fibration is rationally acyclic in positive degrees**: the path
space `P = {γ | γ 0 = z₀}` is contractible. -/
theorem isZero_hq_pathSpace {Z : Type} [TopologicalSpace Z] (z₀ : Z) {p : ℕ} (hp : p ≠ 0) :
    Limits.IsZero (SSet.homology (Sing (pathSpace Z z₀)) (ModuleCat.of ℚ ℚ) p) := by
  have : ContractibleSpace (TopCat.of (pathSpace Z z₀)) := contractibleSpace_pathSpace z₀
  exact TauCeti.isZero_singularHomologyFunctor_of_contractibleSpace
    (C := ModuleCat.{0} ℚ) (ModuleCat.of ℚ ℚ) (TopCat.of (pathSpace Z z₀)) hp

/-- The loop space `Ω Z = Path z₀ z₀` of a simply connected space is path connected. -/
theorem pathConnectedSpace_loop {Z : Type} [TopologicalSpace Z] [SimplyConnectedSpace Z] (z₀ : Z) :
    PathConnectedSpace (Path z₀ z₀) := by
  have hfg : Subsingleton (FundamentalGroup Z z₀) := inferInstance
  have hy : Subsingleton (HomotopyGroup.Pi 1 Z z₀) :=
    (homotopyGroupEquivFundamentalGroupOfUnique (X := Z) (x := z₀) (Fin 1)).subsingleton_congr.mpr hfg
  exact (TauCeti.pathConnectedSpace_loopSpace_iff_subsingleton_pi1 z₀).mpr hy

section PathFibration

variable {Z : Type} [TopologicalSpace Z]

/-- The `E²`-term `E²_{d,q}` (rational coefficients) of the Serre spectral sequence of the path
fibration `π : P Z → Z` (end point of paths starting at `z₀`). -/
noncomputable abbrev pathE2 (z₀ : Z) (d q : ℕ) : ModuleCat.{0} ℚ :=
  E2 (ModuleCat.of ℚ ℚ) (fil (singMap (evalOne Z z₀))) (fil_mono (singMap (evalOne Z z₀))) d q

/-- The fibre of the path fibration over the base point of a simply connected space `Z` is
homeomorphic to the loop space `Ω Z`, which is path connected. -/
theorem pathConnectedSpace_fiber_pathSpace [SimplyConnectedSpace Z] (z₀ : Z) :
    PathConnectedSpace (fiber (evalOne Z z₀) z₀) :=
  have := pathConnectedSpace_loop z₀
  (loopSpaceHomeomorph z₀).symm.pathConnectedSpace

/-- **The bottom row of the `E²`-page of the path fibration is the homology of the base.**  Over a
simply connected base, `E²_{p,0} ≅ H_p(Z; H_0(Ω Z; ℚ)) ≅ H_p(Z; ℚ)`, since the fibre is path
connected and so `H_0(Ω Z; ℚ) ≅ ℚ`. -/
noncomputable def pathE2BottomIso [SimplyConnectedSpace Z] (z₀ : Z) (p : ℕ) :
    pathE2 z₀ p 0 ≅ HQ Z p :=
  have := pathConnectedSpace_fiber_pathSpace z₀
  serreE2IsoOfSimplyConnected (ModuleCat.of ℚ ℚ) (pathSpaceLifting (B := Z) z₀) 0 z₀ p ≪≫
    homologyCoeffIso (asIso (SSet.homology₀ε (Sing (fiber (evalOne Z z₀) z₀)) (ModuleCat.of ℚ ℚ)))
      (Sing Z) p

/-- The rational homology of the fibre of the path fibration over the base point is the rational
homology of the loop space `Ω Z = Path z₀ z₀` (the fibre is homeomorphic to the loop space). -/
noncomputable def fibreHomologyIso (z₀ : Z) (q : ℕ) :
    SSet.homology (Sing (fiber (evalOne Z z₀) z₀)) (ModuleCat.of ℚ ℚ) q ≅ HQ (Path z₀ z₀) q :=
  homologyHomeoIso (ModuleCat.of ℚ ℚ) (loopSpaceHomeomorph z₀) q

end PathFibration

/-- **Finiteness and a dimension bound from the path fibration.**  Let `Z` be a simply connected
space with base point `z₀` whose loop space `Ω Z = Path z₀ z₀` has finite dimensional rational
homology in every degree, and suppose `H_{p'}(Z; ℚ)` is finite dimensional for all `p' < p`
(`p ≥ 1`).  Then `H_p(Z; ℚ)` is finite dimensional and
`dim H_p(Z; ℚ) ≤ ∑_{r=2}^{p} dim H_{p-r}(Z; ℚ) · dim H_{r-1}(Ω Z; ℚ)`.

Proof: in the Serre spectral sequence of the path fibration `Ω Z → P → Z` one has
`E²_{p,0} ≅ H_p(Z; ℚ)` and `E²_{p-r,r-1} ≅ H_{p-r}(Z; H_{r-1}(Ω Z; ℚ))` of dimension
`dim H_{p-r}(Z; ℚ) · dim H_{r-1}(Ω Z; ℚ)`, and the contractible total space `P` has `H_p(P; ℚ) = 0`
for `p ≥ 1`, so the base edge dimension count `dim E²_{p,0} ≤ dim H_p(P) + ∑_{r=2}^{p}
dim E²_{p-r,r-1}` (`baseEdge_finrank`) gives the claim. -/
theorem finite_finrank_le_of_loop_finite {Z : Type} [TopologicalSpace Z] [SimplyConnectedSpace Z]
    (z₀ : Z) (hΩ : ∀ q, Module.Finite ℚ (HQ (Path z₀ z₀) q)) (p : ℕ) (hp : 1 ≤ p)
    (ih : ∀ p', p' < p → Module.Finite ℚ (HQ Z p')) :
    Module.Finite ℚ (HQ Z p) ∧
      Module.finrank ℚ (HQ Z p) ≤
        ∑ r ∈ Finset.Icc 2 p,
          Module.finrank ℚ (HQ Z (p - r)) * Module.finrank ℚ (HQ (Path z₀ z₀) (r - 1)) := by
  have hF : ∀ q, Module.Finite ℚ
      (SSet.homology (Sing (fiber (evalOne Z z₀) z₀)) (ModuleCat.of ℚ ℚ) q :
        ModuleCat.{0} ℚ) := fun q =>
    have := hΩ q
    Module.Finite.equiv (fibreHomologyIso z₀ q).toLinearEquiv.symm
  have hFrank : ∀ q, Module.finrank ℚ
      (SSet.homology (Sing (fiber (evalOne Z z₀) z₀)) (ModuleCat.of ℚ ℚ) q :
        ModuleCat.{0} ℚ) = Module.finrank ℚ (HQ (Path z₀ z₀) q) := fun q =>
    (fibreHomologyIso z₀ q).toLinearEquiv.finrank_eq
  have hE2 : ∀ r, 2 ≤ r → r ≤ p →
      Module.Finite ℚ (pathE2 z₀ (p - r) (r - 1)) ∧
        Module.finrank ℚ (pathE2 z₀ (p - r) (r - 1)) =
          Module.finrank ℚ (HQ Z (p - r)) * Module.finrank ℚ (HQ (Path z₀ z₀) (r - 1)) := by
    intro r hr2 hrp
    have := hF (r - 1)
    have := ih (p - r) (by omega)
    obtain ⟨hfin, hrank⟩ := finrank_E2_of_simplyConnected (K := ℚ)
      (pathSpaceLifting (B := Z) z₀) (r - 1) z₀ (p - r)
    exact ⟨hfin, by rw [hrank, hFrank]⟩
  have hP : Subsingleton (SSet.homology (Sing (pathSpace Z z₀)) (ModuleCat.of ℚ ℚ) p :
      ModuleCat.{0} ℚ) :=
    ModuleCat.isZero_iff_subsingleton.1 (isZero_hq_pathSpace z₀ (by omega))
  have : FiniteDimensional ℚ (SSet.homology (Sing (pathSpace Z z₀)) (ModuleCat.of ℚ ℚ) p :
      ModuleCat.{0} ℚ) := inferInstance
  obtain ⟨hfin, hle⟩ := baseEdge_finrank (ModuleCat.of ℚ ℚ) (fil (singMap (evalOne Z z₀)))
    (fil_mono _) (fil_zero _) (fun N x => mem_fil_of_lt _ (Nat.lt_succ_self N) x) p
    fun r h2 hr => (hE2 r h2 hr).1
  let e := (pathE2BottomIso z₀ p).toLinearEquiv
  have h0 : Module.finrank ℚ (SSet.homology (Sing (pathSpace Z z₀)) (ModuleCat.of ℚ ℚ) p :
      ModuleCat.{0} ℚ) = 0 := Module.finrank_zero_of_subsingleton
  rw [h0, zero_add] at hle
  refine ⟨Module.Finite.equiv e, ?_⟩
  rw [← e.finrank_eq]
  refine hle.trans (le_of_eq (Finset.sum_congr rfl fun r hr => ?_))
  obtain ⟨h2, hrp⟩ := Finset.mem_Icc.1 hr
  exact (hE2 r h2 hrp).2

end StableAdams.OddSphereHomotopyType.Rational.EM
