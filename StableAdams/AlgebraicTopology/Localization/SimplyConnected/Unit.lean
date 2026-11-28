module

public import StableAdams.AlgebraicTopology.Localization.SimplyConnected.Topology
public import StableAdams.AlgebraicTopology.Localization.SimplyConnected.UnitHomology
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Properties of the localization unit `η_X : X → L_S X`

> For a pointed simply connected Hausdorff CW-type `X`, `L_S X` is simply connected, has pointed
> Hausdorff CW homotopy type and is `S`-local in higher degrees. The natural unit `η_X` induces
> isomorphisms on singular homology with coefficients in `R`.

Models (all those of `StableAdams.ArithmeticFractureSquare.SphereDegree`, unchanged:
`T`, the stages `X_r`, `L_S X = CWHEP.Colim` with its weak final topology, `η_X` the zeroth stage
map; nothing is redefined):
* `X : PtSp.{u}` (a pointed space in universe `u`); "simply connected" is Mathlib's
  `SimplyConnectedSpace`; "pointed Hausdorff CW type" is `Telescope.HasPointedCWType` (based
  homotopy equivalent to a Hausdorff CW complex `B : Type u`, `Topology.CWComplex univ`), together
  with well-pointedness `IsClosedHEP {x₀}` (the well-pointed convention under which the
  attachment interface delivers CW type of
  attachments and sequential colimits);
* `S`-local in higher degrees: `SphereDegree.IsSLocalHigh`;
* `R = S⁻¹ℤ = LocalizationCalculus.R S`, in universe `u` as `ULift R`, singular homology Mathlib's
  `singularHomologyFunctor`.

`strict_localization_unit_properties` states every clause. The CW-type clause also records that
`L_S X` is again well-pointed; Hausdorffness of the actual space `L_S X` is recorded for Hausdorff
`X`. The locality, homology and closed-embedding clauses hold for every pointed `X` (no
hypothesis is used); simple connectivity uses only simple connectivity of `X`.

Route: every stage is an actual attachment of finite relative CW pairs
(`ULift j`, cells in dimensions `n + k, n + k + 1 ≥ 2`) along the cell maps
(`isHighCatAttachStep_stageIncl`); the attachment interface gives closed inclusions, Hausdorff
topology, CW type and simple connectivity; compactness factors maps `A_j → L_S X` through stages,
whose embeddings keep them pointed, and the next stage extends them (zero maps by zero), so the
generator test gives locality; the relative homology of a stage attachment is the direct sum of
the vanishing relative homologies of the generators, so each stage inclusion is an
`R`-homology isomorphism, and compact factorization of simplices makes `H_*(L_S X; R)` the colimit.
The generators live in `Type`, so their vanishing relative homology is
transferred to `TopCat.{u}` and coefficients `ULift R` by the generic universe/coefficient change
lemmas of `StableAdams.ArithmeticFractureSquare.StrictLocalization` (`isIso_homologyMap_uliftC`,
`isIso_homologyMap_uliftCoeff`). No prechosen literal CW structure on
`L_S X` is claimed.
-/

open CategoryTheory Topology AlgebraicTopology
open StableAdams.ArithmeticFractureSquare.SphereDegree StableAdams.ArithmeticFractureSquare.NDR StableAdams.ArithmeticFractureSquare.Telescope

noncomputable section

universe u

namespace StableAdams.ArithmeticFractureSquare.StrictLocalization

/-- Let `S ⊆ ℤ` be a submonoid, `R = S⁻¹ℤ`, and let
`X` be a pointed, simply connected, well-pointed space of pointed Hausdorff CW homotopy type. Then
1. `L_S X` is simply connected;
2. `L_S X` has pointed Hausdorff CW homotopy type at its basepoint, and is well-pointed;
3. `L_S X` is `S`-local in higher degrees;
4. `η_X : X → L_S X` induces isomorphisms `H_n(X; R) ≅ H_n(L_S X; R)` for all `n`;
moreover `η_X` is a closed embedding, every stage inclusion `X_r → X_{r+1}` is an actual
attachment of relative CW pairs without cells of dimension `0, 1`, and `L_S X` is Hausdorff when
`X` is. -/
theorem strict_localization_unit_properties (S : Submonoid ℤ) (X : PtSp.{u})
    [SimplyConnectedSpace X.carrier] (hX : IsClosedHEP.{u} ({X.base} : Set X.carrier))
    (hXc : HasPointedCWType X.carrier X.base) :
    SimplyConnectedSpace (LS.{u} S X) ∧
      (HasPointedCWType (LS.{u} S X) (lsBase.{u} S X) ∧
        IsClosedHEP.{u} ({lsBase.{u} S X} : Set (LS.{u} S X))) ∧
      IsSLocalHigh S (lsBase.{u} S X) ∧
      (∀ n : ℕ, IsIso (((singularHomologyFunctor
        (ModuleCat.{u} (ULift.{u} (LocalizationCalculus.R S))) n).obj
          (ModuleCat.of (ULift.{u} (LocalizationCalculus.R S))
            (ULift.{u} (LocalizationCalculus.R S)))).map (TopCat.ofHom (eta.{u} S X)))) ∧
      IsClosedEmbedding (eta.{u} S X) ∧
      (∀ r, CWCat.IsHighCatAttachStep (stageIncl.{u} S X r)) ∧
      (T2Space X.carrier → T2Space (LS.{u} S X)) :=
  ⟨simplyConnectedSpace_LS.{u} S X, hasPointedCWType_LS.{u} S X hX hXc, isSLocalHigh_LS.{u} S X,
    isIso_homology_eta.{u} S X, isClosedEmbedding_eta.{u} S X,
    isHighCatAttachStep_stageIncl.{u} S X, fun _ => t2Space_LS.{u} S X⟩

end StableAdams.ArithmeticFractureSquare.StrictLocalization
