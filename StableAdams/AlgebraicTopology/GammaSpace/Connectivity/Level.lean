module

public import StableAdams.AlgebraicTopology.Hurewicz.Cubical.Isomorphism
public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
public import StableAdams.AlgebraicTopology.Spectra.Sequential.StableHomotopyGroup.Basic
import Mathlib.Algebra.Category.ModuleCat.ChangeOfRingsExact
import StableAdams.AlgebraicTopology.SimplicialSet.Homology.QuasiIso.SingularUnit
import StableAdams.AlgebraicTopology.SingularHomology.ULift
import StableAdams.AlgebraicTopology.GammaSpace.Connectivity.SimplyConnected
import StableAdams.AlgebraicTopology.GammaSpace.Connectivity.ReducedHomology
import StableAdams.AlgebraicTopology.SimplicialSet.Homology.Reduced.UnreducedComparison
import StableAdams.AlgebraicTopology.GammaSpace.Connectivity.NegativeStableHomotopy
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Universe-general connectivity of `∇B` and its negative stable groups

Here `B : GammaSpace.{u}` is an arbitrary reduced Γ-space in an
arbitrary universe; no resizing is used.

* `restrKZ`: restriction of scalars along `kzEquiv.symm : ℤ ≃+* KZ.{u}`, an additive equivalence
  `ModuleCat.{u} KZ ⥤ ModuleCat.{u} ℤ`. It preserves homology and coproducts.
* `restrKZ_coeffIso`: the restricted coefficient module `KZ` is the integer module `KZ` (`ModuleCat.of ℤ KZ`).
* **`isZero_kzHomology_nablaLevel`**: `H_j(∇B(n); KZ) = 0` for `1 ≤ j < n`. This combines the reduced-homology
  vanishing `isZero_redHomology_nablaLevel` with `R = ModuleCat.of ℤ KZ`, the reduced/unreduced comparison
  `isZero_homology_of_redHomology`, and the coefficient comparison `homologyMapIsoF restrKZ`.
* `isZero_singKZHomology_nablaLevel`: the same for `Sing |∇B(n)|`, through the original unit
  `sSetTopAdj.unit` (`isIso_homologyMap_unit KZ`).
* **`subsingleton_pi_nablaLevel_universe`**: `π_j(|∇B(n)|, ∗) = 0` for every `j < n`. The cases are
  `subsingleton_pi0_nablaLevel`, `subsingleton_pi1_nablaLevel`, and the universe-general Hurewicz
  isomorphism `AbelianPresentation.hurewiczU` by strong induction.
* **`isZero_stableHomotopyGroup_nabla_universe`**: `π_q(∇B) = 0` for every `q < 0`, via the original
  `isZero_stableHomotopyGroup_of_levelConnected`.
-/

noncomputable section

open CategoryTheory Limits Opposite StableAdams.GammaSpaceHomotopyTheory StableAdams.ArithmeticFractureSquare.AbelianPresentation

universe u

namespace StableAdams.ConnectiveComplexKTheory.GammaConnectivity

/-- Restriction of scalars along `ℤ ≃+* KZ`. -/
abbrev restrKZ : ModuleCat.{u} KZ.{u} ⥤ ModuleCat.{u} ℤ :=
  ModuleCat.restrictScalars.{u} kzEquiv.{u}.symm.toRingHom

instance restrKZ_isEquivalence : (restrKZ.{u}).IsEquivalence :=
  ModuleCat.restrictScalars_isEquivalence_of_ringEquiv kzEquiv.{u}.symm

instance restrKZ_preservesHomology : (restrKZ.{u}).PreservesHomology := by
  have h1 : PreservesFiniteLimits (restrKZ.{u}) := inferInstance
  have h2 : PreservesFiniteColimits (restrKZ.{u}) := inferInstance
  exact ((Functor.exact_tfae (restrKZ.{u})).out 3 4 (a := _)
    (b := PreservesFiniteLimits (restrKZ.{u}) ∧ PreservesFiniteColimits (restrKZ.{u}))).2 ⟨h1, h2⟩

instance restrKZ_preservesCoproducts (T : Type u) : PreservesColimitsOfShape (Discrete T) (restrKZ.{u}) :=
  inferInstance

/-- The restricted coefficient module is the integer module `KZ`. -/
def restrKZ_coeffIso : restrKZ.{u}.obj (ModuleCat.of KZ.{u} KZ.{u}) ≅ ModuleCat.of ℤ KZ.{u} :=
  LinearEquiv.toModuleIso
    { toFun := fun x => x
      invFun := fun x => x
      map_add' := fun _ _ => rfl
      map_smul' := fun r x => by
        change (kzEquiv.{u}.symm r) * x = r • x
        rw [kzEquiv_symm_intCast, ← zsmul_eq_mul]
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

/-- **`H_j(K; KZ)` vanishes as soon as `H_j(K; ℤ-module KZ)` does.** -/
theorem isZero_kz_of_int (K : SSet.{u}) (j : ℕ)
    (h : IsZero (K.homology (ModuleCat.of ℤ KZ.{u}) j)) : IsZero (K.homology (ModuleCat.of KZ.{u} KZ.{u}) j) := by
  have e : restrKZ.{u}.obj (K.homology (ModuleCat.of KZ.{u} KZ.{u}) j) ≅ K.homology (ModuleCat.of ℤ KZ.{u}) j :=
    SphereZigzagCoordinates.homologyMapIsoF restrKZ.{u} K (ModuleCat.of KZ.{u} KZ.{u}) j ≪≫
      (HomologicalComplex.homologyFunctor _ _ j).mapIso
        (((SSet.chainComplexFunctor (ModuleCat.{u} ℤ)).mapIso restrKZ_coeffIso).app K)
  let M : ModuleCat.{u} KZ.{u} := K.homology (ModuleCat.of KZ.{u} KZ.{u}) j
  have hs : Subsingleton (restrKZ.{u}.obj M) := ModuleCat.subsingleton_of_isZero (h.of_iso e)
  have : Subsingleton M := hs
  exact ModuleCat.isZero_of_subsingleton M

/-- **`H_j(∇B(n); KZ) = 0` for `1 ≤ j < n`.** -/
theorem isZero_kzHomology_nablaLevel (B : GammaSpace.{u}) (n j : ℕ) (hj1 : 1 ≤ j) (hjn : j < n) :
    IsZero ((PtSSet.toSSet.obj (B.nablaLevel n)).homology (ModuleCat.of KZ.{u} KZ.{u}) j) :=
  isZero_kz_of_int _ j (isZero_homology_of_redHomology (ModuleCat.of ℤ KZ.{u}) (B.nablaLevel n) j hj1
    (isZero_redHomology_nablaLevel (ModuleCat.of ℤ KZ.{u}) n B j hjn))

/-- **`H_j(Sing |∇B(n)|; KZ) = 0` for `1 ≤ j < n`**, through the original unit. -/
theorem isZero_singKZHomology_nablaLevel (B : GammaSpace.{u}) (n j : ℕ) (hj1 : 1 ≤ j) (hjn : j < n) :
    IsZero ((TopCat.toSSet.obj (SSet.toTop.obj (PtSSet.toSSet.obj (B.nablaLevel n)))).homology
      (ModuleCat.of KZ.{u} KZ.{u}) j) := by
  have := StableAdams.ArithmeticFractureSquare.SimplicialModel.isIso_homologyMap_unit KZ.{u} (PtSSet.toSSet.obj (B.nablaLevel n)) j
  exact (isZero_kzHomology_nablaLevel B n j hj1 hjn).of_iso
    (asIso (SSet.homologyMap (sSetTopAdj.unit.app (PtSSet.toSSet.obj (B.nablaLevel n)))
      (ModuleCat.of KZ.{u} KZ.{u}) j)).symm

/-- **`π_j(|∇B(n)|, ∗) = 0` for every `j < n`**, in every universe. -/
theorem subsingleton_pi_nablaLevel_universe (B : GammaSpace.{u}) (n : ℕ) :
    ∀ j < n, Subsingleton (HomotopyGroup (Fin j) (SSet.toTop.obj (PtSSet.toSSet.obj (B.nablaLevel n)))
      (PtSSet.realBase (B.nablaLevel n))) := by
  intro j
  induction j using Nat.strong_induction_on with
  | _ j ih =>
  intro hj
  match j, ih, hj with
  | 0, _, hj =>
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    exact subsingleton_pi0_nablaLevel B m _
  | 1, _, hj =>
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
    exact subsingleton_pi1_nablaLevel B m
  | k + 2, ih, hj =>
    have e := hurewiczU (n := k)
      (X := SSet.toTop.obj (PtSSet.toSSet.obj (B.nablaLevel n))) (x := PtSSet.realBase (B.nablaLevel n))
      (fun i hi => ih i hi (by omega))
    have hz := isZero_singKZHomology_nablaLevel B n (k + 2) (by omega) hj
    have : Subsingleton (((TauCeti.singularChains KZ.{u}).obj
        (TopCat.of (SSet.toTop.obj (PtSSet.toSSet.obj (B.nablaLevel n))))).homology (k + 2)) :=
      ModuleCat.subsingleton_of_isZero hz
    exact e.injective.subsingleton

/-- **The negative stable homotopy groups of `∇B` vanish**, for every reduced Γ-space in every universe. -/
theorem isZero_stableHomotopyGroup_nabla_universe
    (B : StableAdams.GammaSpaceHomotopyTheory.GammaSpace.{u}) (q : ℤ) (hq : q < 0) :
    IsZero (B.nabla.stableHomotopyGroup q) :=
  isZero_stableHomotopyGroup_of_levelConnected B.nabla
    (fun N j hj => subsingleton_pi_nablaLevel_universe B N j hj) q hq

end StableAdams.ConnectiveComplexKTheory.GammaConnectivity
