module

public import StableAdams.AlgebraicTopology.SerreSpectralSequence.EdgeMap.LeftColumnAcyclicBase
public import StableAdams.AlgebraicTopology.Hurewicz.Cubical.Coefficients
public import StableAdams.AlgebraicTopology.Localization.Acyclicity.PostnikovStage
public import StableAdams.AlgebraicTopology.Localization.Acyclicity.SimpleAcyclicDegreeOne
public import StableAdams.AlgebraicTopology.Postnikov.ConnectedCover
public import StableAdams.RingTheory.Localization.Int.LocalAddCommGroup
import Mathlib.Tactic.TypeStar
import StableAdams.AlgebraicTopology.SerreSpectralSequence.EdgeMap.MappingPathHomology
import StableAdams.AlgebraicTopology.LocalCoefficient.SerreFibration.ConnectedCover
import StableAdams.AlgebraicTopology.Localization.Acyclicity.TorsionEilenbergMacLane
import TauCeti.AlgebraicTopology.Singular.Cubical.Based.Retraction
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Simple `R`-acyclic spaces have `S`-torsion homotopy

If `Z` is a connected simple space of CW homotopy type and `H̃_*(Z;R)=0`, then
`π_nZ ⊗_ℤ R = 0` for every `n ≥ 1`, with the abelian fundamental group in degree one.

Conventions.
* `S : Submonoid ℤ`, `R = S⁻¹ℤ = LocalizationCalculus.R S`; homology is taken with coefficients
  `ULift.{u} (S⁻¹ℤ)` (the coefficient ring must live in the universe of the space).
* `Z : Type u` is path connected, of pointed CW type
  (`Telescope.HasPointedCWType`), and simple: `π₁(Z, z₀)` acts trivially on every `πᵢ(Z, z₀)` by
  the ordinary action `Serre.ordAct`. In degree one this is conjugation, so `π₁` is
  abelian (`ConnectedCover.comm_of_ordAct_one`), written additively as `PostnikovTower.PiOneAb`.
* `H̃_*(Z; R) = 0` is `TauCeti.reducedSingularHomologyFunctor` vanishing in every degree.
* homotopy groups are Mathlib's cubical `π_ n`; `π_n ⊗_ℤ R` is `R ⊗[ℤ] Additive (π_ n Z z₀)` for
  `n ≥ 2` and `R ⊗[ℤ] PiOneAb Z z₀ hab` for `n = 1` (the tensor product is written `R ⊗ A` as in
  `LocalizationCalculus`).

Proof.
* degree one (`subsingleton_tensor_piOneAb`): `H₁(Z;R)=0` forces `π₁Z ⊗ R = 0`, through
  `H₁(K(π₁,1);R) = π₁ ⊗ R` (group homology of the homogeneous bar) and the Serre bottom row of
  `Z → P₁Z` — instead of the degree-one Hurewicz theorem, which the version adapted from Tau Ceti only provides in
  `Type 0`;
* induction: if `π₁, …, π_{n-1}` are `S`-torsion, the finite tower `P_{n-1}Z` is `R`-acyclic
  (`isZero_reduced_P`, acyclic-fibre Serre edge);
* the connected cover `C = Z⟨n⟩ → M_{u_{n-1}} → P_{n-1}Z` has `(n-1)`-connected fibre, so
  `H_b(C;R)=0` for `0 < b < n` (Tau Ceti based-cube retraction), trivial monodromy on
  `H_n(C;R)` (simple `Z`), and `R`-acyclic base, so no differential hits `E²_{0,n}` and
  `H_n(C;R) ↪ H_n(M;R) ≅ H_n(Z;R) = 0` (`isZero_fibre_of_isZero_total`);
* `π_n Z ≅ π_n C` and the Hurewicz map with coefficients `π_n C ⊗ R ↪ H_n(C;R)`
  (`subsingleton_tensor_of_isZero`) give `π_n Z ⊗ R = 0`.
Only finite truncations `P_{n-1}Z` are used, separately for each `n`.
-/

open CategoryTheory Limits AlgebraicTopology HomotopicalAlgebra TensorProduct
open StableAdams.ArithmeticFractureSquare.Telescope StableAdams.ArithmeticFractureSquare.PostnikovTower StableAdams.ArithmeticFractureSquare.ConnectedCover
  StableAdams.ArithmeticFractureSquare.SerreSS StableAdams.ArithmeticFractureSquare.SerreSingularTransport StableAdams.ArithmeticFractureSquare.Serre
  SSet.modelCategoryQuillen StableAdams.GammaSpaceHomotopyTheory.KanQuillen
open scoped Topology Topology.Homotopy

universe u

noncomputable section

namespace StableAdams.ArithmeticFractureSquare.SimpleRAcyclic

/-- The coefficient ring `S⁻¹ℤ`, lifted to universe `u`. -/
abbrev RU (S : Submonoid ℤ) : Type u := ULift.{u} (LocalizationCalculus.R S)

/-- `ULift (S⁻¹ℤ) ≃ S⁻¹ℤ` as abelian groups. -/
def ruAddEquiv (S : Submonoid ℤ) : RU.{u} S ≃ₗ[ℤ] LocalizationCalculus.R S :=
  (AddEquiv.ulift (α := LocalizationCalculus.R S)).toIntLinearEquiv

/-- **`π ⊗ R = 0` in the lifted form is elementwise `S`-torsion.** -/
theorem sTorsion_of_subsingleton_ru (S : Submonoid ℤ) (A : Type*) [AddCommGroup A]
    (h : Subsingleton (RU.{u} S ⊗[ℤ] A)) : ∀ a : A, ∃ s ∈ S, s • a = 0 := by
  have h' : Subsingleton (LocalizationCalculus.R S ⊗[ℤ] A) :=
    (TensorProduct.congr (ruAddEquiv S) (LinearEquiv.refl ℤ A)).toEquiv.subsingleton_congr.1 h
  refine (LocalizationCalculus.tensor_subsingleton_iff S A).1 ?_
  convert h' using 2 <;> first | rfl | exact Subsingleton.elim _ _

/-- **Elementwise `S`-torsion gives `S⁻¹ℤ ⊗ A = 0`** (`LocalizationCalculus.tensor_subsingleton_iff`,
read with the canonical `ℤ`-module structure of `S⁻¹ℤ`). -/
theorem subsingleton_tensor_of_sTorsion (S : Submonoid ℤ) (A : Type*) [AddCommGroup A]
    (h : ∀ a : A, ∃ s ∈ S, s • a = 0) : Subsingleton (LocalizationCalculus.R S ⊗[ℤ] A) := by
  have h' := (LocalizationCalculus.tensor_subsingleton_iff S A).2 h
  convert h' using 2 <;> first | rfl | exact Subsingleton.elim _ _

/-- Elementwise `S`-torsion transported along an additive equivalence. -/
theorem sTorsion_of_addEquiv (S : Submonoid ℤ) {A B : Type*} [AddCommGroup A] [AddCommGroup B]
    (e : A ≃+ B) (h : ∀ a : A, ∃ s ∈ S, s • a = 0) : ∀ b : B, ∃ s ∈ S, s • b = 0 := by
  intro b
  obtain ⟨s, hs, hsa⟩ := h (e.symm b)
  refine ⟨s, hs, ?_⟩
  rw [← e.apply_symm_apply b, ← map_zsmul, hsa, map_zero]

/-- Unreduced homology in positive degrees from reduced acyclicity. -/
theorem isZero_succ_of_reduced (R : Type u) [CommRing R] (X : TopCat.{u})
    (h : ∀ n, IsZero ((TauCeti.reducedSingularHomologyFunctor (ModuleCat.of R R) n).obj X))
    (n : ℕ) :
    IsZero (((singularHomologyFunctor (ModuleCat.{u} R) (n + 1)).obj (ModuleCat.of R R)).obj X) :=
  (h (n + 1)).of_iso ((TauCeti.reducedSingularHomologySuccIso (ModuleCat.of R R) n).app _).symm

section Steps

variable (S : Submonoid ℤ) {Z : Type u} [TopologicalSpace Z] [PathConnectedSpace Z] {z₀ : Z}
  (hZ : HasPointedCWType Z z₀)

include hZ

/-- **Degree one**: `π₁Z ⊗ R = 0`, i.e. `π₁Z` is
elementwise `S`-torsion. -/
theorem sTorsion_piOneAb (hab : ∀ a b : π_ 1 Z z₀, a * b = b * a)
    (hacyc : ∀ n, IsZero ((TauCeti.reducedSingularHomologyFunctor
      (ModuleCat.of (RU.{u} S) (RU.{u} S)) n).obj (TopCat.of Z))) :
    ∀ a : PiOneAb Z z₀ hab, ∃ s ∈ S, s • a = 0 :=
  sTorsion_of_subsingleton_ru S _
    (subsingleton_tensor_piOneAb (RU.{u} S) hZ hab (isZero_succ_of_reduced _ _ hacyc 0))

/-- **The connected-cover step**, `n = k + 2`: if `π₁Z` and
`π_iZ` for `2 ≤ i ≤ n - 1` are elementwise `S`-torsion, so is `π_nZ`. -/
theorem sTorsion_step
    (hsimple : ∀ (i : ℕ) (g : π_ 1 Z z₀) (c : π_ i Z z₀), ordAct Z z₀ i g c = c)
    (hacyc : ∀ n, IsZero ((TauCeti.reducedSingularHomologyFunctor
      (ModuleCat.of (RU.{u} S) (RU.{u} S)) n).obj (TopCat.of Z)))
    (h1 : ∀ a : PiOneAb Z z₀ (comm_of_ordAct_one (hsimple 1)), ∃ s ∈ S, s • a = 0) (k : ℕ)
    (hlow : ∀ j : ℕ, j < k → ∀ a : Additive (π_ (j + 2) Z z₀), ∃ s ∈ S, s • a = 0) :
    ∀ a : Additive (π_ (k + 2) Z z₀), ∃ s ∈ S, s • a = 0 := by
  set hab := comm_of_ordAct_one (hsimple 1)
  set RS := RU.{u} S
  have hS : ∀ s ∈ S, IsUnit (s : RS) := STorsionEM.isUnit_ulift_localization S
  -- the base `P_{n-1}Z` is `R`-acyclic
  have hP := isZero_reduced_P hZ hab RS S hS h1 (k + 1) (by omega)
    (fun j hj => hlow j (by omega))
  -- the connected-cover fibration `Z⟨n⟩ → M_u → P_{n-1}Z`
  let p := totProjTop hZ hab k
  have := isKanFibration_toSSet_map p (isSerreFibration_totProj hZ hab k)
  have := pathConnectedSpace_P hZ hab (k + 1)
  have : PathConnectedSpace (p.hom ⁻¹' {base hZ hab (k + 1)}) := pathConnectedSpace_Cov hZ hab k
  have hconn : ∀ i < k + 2, Subsingleton (HomotopyGroup (Fin i) (Cov hZ hab k) (covBase hZ hab k)) :=
    fun i hi => subsingleton_homotopyGroup_Cov_lt hZ hab k _ i hi
  have hiso := isIso_singularHomology_map_mappingPathConst (TopCat.ofHom (unit hZ hab (k + 1)))
    RS (k + 2)
  have hT : IsZero (mathlibH RS (TopCat.of (Tot hZ hab k)) (k + 2)) :=
    (isZero_succ_of_reduced _ _ hacyc (k + 1)).of_iso (@asIso _ _ _ _ _ hiso).symm
  have hC : IsZero (mathlibH RS (fiberTop p (base hZ hab (k + 1))) (k + 2)) :=
    isZero_fibre_of_isZero_total RS p (base hZ hab (k + 1)) (k + 2)
      (fun γ => monodromy_hom_Cov_eq_id hZ hab k (hsimple (k + 2)) RS γ)
      (isZero_succ_of_reduced _ _ hP (k + 2))
      (fun b hb hbn => TauCeti.isZero_singularHomologyFunctor_of_subsingleton_homotopyGroup
        (X := fiberTop p (base hZ hab (k + 1))) (x := covBase hZ hab k) hconn RS (by omega) hbn)
      hT
  -- Hurewicz with coefficients on `Z⟨n⟩`
  have hten := subsingleton_tensor_of_isZero RS (X := Cov hZ hab k) (x := covBase hZ hab k)
    (n := k) hconn hC
  have htC := sTorsion_of_subsingleton_ru S _ hten
  -- `π_n Z⟨n⟩ ≅ π_n Z`
  let e : π_ (k + 2) (Cov hZ hab k) (covBase hZ hab k) ≃* π_ (k + 2) Z z₀ :=
    MulEquiv.ofBijective (HomotopyGroup.mapHom (N := Fin (k + 2)) (coverMap hZ hab k) rfl)
      (bijective_map_coverMap hZ hab k (k + 2) le_rfl)
  exact sTorsion_of_addEquiv S (MulEquiv.toAdditive e) htC

/-- **All homotopy groups are `S`-torsion** (by induction). -/
theorem sTorsion_all
    (hsimple : ∀ (i : ℕ) (g : π_ 1 Z z₀) (c : π_ i Z z₀), ordAct Z z₀ i g c = c)
    (hacyc : ∀ n, IsZero ((TauCeti.reducedSingularHomologyFunctor
      (ModuleCat.of (RU.{u} S) (RU.{u} S)) n).obj (TopCat.of Z))) (k : ℕ) :
    ∀ a : Additive (π_ (k + 2) Z z₀), ∃ s ∈ S, s • a = 0 := by
  have h1 := sTorsion_piOneAb S hZ (comm_of_ordAct_one (hsimple 1)) hacyc
  have key : ∀ m : ℕ, ∀ j : ℕ, j ≤ m → ∀ a : Additive (π_ (j + 2) Z z₀), ∃ s ∈ S, s • a = 0 := by
    intro m
    induction m with
    | zero =>
      intro j hj
      obtain rfl : j = 0 := by omega
      exact sTorsion_step S hZ hsimple hacyc h1 0 (fun j hj => absurd hj (by omega))
    | succ m ih =>
      intro j hj
      rcases Nat.lt_or_ge j (m + 1) with h | h
      · exact ih j (by omega)
      · obtain rfl : j = m + 1 := by omega
        exact sTorsion_step S hZ hsimple hacyc h1 (m + 1) (fun i hi => ih i (by omega))
  exact key k k le_rfl

end Steps

/-- Let `S ⊆ ℤ` be a multiplicative submonoid,
`R = S⁻¹ℤ`, and let `Z` be a path-connected space of pointed CW type which is simple (`π₁(Z, z₀)`
acts trivially on every `πᵢ(Z, z₀)`), with `H̃_*(Z; R) = 0` (coefficients `ULift R`). Then:
1. `π₁(Z, z₀)` is abelian;
2. `π₁Z ⊗_ℤ R = 0` (`π₁` written additively);
3. `π_n Z ⊗_ℤ R = 0` for every `n = k + 2 ≥ 2` (the commutative group structure on `π_n` is
   Mathlib's, available for the index `k + 2`);
4. equivalently (`LocalizationCalculus.tensor_subsingleton_iff`), `π₁Z` and every `π_n Z` are
   elementwise `S`-torsion;
5. (the finite stages used in the proof) every finite Postnikov stage `P_mZ`, `m ≥ 1`, of the
   tower is `R`-acyclic. -/
theorem simple_r_acyclic_space_homotopy (S : Submonoid ℤ) {Z : Type u} [TopologicalSpace Z]
    [PathConnectedSpace Z] (z₀ : Z) (hZ : HasPointedCWType Z z₀)
    (hsimple : ∀ (i : ℕ) (g : π_ 1 Z z₀) (c : π_ i Z z₀), ordAct Z z₀ i g c = c)
    (hacyc : ∀ n : ℕ, IsZero ((TauCeti.reducedSingularHomologyFunctor
      (ModuleCat.of (ULift.{u} (LocalizationCalculus.R S)) (ULift.{u} (LocalizationCalculus.R S)))
        n).obj (TopCat.of Z))) :
    -- 1. the fundamental group is abelian
    (∀ a b : π_ 1 Z z₀, a * b = b * a) ∧
    -- 2. `π₁ Z ⊗ R = 0`
    Subsingleton (LocalizationCalculus.R S ⊗[ℤ] PiOneAb Z z₀ (comm_of_ordAct_one (hsimple 1))) ∧
    -- 3. `π_n Z ⊗ R = 0` for `n = k + 2 ≥ 2`
    (∀ k : ℕ, Subsingleton (LocalizationCalculus.R S ⊗[ℤ] Additive (π_ (k + 2) Z z₀))) ∧
    -- 4. elementwise `S`-torsion
    (∀ a : PiOneAb Z z₀ (comm_of_ordAct_one (hsimple 1)), ∃ s ∈ S, s • a = 0) ∧
    (∀ (k : ℕ) (a : Additive (π_ (k + 2) Z z₀)), ∃ s ∈ S, s • a = 0) ∧
    -- 5. the finite Postnikov stages are `R`-acyclic
    (∀ m : ℕ, 1 ≤ m → ∀ n : ℕ, IsZero ((TauCeti.reducedSingularHomologyFunctor
      (ModuleCat.of (ULift.{u} (LocalizationCalculus.R S)) (ULift.{u} (LocalizationCalculus.R S)))
        n).obj (P hZ (comm_of_ordAct_one (hsimple 1)) m))) := by
  have h1 := sTorsion_piOneAb S hZ (comm_of_ordAct_one (hsimple 1)) hacyc
  have hk := sTorsion_all S hZ hsimple hacyc
  refine ⟨comm_of_ordAct_one (hsimple 1),
    subsingleton_tensor_of_sTorsion S _ h1,
    fun k => subsingleton_tensor_of_sTorsion S _ (hk k),
    h1, hk, fun m hm n => ?_⟩
  exact isZero_reduced_P hZ _ (RU.{u} S) S (STorsionEM.isUnit_ulift_localization S) h1 m hm
    (fun j _ => hk j) n

end StableAdams.ArithmeticFractureSquare.SimpleRAcyclic
