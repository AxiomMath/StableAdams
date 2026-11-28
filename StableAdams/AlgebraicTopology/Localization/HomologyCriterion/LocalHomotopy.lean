module

public import StableAdams.AlgebraicTopology.FractureSquare.HomotopyGroups
public import StableAdams.AlgebraicTopology.Localization.HomologyCriterion.Bockstein
public import StableAdams.AlgebraicTopology.SerreSpectralSequence.Abutment
import Mathlib.Algebra.Category.ModuleCat.ChangeOfRingsExact
import Mathlib.Tactic.Basify
import Mathlib.Tactic.ENatToNat
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar
import StableAdams.AlgebraicTopology.LocalCoefficient.SerreFibration.ConnectedCover
import StableAdams.AlgebraicTopology.Localization.HomologyCriterion.LocalHomology
import StableAdams.AlgebraicTopology.Localization.HomologyCriterion.UniquelyDivisibleAcyclic
import StableAdams.AlgebraicTopology.Localization.Acyclicity.HomologyEquivalenceFiber
import Std.Internal.Order.Automation
import TauCeti.AlgebraicTopology.Singular.Cubical.Based.Retraction
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Simply connected spaces with `ℤ_(p)`-local reduced homology have `ℤ_(p)`-local homotopy

* `isZero_modl_of_bijective` (Bockstein, converse direction): if `ℓ •` is bijective on
  `H_{n+1}(X; ℤ)` and injective on `H_n(X; ℤ)`, then `H_{n+1}(X; ℤ/ℓ) = 0`;
* `bijective_pi_of_modl`: for `Z` simply connected of pointed CW type with
  `H_{q+1}(Z; ℤ/ℓ) = 0` for all `q`, `ℓ •` is bijective on every `π_{k+2}(Z)` (induction up the
  Postnikov tower: the stage `P_{k+1}Z` is `ℤ/ℓ`-acyclic; the connected cover `Z⟨k+2⟩` has
  `H_{k+2}` and `H_{k+3}` mod `ℓ` zero by the Serre left edge over the simply connected base; the
  Bockstein makes `ℓ` bijective on `H_{k+2}(Z⟨k+2⟩; ℤ)`, which is `π_{k+2}` by the integral Hurewicz
  isomorphism);
* **`isLocal_pi_of_isLocal_singH`**: positive-degree integral homology `SP p`-local implies every
  `π_{k+2}` is `SP p`-local.
-/

open CategoryTheory Limits AlgebraicTopology HomotopicalAlgebra
open StableAdams.ArithmeticFractureSquare.Telescope StableAdams.ArithmeticFractureSquare.PostnikovTower StableAdams.ArithmeticFractureSquare.ConnectedCover
  StableAdams.ArithmeticFractureSquare.SerreSS StableAdams.ArithmeticFractureSquare.SerreSingularTransport StableAdams.ArithmeticFractureSquare.Serre StableAdams.ArithmeticFractureSquare.PostnikovFibers
  SSet.modelCategoryQuillen StableAdams.GammaSpaceHomotopyTheory.KanQuillen StableAdams.ArithmeticFractureSquare.SimpleRAcyclic
open scoped Topology Topology.Homotopy

universe u

noncomputable section

namespace StableAdams.ArithmeticFractureSquare.SerreLocal

section BockConv

variable (ℓ : ℕ) [Fact ℓ.Prime]

lemma homologyMap_bock_f (X : SSet.{u}) (n : ℕ) :
    HomologicalComplex.homologyMap (IntegralCoeff.coeffMap (bockSC.{u} ℓ).f X) n = (ℓ : ℕ) • 𝟙 _ := by
  simp only [bockSC, IntegralCoeff.coeffMap, Functor.map_nsmul, CategoryTheory.Functor.map_id,
    NatTrans.app_nsmul, NatTrans.id_app]
  exact ((HomologicalComplex.homologyFunctor _ _ n).map_nsmul (f := 𝟙 _) (n := ℓ)).trans
    (by rw [CategoryTheory.Functor.map_id]; rfl)

omit [Fact ℓ.Prime] in
lemma coe_nsmul_id (M : ModuleCat.{u} (ULift.{u} ℤ)) :
    ⇑(((ℓ : ℕ) • 𝟙 M) : M ⟶ M).hom = fun x => (ℓ : ℕ) • x := by
  ext x
  simp

/-- Restriction of scalars reflects vanishing homology. -/
lemma isZero_homology_of_res {K : ChainComplex (ModuleCat.{u} (ULift.{u} (ZMod ℓ))) ℕ} (n : ℕ)
    (h : IsZero ((((resℓ.{u} ℓ).mapHomologicalComplex _).obj K).homology n)) :
    IsZero (K.homology n) := by
  rw [← HomologicalComplex.exactAt_iff_isZero_homology] at h ⊢
  exact (ShortComplex.exact_map_iff_of_faithful (K.sc n) (resℓ.{u} ℓ)).1 h

/-- **Bockstein, converse.** -/
theorem isZero_modl_of_bijective (X : SSet.{u}) (n : ℕ)
    (hb : Function.Bijective (fun x : (X.chainComplex Zl.{u}).homology (n + 1) => (ℓ : ℕ) • x))
    (hi : Function.Injective (fun x : (X.chainComplex Zl.{u}).homology n => (ℓ : ℕ) • x)) :
    IsZero ((X.chainComplex (ModuleCat.of (ULift.{u} (ZMod ℓ)) (ULift.{u} (ZMod ℓ)))).homology
      (n + 1)) := by
  have hS := shortExact_coeffMap (bockSC_shortExact.{u} ℓ) X
  have e : X.chainComplex (Fl.{u} ℓ) ≅ ((resℓ.{u} ℓ).mapHomologicalComplex _).obj
      (X.chainComplex (ModuleCat.of (ULift.{u} (ZMod ℓ)) (ULift.{u} (ZMod ℓ)))) :=
    (IntegralCoeff.absIso (resℓ.{u} ℓ) (resIso.{u} ℓ) X).symm
  refine isZero_homology_of_res ℓ (n + 1) ?_
  refine IsZero.of_iso ?_ ((HomologicalComplex.homologyFunctor _ _ (n + 1)).mapIso e).symm
  have hepi : Epi (HomologicalComplex.homologyMap (IntegralCoeff.coeffMap (bockSC.{u} ℓ).f X) (n + 1)) := by
    rw [homologyMap_bock_f]
    have := hb.2
    rw [← coe_nsmul_id] at this
    exact (ModuleCat.epi_iff_surjective _).2 this
  have hmono : Mono (HomologicalComplex.homologyMap (IntegralCoeff.coeffMap (bockSC.{u} ℓ).f X) n) := by
    rw [homologyMap_bock_f]
    have := hi
    rw [← coe_nsmul_id] at this
    exact (ModuleCat.mono_iff_injective _).2 this
  have hg0 : HomologicalComplex.homologyMap (IntegralCoeff.coeffMap (bockSC.{u} ℓ).g X) (n + 1) = 0 :=
    (cancel_epi (HomologicalComplex.homologyMap (IntegralCoeff.coeffMap (bockSC.{u} ℓ).f X) (n + 1))).1 (by
      rw [comp_zero, ← HomologicalComplex.homologyMap_comp]
      have : IntegralCoeff.coeffMap (bockSC.{u} ℓ).f X ≫ IntegralCoeff.coeffMap (bockSC.{u} ℓ).g X = 0 := by
        rw [IntegralCoeff.coeffMap, IntegralCoeff.coeffMap, ← NatTrans.comp_app, ← Functor.map_comp,
          (bockSC.{u} ℓ).zero, Functor.map_zero, NatTrans.app_zero]
      rw [this, HomologicalComplex.homologyMap_zero])
  have hδm : Mono (hS.δ (n + 1) n (by simp)) := (hS.homology_exact₃ (n + 1) n (by simp)).mono_g hg0
  have hδ0 : hS.δ (n + 1) n (by simp) = 0 :=
    (cancel_mono (HomologicalComplex.homologyMap (IntegralCoeff.coeffMap (bockSC.{u} ℓ).f X) n)).1 ((hS.δ_comp (n + 1) n (by simp)).trans zero_comp.symm)
  have hz : IsZero ((X.chainComplex (bockSC.{u} ℓ).X₃).homology (n + 1)) := by
    rw [IsZero.iff_id_eq_zero]
    exact hδm.right_cancellation _ _ (by rw [hδ0]; simp)
  exact hz

end BockConv

section Simply

/-- A path-connected space whose `π₁` vanishes at one point is simply connected. -/
theorem simplyConnectedSpace_of_subsingleton_pi1_at {X : Type*} [TopologicalSpace X]
    [PathConnectedSpace X] (x₀ : X) (h : Subsingleton (HomotopyGroup (Fin 1) X x₀)) :
    SimplyConnectedSpace X := by
  have hx : ∀ x : X, Subsingleton (FundamentalGroup X x) := fun x => by
    have : Subsingleton (FundamentalGroup X x₀) :=
      (HomotopyGroup.pi1EquivFundamentalGroup (X := X) (x := x₀)).symm.subsingleton
    exact (FundamentalGroup.fundamentalGroupMulEquivOfPath (PathConnectedSpace.somePath x₀ x)).symm.subsingleton
  rw [simply_connected_iff_loops_nullhomotopic]
  refine ⟨inferInstance, fun x γ => ?_⟩
  have := hx x
  exact (FundamentalGroupoid.fromPath_eq_iff_homotopic γ (Path.refl x)).1
    (congrArg End.asHom (Subsingleton.elim (α := FundamentalGroup X x) (.of _) (.of _)))

end Simply

section Tower

variable (ℓ : ℕ) [Fact ℓ.Prime] {Z : Type u} [TopologicalSpace Z] [SimplyConnectedSpace Z] {z₀ : Z}
  (hZ : HasPointedCWType Z z₀)

/-- The `ℤ/ℓ` coefficient ring. -/
abbrev Rl : Type u := ULift.{u} (ZMod ℓ)

include hZ in
/-- **Mod `ℓ` acyclicity forces uniquely `ℓ`-divisible homotopy.** -/
theorem bijective_pi_of_modl (hH : ∀ q : ℕ, IsZero (mathlibH (Rl.{u} ℓ) (TopCat.of Z) (q + 1))) :
    ∀ k : ℕ, Function.Bijective (fun x : Additive (π_ (k + 2) Z z₀) => ℓ • x) := by
  have hsub := subsingleton_pi1 (Z := Z) (z₀ := z₀)
  have hab : ∀ a b : π_ 1 Z z₀, a * b = b * a := fun _ _ => Subsingleton.elim _ _
  have h1 : Function.Bijective (fun x : PiOneAb Z z₀ hab => ℓ • x) := by
    have : Subsingleton (PiOneAb Z z₀ hab) := hsub
    exact ⟨fun _ _ _ => Subsingleton.elim _ _, fun y => ⟨y, Subsingleton.elim _ _⟩⟩
  have hℓ := natCast_ulift_zmod_self.{u} ℓ
  have hunit := isUnit_natCast_ulift_zmod.{u} ℓ
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
  set R := Rl.{u} ℓ
  -- the base `P_{k+1}Z` is `R`-acyclic
  have hP := isZero_reduced_P_of_bijective R ℓ hℓ hunit hZ hab h1 (k + 1) (by omega)
    (fun j hj => ih j (by omega))
  let p := totProjTop hZ hab k
  have := isKanFibration_toSSet_map p (isSerreFibration_totProj hZ hab k)
  have := pathConnectedSpace_P hZ hab (k + 1)
  have : PathConnectedSpace (p.hom ⁻¹' {base hZ hab (k + 1)}) := pathConnectedSpace_Cov hZ hab k
  have : SimplyConnectedSpace (P hZ hab (k + 1)) := by
    refine simplyConnectedSpace_of_subsingleton_pi1_at (base hZ hab (k + 1)) ?_
    exact (Equiv.ofBijective _ (bijective_map_unit hZ hab (k + 1) 1 (by omega))).symm.subsingleton
  have hconn : ∀ i < k + 2, Subsingleton (HomotopyGroup (Fin i) (Cov hZ hab k) (covBase hZ hab k)) :=
    fun i hi => subsingleton_homotopyGroup_Cov_lt hZ hab k _ i hi
  have hT : ∀ q, IsZero (mathlibH R (TopCat.of (Tot hZ hab k)) (q + 1)) := fun q =>
    (hH q).of_iso (@asIso _ _ _ _ _
      (isIso_singularHomology_map_mappingPathConst (TopCat.ofHom (unit hZ hab (k + 1))) R (q + 1))).symm
  have hPs : ∀ q, IsZero (mathlibH R (P hZ hab (k + 1)) (q + 1)) := fun q =>
    isZero_succ_of_reduced _ _ hP q
  have hlowF : ∀ b : ℕ, 1 ≤ b → b < k + 2 → IsZero (mathlibH R (fiberTop p (base hZ hab (k + 1))) b) :=
    fun b hb hbn => TauCeti.isZero_singularHomologyFunctor_of_subsingleton_homotopyGroup
      (X := fiberTop p (base hZ hab (k + 1))) (x := covBase hZ hab k) hconn R (by omega) hbn
  have hC2 : IsZero (mathlibH R (fiberTop p (base hZ hab (k + 1))) (k + 2)) :=
    isZero_fibre_of_isZero_total R p (base hZ hab (k + 1)) (k + 2)
      (fun γ => SimplyConnectedRComparison.monodromy_hom_eq_id R p (k + 2) γ)
      (hPs (k + 2)) hlowF (hT (k + 1))
  have hC3 : IsZero (mathlibH R (fiberTop p (base hZ hab (k + 1))) (k + 3)) :=
    isZero_fibre_of_isZero_total R p (base hZ hab (k + 1)) (k + 3)
      (fun γ => SimplyConnectedRComparison.monodromy_hom_eq_id R p (k + 3) γ)
      (hPs (k + 3))
      (fun b hb hbn => by
        rcases Nat.lt_or_ge b (k + 2) with h | h
        · exact hlowF b hb h
        · obtain rfl : b = k + 2 := by omega
          exact hC2)
      (hT (k + 2))
  -- Bockstein on the cover
  have hB := bijective_smul_homology_of_modl ℓ
    (TopCat.toSSet.obj (fiberTop p (base hZ hab (k + 1)))) (k + 2) hC2 hC3
  -- integral Hurewicz on the cover
  let h := StableAdams.ArithmeticFractureSquare.AbelianPresentation.hurewiczU (X := Cov hZ hab k) (x := covBase hZ hab k)
    (n := k) hconn
  have hπC : Function.Bijective
      (fun x : Additive (π_ (k + 2) (Cov hZ hab k) (covBase hZ hab k)) => ℓ • x) := by
    have : (fun x : Additive (π_ (k + 2) (Cov hZ hab k) (covBase hZ hab k)) => ℓ • x) =
        h.symm ∘ (fun y => ℓ • y) ∘ h := by
      funext x
      simp [map_nsmul]
    rw [this]
    exact h.symm.bijective.comp (hB.comp h.bijective)
  -- `π_{k+2} Z⟨k+2⟩ ≅ π_{k+2} Z`
  let e : Additive (π_ (k + 2) (Cov hZ hab k) (covBase hZ hab k)) ≃+ Additive (π_ (k + 2) Z z₀) :=
    MulEquiv.toAdditive (MulEquiv.ofBijective
      (HomotopyGroup.mapHom (N := Fin (k + 2)) (coverMap hZ hab k) rfl)
      (bijective_map_coverMap hZ hab k (k + 2) le_rfl))
  have : (fun x : Additive (π_ (k + 2) Z z₀) => ℓ • x) = e ∘ (fun y => ℓ • y) ∘ e.symm := by
    funext x
    simp [map_nsmul]
  rw [this]
  exact e.bijective.comp (hπC.comp e.symm.bijective)

end Tower

section Final

variable (p : ℕ) [Fact p.Prime] {Z : Type u} [TopologicalSpace Z] [SimplyConnectedSpace Z] {z₀ : Z}
  (hZ : HasPointedCWType Z z₀)

/-- `ℓ •` is injective on `H_0(Z; ℤ) ≅ ℤ` for path-connected `Z`. -/
theorem injective_smul_homology_zero (ℓ : ℕ) [Fact ℓ.Prime] :
    Function.Injective (fun x : (mathlibH (ULift.{u} ℤ) (TopCat.of Z) 0 : Type u) => (ℓ : ℕ) • x) := by
  have hℓ : (ℓ : ℤ) ≠ 0 := by exact_mod_cast (Fact.out : ℓ.Prime).ne_zero
  let ε := asIso (TopCat.singularHomology₀ε (TopCat.of Z) (ModuleCat.of (ULift.{u} ℤ) (ULift.{u} ℤ)))
  let e : (mathlibH (ULift.{u} ℤ) (TopCat.of Z) 0 : Type u) ≃ₗ[ULift.{u} ℤ] ULift.{u} ℤ :=
    ε.toLinearEquiv
  intro a b hab
  apply e.injective
  have h := congrArg e hab
  simp only [map_nsmul] at h
  apply ULift.ext
  have h' := congrArg ULift.down h
  change (ℓ : ℕ) • (e a).down = (ℓ : ℕ) • (e b).down at h'
  simp only [nsmul_eq_mul] at h'
  exact_mod_cast mul_left_cancel₀ hℓ h'

include hZ in
/-- **The converse Serre-class theorem.** For `Z` simply connected of pointed CW type whose
positive-degree integral homology groups are `SP p`-local, every `π_{k+2}(Z)` is `SP p`-local. -/
theorem isLocal_pi_of_isLocal_singH
    (hH : ∀ k : ℕ, LocalizationCalculus.IsLocal (ArithmeticFracture.SP p)
      (SerreSS.singH (ULift.{u} ℤ) (TopCat.of Z) (k + 1)))
    (k : ℕ) : LocalizationCalculus.IsLocal (ArithmeticFracture.SP p) (Additive (π_ (k + 2) Z z₀)) := by
  refine isLocal_of_primes p _ fun ℓ hℓ hℓp => ?_
  have : Fact ℓ.Prime := ⟨hℓ⟩
  have hmem : (ℓ : ℤ) ∈ ArithmeticFracture.SP p :=
    (LocalizationCalculus.mem_Spos p _).2 ⟨by exact_mod_cast hℓ.pos,
      fun h => hℓp (by exact_mod_cast h)⟩
  -- `ℓ` is bijective on `H_{q+1}(Z; ℤ)` (Mathlib model)
  have hbij : ∀ q : ℕ, Function.Bijective
      (fun x : (mathlibH (ULift.{u} ℤ) (TopCat.of Z) (q + 1) : Type u) => (ℓ : ℕ) • x) := by
    intro q
    let e := abutmentEquiv (ULift.{u} ℤ) (TopCat.of Z) (q + 1)
    have h0 := hH q _ hmem
    have h1 : Function.Bijective
        (fun x : SerreSS.singH (ULift.{u} ℤ) (TopCat.of Z) (q + 1) => (ℓ : ℕ) • x) := by
      convert h0 using 2 with x
      simp
    have : (fun y : (mathlibH (ULift.{u} ℤ) (TopCat.of Z) (q + 1) : Type u) => (ℓ : ℕ) • y) =
        e ∘ (fun x => (ℓ : ℕ) • x) ∘ e.symm := by
      funext y
      simp [map_nsmul]
    rw [this]
    exact e.bijective.comp (h1.comp e.symm.bijective)
  have hmod : ∀ q : ℕ, IsZero (mathlibH (Rl.{u} ℓ) (TopCat.of Z) (q + 1)) := by
    intro q
    refine isZero_modl_of_bijective ℓ (TopCat.toSSet.obj (TopCat.of Z)) q (hbij q) ?_
    cases q with
    | zero => exact injective_smul_homology_zero ℓ
    | succ q => exact (hbij q).1
  have := bijective_pi_of_modl ℓ hZ hmod k
  convert this using 2 with x

end Final

end StableAdams.ArithmeticFractureSquare.SerreLocal
