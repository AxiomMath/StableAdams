module

public import StableAdams.AlgebraicTopology.Localization.SimplyConnected.FiberSequence.FiniteProduct
public import StableAdams.AlgebraicTopology.AdamsConjecture.UniversalSphereBundle.Localization.Naturality
public import StableAdams.AlgebraicTopology.AdamsConjecture.UniversalSphereBundle.FiberSequence.Naturality
public import StableAdams.AlgebraicTopology.AdamsConjecture.UniversalSphereBundle.FiberSequence.ProductProjection
public import StableAdams.AlgebraicTopology.AdamsConjecture.UniversalSphereBundle.FiberSequence.FiniteCW
public import StableAdams.AlgebraicTopology.AdamsConjecture.UniversalSphereBundle.Localization.HomotopyFiber
public import StableAdams.AlgebraicTopology.AdamsConjecture.UniversalSphereBundle.Localization.SphereFiber
public import StableAdams.AlgebraicTopology.AdamsConjecture.UniversalSphereBundle.Localization.SingletonProjection
public import StableAdams.AlgebraicTopology.Localization.Acyclicity.HomologyEquivalenceTensor
public import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The localized finite product of the actual fibres

For the actual rigid bundle `E(I, S)` and an enumeration `s : Fin k ≃ S` (the empty family included), the fibre
`F(I, S) = |ULift Sing ∏_t V_t|` maps to the singleton fibres `F(i_{s_r}, 1)` by the realized fibre projections
`|Sing fibProj|` (the maps of `fib_d`):

* `fibCounit_fibProj`: the actual singular counit is natural for `fibProj`;
* **`bijective_pi_fibPair`**: the realized fibre projections are jointly bijective on every `π_{m+2}`, onto
  `∏_r π_{m+2} F(i_{s_r}, 1)` (counits, the product homeomorphism `fibProdHomeo` and `piHomotopyGroupEquiv`);
* **`weq_lsFibPair`**: the localized pairing `L_S F(I, S) → ∏_r L_S F(i_{s_r}, 1)` is a cubical weak equivalence, for
  every submonoid `S` (generic `weq_lsPair`; simple connectivity `sc_Fpt` and the pointed CW type of the realized
  fibres).
-/

open CategoryTheory Topology Limits Opposite Simplicial StableAdams.SectionedFibrationClassification StableAdams.ConnectiveComplexKTheory StableAdams.ArithmeticFractureSquare.SphereDegree
  StableAdams.ArithmeticFractureSquare.ReducedLocalization StableAdams.ArithmeticFractureSquare.StrictLocalizationHomotopy StableAdams.ArithmeticFractureSquare.StrictLocalizationFiber
  StableAdams.ArithmeticFractureSquare.Serre StableAdams.GammaSpaceHomotopyTheory.RealizationPiZero
open StableAdams.GammaSpaceHomotopyTheory.MixedVarianceBarComparison.ULiftReal

noncomputable section

namespace StableAdams.ArithmeticFractureSquare.RigidGLSphereBundle

variable {n : ℕ} {I : Fin n → ℕ} (S : Finset (Fin n)) {k : ℕ} (s : Fin k ≃ {t // t ∈ S})

/-- The realized fibre projection `F(I, S) → F(i_t, 1)`. -/
abbrev fibPr (t : Fin n) : PtHom (Fpt n I S) (Fpt 1 (singI (I := I) t) Finset.univ) :=
  realPt (TopCat.toSSet.map (fibProj n I S t)) ((singMap_vF _ _).trans (congrArg Untwist.vF (fibProj_bpt S t)))

/-- **Naturality of the actual singular counit** for the fibre projection. -/
theorem fibCounit_fibProj (t : Fin n) :
    (fibCounit 1 (singI (I := I) t) Finset.univ).comp (fibPr S t).toFun =
      (fibProj n I S t).hom.comp (fibCounit n I S) := by
  refine ContinuousMap.ext fun z => ?_
  change (sSetTopAdj.counit.app _).hom (hU _ ((SSet.toTop.map (SSet.uliftFunctor.{1, 0}.map
      (TopCat.toSSet.map (fibProj n I S t)))).hom z)) = (fibProj n I S t).hom
    ((sSetTopAdj.counit.app _).hom (hU _ z))
  rw [hU_nat]
  exact ConcreteCategory.congr_hom (sSetTopAdj.counit.naturality (fibProj n I S t)) (hU _ z)

/-- The product homeomorphism of the actual fibre, as a continuous map. -/
abbrev fibPairC : C(FibX n I S, ∀ r : Fin k, FibX 1 (singI (I := I) (s r).1) Finset.univ) :=
  (fibProdHomeo (I := I) S s : C(FibX n I S, ∀ r : Fin k, FibX 1 (singI (I := I) (s r).1) Finset.univ))

theorem weq_fibPairC : IsCubicalWeakEquivalence (fibPairC (I := I) S s) :=
  isCubicalWeakEquivalence_homeomorph (fibProdHomeo (I := I) S s)

theorem fibProdHomeo_bpt : fibProdHomeo (I := I) S s (bpt n I S) = fun r => bpt 1 (singI (I := I) (s r).1) Finset.univ :=
  funext fun r => fibProj_bpt S (s r).1

/-- **The realized fibre projections are jointly bijective on homotopy groups.** -/
theorem bijective_pi_fibPair (m : ℕ) :
    Function.Bijective (fun a : Additive (π_ (m + 2) (Fpt n I S).carrier (Fpt n I S).base) =>
      fun r => StrictLocalizationHomotopy.piMap (fibPr S (s r).1) m a) := by
  -- multiplicative form
  let A := HomotopyGroup.map (N := Fin (m + 2)) (fibCounit n I S) (fibCounit_base n I S)
  have hA : Function.Bijective A := bijective_pi_fibCounit n I S (m + 2)
  let D : ∀ r, π_ (m + 2) (Fpt 1 (singI (I := I) (s r).1) Finset.univ).carrier
      (Fpt 1 (singI (I := I) (s r).1) Finset.univ).base →
      π_ (m + 2) (FibX 1 (singI (I := I) (s r).1) Finset.univ) (bpt 1 (singI (I := I) (s r).1) Finset.univ) :=
    fun r => HomotopyGroup.map (N := Fin (m + 2)) (fibCounit 1 _ _) (fibCounit_base 1 _ _)
  have hD : Function.Bijective (Pi.map D) :=
    ⟨fun a b e => funext fun r => (bijective_pi_fibCounit 1 _ _ (m + 2)).1 (congrFun e r),
      fun b => ⟨fun r => ((bijective_pi_fibCounit 1 _ _ (m + 2)).2 (b r)).choose,
        funext fun r => ((bijective_pi_fibCounit 1 _ _ (m + 2)).2 (b r)).choose_spec⟩⟩
  have hH :=
    bijective_map_of_bijective_sffc01 (N := Fin (m + 2)) (fibPairC (I := I) S s) (fibProdHomeo_bpt (I := I) S s)
      ((weq_fibPairC (I := I) S s).2.2 (m + 2) (bpt n I S))
  let P := piHomotopyGroupEquiv (fun r => FibX 1 (singI (I := I) (s r).1) Finset.univ)
    (fun r => bpt 1 (singI (I := I) (s r).1) Finset.univ) (Fin (m + 2))
  have hP : ∀ x r, P (HomotopyGroup.map (fibPairC (I := I) S s) (fibProdHomeo_bpt (I := I) S s) x) r =
      HomotopyGroup.map (fibProj n I S (s r).1).hom (fibProj_bpt S (s r).1) x := by
    intro x r
    rw [piHomotopyGroupEquiv_apply, ← SimplyConnectedRComparison.map_eq_sffc01]
    exact (HomotopyGroup.map_comp_apply _ rfl _ _ x).trans (HomotopyGroup.map_congr rfl _ _ x)
  have hsq : ∀ a r, D r (HomotopyGroup.map (fibPr S (s r).1).toFun (fibPr S (s r).1).map_base a) =
      HomotopyGroup.map (fibProj n I S (s r).1).hom (fibProj_bpt S (s r).1) (A a) := by
    intro a r
    exact (HomotopyGroup.map_comp_apply _ _ _ _ a).trans ((HomotopyGroup.map_congr
      (fibCounit_fibProj S (s r).1) _ _ a).trans (HomotopyGroup.map_comp_apply _ _ _ _ a).symm)
  have hmul : Function.Bijective (fun a : π_ (m + 2) (Fpt n I S).carrier (Fpt n I S).base =>
      fun r => HomotopyGroup.map (fibPr S (s r).1).toFun (fibPr S (s r).1).map_base a) := by
    have e : Pi.map D ∘ (fun a : π_ (m + 2) (Fpt n I S).carrier (Fpt n I S).base =>
        fun r => HomotopyGroup.map (fibPr S (s r).1).toFun (fibPr S (s r).1).map_base a) =
        P ∘ HomotopyGroup.map (fibPairC (I := I) S s) (fibProdHomeo_bpt (I := I) S s) ∘ A := by
      funext a r
      exact (hsq a r).trans (hP (A a) r).symm
    have hR : Function.Bijective (P ∘ HomotopyGroup.map (fibPairC (I := I) S s)
        (fibProdHomeo_bpt (I := I) S s) ∘ A) := P.bijective.comp (hH.comp hA)
    rw [← e] at hR
    exact (Function.Bijective.of_comp_iff' hD _).1 hR
  refine ⟨fun a b hab => Additive.toMul.injective (hmul.1 (funext fun r =>
      Additive.ofMul.injective (congrFun hab r))), fun c => ?_⟩
  obtain ⟨a, ha⟩ := hmul.2 fun r => Additive.toMul (c r)
  exact ⟨Additive.ofMul a, funext fun r => (congrArg (fun z => Additive.ofMul (z r)) ha).trans (ofMul_toMul _)⟩

/-- **The localized finite product of the actual fibres**: `L_S F(I, S) → ∏_r L_S F(i_{s_r}, 1)`, the pairing of the
localized realized fibre projections, is a cubical weak equivalence (every rank, the empty product included). -/
theorem weq_lsFibPair (L : Submonoid ℤ) :
    IsCubicalWeakEquivalence (lsPair L (Fpt n I S) (fun r => Fpt 1 (singI (I := I) (s r).1) Finset.univ)
      (fun r => fibPr S (s r).1)).toFun := by
  have := sc_Fpt n I S
  have : ∀ r, SimplyConnectedSpace (Fpt 1 (singI (I := I) (s r).1) Finset.univ).carrier := fun r =>
    sc_Fpt 1 _ _
  exact weq_lsPair L _ _ _ (isClosedHEP_Fpt n I S) (hasPointedCWType_Fpt n I S)
    (fun r => isClosedHEP_Fpt 1 _ _) (fun r => hasPointedCWType_Fpt 1 _ _) (bijective_pi_fibPair S s)

end StableAdams.ArithmeticFractureSquare.RigidGLSphereBundle
