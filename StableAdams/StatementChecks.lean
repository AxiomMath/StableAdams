module

public import StableAdams.AlgebraicTopology.AdamsConjecture.ComponentRank.ConnectiveK
public import StableAdams.AlgebraicTopology.Spectra.Sequential.UniverseLift.StableHomotopyGroup
public import StableAdams.AlgebraicTopology.KTheory.Connective.Localization.Homology.StableGroupsLocal
public import StableAdams.AlgebraicTopology.KTheory.Connective.Localization.GroupCompletion.RankFiberFiniteType
public import StableAdams.AlgebraicTopology.FractureSquare.FracturePullback.Localization
public import StableAdams.AlgebraicTopology.KTheory.Connective.HomotopyGroup.CoefficientGroups
public import StableAdams.AlgebraicTopology.KTheory.Connective.HomotopyGroup.TelescopeComparison
public import StableAdams.AlgebraicTopology.AdamsConjecture.MainTheorem
public import StableAdams.AlgebraicTopology.Picard.Even.PiZero
public import StableAdams.AlgebraicTopology.AdamsConjecture.ComponentRank.ZeroSpaceComponents
public import StableAdams.AlgebraicTopology.Picard.Even.UnitCoordinate.StableFundamentalGroup
public import StableAdams.AlgebraicTopology.Picard.Even.UnitCoordinate.UnitEndomorphism
public import StableAdams.AlgebraicTopology.AdamsConjecture.AdamsOperation.StableHomotopyGroup.Conjugation

@[expose] public section

/-!
# Checks on the statement of the `p`-local stable Adams conjecture

These theorems are not part of the statement. They check, in terms of stable homotopy groups, that the
objects named in `Challenge/StableAdamsChallenge.lean` are not degenerate:

* the source `ku_(p)` has the homotopy groups of the paper's `ku_(p)`: `ℤ` in degree `0`, `ℤ_(p)` in
  each positive even degree, and `0` otherwise;
* the target `pic^ev S_(p)` is connective with `π₀ ≅ ℤ`; the coordinate on `π₁` used in the statement
  is a bijection onto `ℤ_(p)^×`; the homotopy category in which the Picard spectrum is formed has
  `End(𝟙) ≅ ℤ_(p)`;
* `q ≠ 1` in `ℤ_(p)^×`, `J_q` is nonzero on the generator of `π₁`, and `ψ^q` is not the identity.

They do not determine the maps `J`, `J_q` and `ψ^q`, whose meaning rests on their constructions.
-/

open CategoryTheory StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.Spectrum
open StableAdams.ArithmeticFractureSquare.SpectrumUniverseLift StableAdams.PLocalStableAdamsConjecture
open StableAdams.AlgebraicPermutativeCategories.RankLocal StableAdams.AlgebraicPermutativeCategories.RankLocal.StableTools
open StableAdams.EtaleHomotopyType.RigidNerveEtaleComparison StableAdams.ArithmeticFractureSquare.ModP
open StableAdams.ArithmeticFractureSquare.ClassicalAdams.RankOneFractureMappingTorus
open StableAdams.ConnectiveComplexKTheory.KGeom StableAdams.ConnectiveComplexKTheory.KGeom.Virtual.SInv
open StableAdams.ArithmeticFractureSquare.ClassicalAdams.Stable StableAdams.GammaSpaceHomotopyTheory.RealizationPiZero
open TensorProduct
open MonoidalCategory

noncomputable section

namespace StableAdams.PLocalStableAdamsConjecture

/-! ### The source `ku_(p)` -/
private def stableHomotopyGroupEquivOfHoIso {A B : Spectrum.{1}} (e : Ho.obj A ≅ Ho.obj B) (q : ℤ) :
    A.stableHomotopyGroup q ≃+ B.stableHomotopyGroup q :=
  (((stableGroupHoFac q).app A).symm ≪≫ (stableGroupHo q).mapIso e ≪≫
    (stableGroupHoFac q).app B).addCommGroupIsoToAddEquiv

variable (p : ℕ) [Fact p.Prime]

private def kuLocHoIso : Ho.obj (spectrumUL.obj (kuLoc (pUFunctor.{0} p))) ≅ Ho.obj (kuLocalRankPullback p : Spectrum.{1}) :=
  (localizedRowToKuLift p analyticBaseVertex).symm ≪≫ localizedRowRankPullbackIso p analyticBaseVertex

private def kuLocalRankPullbackPiEquiv (q : ℤ) : (kuLocalRankPullback p : Spectrum.{1}).stableHomotopyGroup q ≃+
    (kuLoc (pUFunctor.{0} p)).stableHomotopyGroup q :=
  (stableHomotopyGroupEquivOfHoIso (kuLocHoIso p) q).symm.trans
    ((spectrumULStableIso (kuLoc (pUFunctor.{0} p)) q).addCommGroupIsoToAddEquiv.trans AddEquiv.ulift)

private def kuLocPiLevelEquiv (n : ℕ) : (kuLoc (pUFunctor.{0} p)).stableHomotopyGroup ((n : ℤ) + 2) ≃+
    Additive (HomotopyGroup (Fin (n + 2)) (PUp p K0) ((thetaPU p K0).hom (vPt K0 xb))) :=
  (kuLocPiEquiv p _).trans ((nablaPiTwo p n).trans (MulEquiv.toAdditive (levelMulEquiv p (n + 1))))

private theorem kuLocPi_tensor (n : ℕ) : Nonempty (Additive (HomotopyGroup (Fin (n + 2)) (SSet.toTop.obj K0) (vPt K0 xb)) ⊗[ℤ]
    StableAdams.ArithmeticFractureSquare.PLocal.R p ≃+
    Additive (HomotopyGroup (Fin (n + 2)) (PUp p K0) ((thetaPU p K0).hom (vPt K0 xb)))) := by
  obtain ⟨_, hsc, hH⟩ := hasGoodFib_sRank (FinPt.of 1) (zv _)
  obtain ⟨ψ, -⟩ := (pU_endpoint_general p K0 xb hH).1 n
  exact ⟨ψ⟩

private abbrev rankOneFiberInclusion : K0 ⟶ PtSSet.toSSet.obj (sGamma.obj.obj (FinPt.of 1)) :=
  ιSS (fib sRank (FinPt.of 1)) (zv _) ≫ (fibSigmaIso sRank (FinPt.of 1)).inv

theorem rankOneFiberInclusion_base : (SSet.toTop.map rankOneFiberInclusion).hom (vPt K0 xb) = PtSSet.realBase (sGamma.obj.obj (FinPt.of 1)) := by
  rw [vPt_natural, StableTools.realBase_eq_vertex]
  rfl

private def rankOneFiberPiEquiv (n : ℕ) : HomotopyGroup (Fin (n + 2)) (SSet.toTop.obj K0) (vPt K0 xb) ≃*
    HomotopyGroup (Fin (n + 2)) (SSet.toTop.obj (PtSSet.toSSet.obj (sGamma.obj.obj (FinPt.of 1))))
      (PtSSet.realBase (sGamma.obj.obj (FinPt.of 1))) :=
  MulEquiv.ofBijective (basedHomotopyGroupHom (SSet.toTop.map rankOneFiberInclusion).hom rankOneFiberInclusion_base)
    (bijective_basedHomotopyGroupMap _ _ (by
      have hc : (SSet.toTop.map rankOneFiberInclusion).hom = (SSet.toTop.map (fibSigmaIso sRank (FinPt.of 1)).inv).hom.comp
          (SSet.toTop.map (ιSS (fib sRank (FinPt.of 1)) (zv _))).hom := by
        rw [rankOneFiberInclusion, Functor.map_comp, TopCat.hom_comp]
      rw [hc, homotopyGroupMap_comp]
      exact ((StableAdams.ArithmeticFractureSquare.SimplicialModel.isWeakHomotopyEquivalence_of_isIso (SSet.toTop.map (fibSigmaIso sRank (FinPt.of 1)).inv)).2 (n + 1) _).comp
        (bijective_ιSS _ _ _ (n + 1))))

private def kuGeomPiEquiv (n : ℕ) : kuGeom.stableHomotopyGroup ((n : ℤ) + 2) ≃+
    Additive (HomotopyGroup (Fin (n + 2)) (SSet.toTop.obj K0) (vPt K0 xb)) :=
  (kuPiLevelEquiv n).trans (MulEquiv.toAdditive ((StableTools.realIsoMulEquiv sGamma.nablaZeroIso (n + 1)).trans (rankOneFiberPiEquiv n).symm))

/-- `π_{2k+2}(ku_(p)) ≅ ℤ_(p)`. -/
theorem kuLocalRankPullback_stableHomotopyGroup_even (k : ℕ) : Nonempty ((kuLocalRankPullback p : Spectrum.{1}).stableHomotopyGroup (((2 * k : ℕ) : ℤ) + 2) ≃+
    StableAdams.ArithmeticFractureSquare.PLocal.R p) := by
  obtain ⟨ψ⟩ := kuLocPi_tensor p (2 * k)
  let e1 := (kuLocalRankPullbackPiEquiv p _).trans ((kuLocPiLevelEquiv p (2 * k)).trans ψ.symm)
  let e2 : Additive (HomotopyGroup (Fin (2 * k + 2)) (SSet.toTop.obj K0) (vPt K0 xb)) ≃+ ℤ :=
    (kuGeomPiEquiv (2 * k)).symm.trans (kuPiEvenInt k)
  exact ⟨e1.trans ((e2.toIntLinearEquiv.rTensor _).toAddEquiv.trans
    (TensorProduct.lid ℤ (StableAdams.ArithmeticFractureSquare.PLocal.R p)).toAddEquiv)⟩

/-- `π_{2k+3}(ku_(p)) = 0`. -/
theorem kuLocalRankPullback_stableHomotopyGroup_odd (k : ℕ) : Subsingleton ((kuLocalRankPullback p : Spectrum.{1}).stableHomotopyGroup (((2 * k + 1 : ℕ) : ℤ) + 2)) := by
  obtain ⟨ψ⟩ := kuLocPi_tensor p (2 * k + 1)
  let e1 := (kuLocalRankPullbackPiEquiv p _).trans ((kuLocPiLevelEquiv p (2 * k + 1)).trans ψ.symm)
  have hsub : Subsingleton (Additive (HomotopyGroup (Fin (2 * k + 1 + 2)) (SSet.toTop.obj K0) (vPt K0 xb))) :=
    ⟨fun a b => (kuGeomPiEquiv (2 * k + 1)).symm.injective
      ((kuPi_odd_eq_zero k _).trans (kuPi_odd_eq_zero k _).symm)⟩
  have : Subsingleton (Additive (HomotopyGroup (Fin (2 * k + 1 + 2)) (SSet.toTop.obj K0) (vPt K0 xb)) ⊗[ℤ]
      StableAdams.ArithmeticFractureSquare.PLocal.R p) := by
    refine ⟨fun a b => ?_⟩
    have h0 : ∀ z : Additive (HomotopyGroup (Fin (2 * k + 1 + 2)) (SSet.toTop.obj K0) (vPt K0 xb)) ⊗[ℤ]
        StableAdams.ArithmeticFractureSquare.PLocal.R p, z = 0 := fun z => by
      induction z using TensorProduct.inductionOn with
      | tmul x y => rw [Subsingleton.elim x 0, TensorProduct.zero_tmul]
      | add x y hx hy => rw [hx, hy, add_zero]
    rw [h0 a, h0 b]
  exact e1.toEquiv.subsingleton

/-- `π₁(ku_(p)) = 0`. -/
theorem kuLocalRankPullback_stableHomotopyGroup_one : Subsingleton ((kuLocalRankPullback p : Spectrum.{1}).stableHomotopyGroup 1) := by
  have := subsingleton_nabla_sLocV_one p
  exact ((kuLocalRankPullbackPiEquiv p 1).trans (kuLocPiEquiv p 1)).toEquiv.subsingleton

/-- `ku_(p)` is connective. -/
theorem kuLocalRankPullback_stableHomotopyGroup_neg (q : ℤ) (hq : q < 0) : Subsingleton ((kuLocalRankPullback p : Spectrum.{1}).stableHomotopyGroup q) := by
  have h := isZero_stableHomotopyGroup_kuLoc (pUFunctor.{0} p) q hq
  have : Subsingleton ((kuLoc (pUFunctor.{0} p)).stableHomotopyGroup q) :=
    (AddCommGrpCat.isZero_iff_subsingleton).1 h
  exact (kuLocalRankPullbackPiEquiv p q).toEquiv.subsingleton

/-- `π₀(ku_(p)) ≅ ℤ`. -/
theorem kuLocalRankPullback_stableHomotopyGroup_zero : Nonempty ((kuLocalRankPullback p : Spectrum.{1}).stableHomotopyGroup 0 ≃+ ℤ) :=
  ⟨placKuIntegralRankEquiv p⟩

/-! ### The target `pic^ev S_(p)` -/

variable (p : ℕ) [Fact p.Prime]

/-- `pic^ev S_(p)` is connective. -/
theorem evenPicardSpectrum_stableHomotopyGroup_neg (d : ℤ) (hd : d < 0) :
    Subsingleton ((evenPicardSpectrum p).stableHomotopyGroup d) :=
  (AddCommGrpCat.isZero_iff_subsingleton).1 (StableAdams.EvenPicardSpectrum.evenPicard_connective p d hd)

/-- `π₀(pic^ev S_(p)) ≅ ℤ`. -/
theorem evenPicardSpectrum_stableHomotopyGroup_zero :
    Nonempty ((evenPicardSpectrum p).stableHomotopyGroup 0 ≃+ ℤ) :=
  ⟨evenStableIntegerRank_addEquiv p⟩

/-- The coordinate on `π₁(pic^ev S_(p))` used in the statement is a bijection onto `ℤ_(p)^×`. -/
theorem picardPiOneUnitCoordinate_bijective :
    Function.Bijective (fun x : (evenPicardSpectrum p).stableHomotopyGroup 1 =>
      picardPiOneUnitCoordinate (unit_mayUnitVertex p) (stableHomotopyGroupMap (evenPicardToPicard p) 1 x)) := by
  have h : (fun x : (evenPicardSpectrum p).stableHomotopyGroup 1 =>
      picardPiOneUnitCoordinate (unit_mayUnitVertex p) (stableHomotopyGroupMap (evenPicardToPicard p) 1 x)) =
      Additive.toMul ∘ placEvenStableQCoordEquiv p := by
    funext x; exact (placEvenStableQCoordEquiv_apply p x).symm
  rw [h]
  exact Additive.toMul.bijective.comp (placEvenStableQCoordEquiv p).bijective

/-- The homotopy category in which the Picard spectrum is formed is `p`-local: the endomorphisms of
its unit form `ℤ_(p)`. -/
theorem unitEnd_pLocal :
    Nonempty (End (𝟙_ (StableAdams.PLocalPicardGroup.InvertibleSpectra.HP p)) ≃* StableAdams.ArithmeticFractureSquare.PLocal.R p) :=
  ⟨StableAdams.LocalSphereUnitEndomorphism.unitEndMulEquiv p⟩

/-! ### The maps -/

variable (p q : ℕ) [Fact p.Prime] [Fact q.Prime] (hpq : p ≠ q)

theorem primeLocalUnit_ne_one : primeLocalUnit p q hpq ≠ 1 := by
  intro h
  have h2 := congrArg (fun u : (StableAdams.ArithmeticFractureSquare.PLocal.R p)ˣ =>
    (u : StableAdams.ArithmeticFractureSquare.PLocal.R p)) h
  simp only [primeLocalUnit_coe, Units.val_one] at h2
  have hinj : Function.Injective (algebraMap ℤ (StableAdams.ArithmeticFractureSquare.PLocal.R p)) :=
    IsLocalization.injective (M := (Ideal.span {(p : ℤ)}).primeCompl) _
      (Ideal.primeCompl_le_nonZeroDivisors _)
  have h3 : algebraMap ℤ (StableAdams.ArithmeticFractureSquare.PLocal.R p) (q : ℤ) =
      algebraMap ℤ (StableAdams.ArithmeticFractureSquare.PLocal.R p) 1 := by
    simpa using h2
  have := hinj h3
  have hq := (Fact.out : q.Prime).one_lt
  omega

/-- The coordinate of the statement sends `0` to `1`. -/
theorem picardPiOneUnitCoordinate_zero :
    picardPiOneUnitCoordinate (unit_mayUnitVertex p) 0 = 1 := by
  unfold picardPiOneUnitCoordinate; simp only [map_zero, toMul_zero, map_one]

/-- `J_q` is nonzero on the generator of `π₁`. -/
theorem homotopyOrbitJ_generator_ne_zero :
    stableHomotopyGroupHoMap 1 (homotopyOrbitJ p q hpq) (homotopyOrbitPiOneGenerator p q hpq) ≠ 0 := by
  intro h
  have h4 := (stableAdamsConjecture p q hpq).2.2.2.1
  rw [h, map_zero, picardPiOneUnitCoordinate_zero] at h4
  exact primeLocalUnit_ne_one p q hpq h4.symm

include hpq in
/-- `ψ^q` is not the identity of `ku_(p)` in the stable homotopy category. -/
theorem adamsOperation_ne_id (e) (he : IsZeroSectionZigzag _ _ e) :
    hoConjugate (fractureAdamsOperation p q) (fractureToKuIso p q e) ≠ 𝟙 _ := by
  intro h
  have h8 := (stableAdamsConjecture p q hpq).2.2.2.2.2.2.2 e he 1
  obtain ⟨φ⟩ := kuLocalRankPullback_stableHomotopyGroup_even p 0
  have hD : (2 * ((1 : ℕ) : ℤ)) = ((2 * 0 : ℕ) : ℤ) + 2 := by norm_num
  rw [hD] at h8
  rw [h] at h8
  erw [stableHomotopyGroupHoMap_id] at h8
  have hx := h8 (φ.symm 1)
  simp only [CategoryTheory.id_apply, pow_one] at hx
  have h1 := congrArg φ hx
  rw [map_nsmul, AddEquiv.apply_symm_apply, nsmul_one] at h1
  apply primeLocalUnit_ne_one p q hpq
  apply Units.ext
  rw [primeLocalUnit_coe]
  simp only [Units.val_one]
  simpa using h1.symm


end StableAdams.PLocalStableAdamsConjecture
