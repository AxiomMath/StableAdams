module

public import StableAdams.AlgebraicTopology.KTheory.Connective.Localization.GroupCompletion.DerivedZeroSpace
public import StableAdams.AlgebraicTopology.Spectra.Sequential.OmegaSpectrum.StableHomotopyGroup
public import StableAdams.AlgebraicTopology.FractureSquare.FracturePullback.KanReplacement
public import StableAdams.AlgebraicTopology.GammaSpace.Special.Multiplication
public import Mathlib.Tactic.TypeStar
public import StableAdams.AlgebraicTopology.KTheory.Connective.Localization.GroupCompletion.Grouplike
public import StableAdams.AlgebraicTopology.KTheory.Connective.Localization.GroupCompletion.StableEquivalence
public import StableAdams.AlgebraicTopology.FractureSquare.FracturePullback.Localization
public import StableAdams.AlgebraicTopology.Spectra.Sequential.StableHomotopyGroup.StableWeakEquivalence
public import StableAdams.AlgebraicTopology.GammaSpace.Grouplike.OmegaSpectrum
public import Std.Internal.Order.Automation
public import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The positive-degree stable groups of the actual `𝒫_p`-localized `ku` are `SP(p)`-local

For `E = kuLoc 𝒫_p` and the grouplike special `A = sLocV 𝒫_p`:

* generic: `isLocalMul_of_mulEquiv` (locality is a group invariant), **`bijective_ιSS`** (the
  summand inclusion of an explicit coproduct is bijective on `π_{n+1}`; `realizationSigmaHom`,
  `bijective_homotopyGroupMap_sigmaMk`);
* **`facV_base`**: the realized basepoint of `A(𝟏)` is the image, under `Σ facV`, of the unit vertex
  `ϑ(∗)` of `𝒫_p(fib sRank 0)`; **`levelMulEquiv`**: `π_{n+1}(|A(𝟏)|, ∗) ≃* π_{n+1}(𝒫_p(fib sRank 0), ϑ(∗))`
  (counit `counitMulEquiv`, `counit_vertex`);
* **`isLocal_level`**: every `π_{k+2}(|A(𝟏)|, ∗)` is `SP(p)`-local (`pU_endpoint_general` on the good
  rank-zero fibre, `hasGoodFib_sRank`);
* **`isLocal_nabla_sLocV_pos`**: for `q ≥ 1`, `π_q ∇A` is `SP(p)`-local (Ω-spectrum:
  `nabla_isOmegaSpectrum_of_grouplike`, `omegaStableIso`, `suspOneEquiv`; `π₁` vanishes by
  `subsingleton_nabla_sLocV_one`);
* **`isLocal_kuLoc_pos`**: for `q ≥ 1`, `π_q(kuLoc 𝒫_p)` is `SP(p)`-local (stable zigzag `kuLoc_zigzag_sLocV`,
  `kuLocPiEquiv`).
-/

open CategoryTheory Limits Opposite Simplicial StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.MonoidGamma StableAdams.GammaSpaceHomotopyTheory.Spectrum
  StableAdams.ConnectiveComplexKTheory.KGeom StableAdams.ConnectiveComplexKTheory.KGeom.Virtual.SInv StableAdams.ArithmeticFractureSquare.ModP StableAdams.GammaSpaceHomotopyTheory.RealizationPiZero
  StableAdams.AlgebraicPermutativeCategories.RankLocal.StableTools
open scoped Topology.Homotopy

noncomputable section

attribute [-instance] CategoryTheory.catToReflQuiver

namespace StableAdams.AlgebraicPermutativeCategories.RankLocal

/-! ### Generic transfer -/

theorem isLocalMul_of_mulEquiv {S : Submonoid ℤ} {G H : Type*} [CommGroup G] [CommGroup H] (e : G ≃* H)
    (h : StableAdams.ArithmeticFractureSquare.StrictLocalizationFiber.IsLocalMul S H) :
    StableAdams.ArithmeticFractureSquare.StrictLocalizationFiber.IsLocalMul S G := fun s hs => by
  have key : (fun g : G => g ^ s) = e.symm ∘ (fun g : H => g ^ s) ∘ e := by
    funext g
    simp [map_zpow]
  rw [key]
  exact e.symm.bijective.comp ((h s hs).comp e.bijective)

theorem isLocal_of_addEquiv {S : Submonoid ℤ} {G H : Type*} [AddCommGroup G] [AddCommGroup H] (e : G ≃+ H)
    (h : StableAdams.ArithmeticFractureSquare.LocalizationCalculus.IsLocal S H) : StableAdams.ArithmeticFractureSquare.LocalizationCalculus.IsLocal S G :=
  fun s hs => by
  have key : (fun g : G => s • g) = e.symm ∘ (fun g : H => s • g) ∘ e := by
    funext g
    simp [map_zsmul]
  rw [key]
  exact e.symm.bijective.comp ((h s hs).comp e.bijective)

theorem isLocal_of_subsingleton {S : Submonoid ℤ} (G : Type*) [AddCommGroup G] [Subsingleton G] :
    StableAdams.ArithmeticFractureSquare.LocalizationCalculus.IsLocal S G := fun _ _ =>
  ⟨fun _ _ _ => Subsingleton.elim _ _, fun b => ⟨b, Subsingleton.elim _ _⟩⟩

/-- The summand inclusion of the explicit coproduct. -/
abbrev ιSS {I : Type} (X : I → SSet.{0}) (i : I) : X i ⟶ TwoSidedGrothendieckInvariance.FixedObj.SigmaSS X :=
  (TwoSidedGrothendieckInvariance.FixedObj.sigmaCoconeSS X).ι.app ⟨i⟩

theorem bijective_ιSS {I : Type} (X : I → SSet.{0}) (i : I) (x : SSet.toTop.obj (X i)) (n : ℕ) :
    Function.Bijective (homotopyGroupMap (Fin (n + 1)) (SSet.toTop.map (ιSS X i)).hom x) := by
  open StableAdams.ArithmeticFractureSquare.SimplicialModel in
  let e : ∐ X ≅ TwoSidedGrothendieckInvariance.FixedObj.SigmaSS X := colimit.isoColimitCocone ⟨_, TwoSidedGrothendieckInvariance.FixedObj.sigmaCoconeSS_isColimit X⟩
  have hι : ιSS X i = Sigma.ι X i ≫ e.hom :=
    (colimit.isoColimitCocone_ι_hom (⟨_, TwoSidedGrothendieckInvariance.FixedObj.sigmaCoconeSS_isColimit X⟩ : ColimitCocone _) ⟨i⟩).symm
  have hc : (SSet.toTop.map (ιSS X i)).hom =
      (SSet.toTop.map e.hom).hom.comp ((realizationSigmaHom X).hom.comp
        (ContinuousMap.sigmaMk (X := fun j => SSet.toTop.obj (X j)) i)) := by
    ext y
    rw [hι, Functor.map_comp]
    change (SSet.toTop.map e.hom) ((SSet.toTop.map (Sigma.ι X i)) y) =
      (SSet.toTop.map e.hom) (realizationSigmaHom X ⟨i, y⟩)
    rw [realizationSigmaHom_apply]
  rw [hc]
  erw [homotopyGroupMap_comp, homotopyGroupMap_comp]
  exact ((isWeakHomotopyEquivalence_of_isIso (SSet.toTop.map e.hom)).2 n _).comp
    (((isWeakHomotopyEquivalence_of_isIso (realizationSigmaHom X)).2 n _).comp
      (by convert bijective_homotopyGroupMap_sigmaMk (T := fun j => SSet.toTop.obj (X j)) (Fin (n + 1)) i x))

variable (p : ℕ) [Fact p.Prime]

/-! ### The basepoint of level one -/

/-- The rank-zero fibre of `sGamma(𝟏)`. -/
abbrev K0 : SSet.{0} := fib sRank (FinPt.of 1) (zv _)

/-- Its basepoint vertex. -/
abbrev xb : (K0 : SSet.{0}) _⦋0⦌ := (ptIncl sRank (FinPt.of 1) (zv _) rfl).app _ PUnit.unit

/-- The unit vertex `ϑ(∗)` of `𝒫_p(fib sRank 0)`. -/
abbrev τ0 : ((pUFunctor p).obj K0) _⦋0⦌ := ((varthetaNat p).app K0).app _ xb

/-- The comparison `𝒫_p(fib sRank 0) ⟶ ∐_w 𝒫_p(fib sRank w) ⟶ ∐_w fib(locRankV) w ≅ sLocV(𝟏)`. -/
abbrev gBase : (pUFunctor p).obj K0 ⟶ PtSSet.toSSet.obj ((sLocV (pUFunctor p)).obj.obj (FinPt.of 1)) :=
  ιSS (fun w => (pUFunctor p).obj (fib sRank (FinPt.of 1) w)) (zv _) ≫ zz1 p ≫
    (fibSigmaIso (locRankV sRank (pUFunctor p)) (FinPt.of 1)).inv

theorem gBase_weak_bij (x : SSet.toTop.obj ((pUFunctor p).obj K0)) (n : ℕ) :
    Function.Bijective (homotopyGroupMap (Fin (n + 1)) (SSet.toTop.map (gBase p)).hom x) := by
  have hw : SSetW.IsWeakEquivalence (zz1 p ≫ (fibSigmaIso (locRankV sRank (pUFunctor p)) (FinPt.of 1)).inv) :=
    (zz1_weak p).comp (SSetW.isWeakEquivalence_of_isIso _)
  have hc : (SSet.toTop.map (gBase p)).hom =
      (SSet.toTop.map (zz1 p ≫ (fibSigmaIso (locRankV sRank (pUFunctor p)) (FinPt.of 1)).inv)).hom.comp
        (SSet.toTop.map (ιSS (fun w => (pUFunctor p).obj (fib sRank (FinPt.of 1) w)) (zv _))).hom := by
    rw [gBase, Functor.map_comp, TopCat.hom_comp]
  rw [hc, homotopyGroupMap_comp]
  exact (hw.2 n _).comp (bijective_ιSS (fun w => (pUFunctor p).obj (fib sRank (FinPt.of 1) w)) (zv _) x n)

theorem isPt_τ0 : IsPt sRank (pUFunctor p) (FinPt.of 1) (zv _) (τ0 p) := by
  refine ⟨rfl, ((varthetaNat p).app ptS).app (op ⦋0⦌) PUnit.unit, ?_⟩
  have h := congrArg (fun φ : ptS ⟶ (pUFunctor p).obj K0 => φ.app (op ⦋0⦌) PUnit.unit)
    ((varthetaNat p).naturality (ptIncl sRank (FinPt.of 1) (zv _) rfl))
  exact h.symm

/-- **The basepoint of level one is the image of the unit vertex.** -/
theorem facV_base : (gBase p).app _ (τ0 p) =
    (PtSSet.basepoint ((sLocV (pUFunctor p)).obj.obj (FinPt.of 1))).app _ StableTools.x0 := by
  change nrm sRank (pUFunctor p) (FinPt.of 1) (zv _) (τ0 p) = Option.none
  exact nrm_of_pt _ _ (isPt_τ0 p)

/-! ### Level one at the basepoint -/

theorem τ0_eq : (show (TopCat.toSSet.obj (PUp p K0)) _⦋0⦌ from τ0 p) =
    TopCat.toSSetObj₀Equiv.symm ((thetaPU p K0).hom (vPt K0 xb)) := by
  apply TopCat.toSSetObj₀Equiv.injective
  rw [Equiv.apply_symm_apply]
  rfl

/-- **`π_{n+1}(|sLocV(𝟏)|, ∗) ≃* π_{n+1}(𝒫_p(fib sRank 0), ϑ(∗))`.** -/
def levelMulEquiv (n : ℕ) :
    HomotopyGroup (Fin (n + 1)) (SSet.toTop.obj (PtSSet.toSSet.obj ((sLocV (pUFunctor p)).obj.obj (FinPt.of 1))))
      (PtSSet.realBase ((sLocV (pUFunctor p)).obj.obj (FinPt.of 1))) ≃*
    HomotopyGroup (Fin (n + 1)) (PUp p K0) ((thetaPU p K0).hom (vPt K0 xb)) :=
  let c1 := castMulEquiv (realBase_eq_vertex ((sLocV (pUFunctor p)).obj.obj (FinPt.of 1))) n
  let c2 := castMulEquiv (congrArg vertex (facV_base p)).symm n
  let c3 : HomotopyGroup (Fin (n + 1)) (SSet.toTop.obj ((pUFunctor p).obj K0)) (vertex (τ0 p)) ≃*
      HomotopyGroup (Fin (n + 1)) _ (vertex ((gBase p).app _ (τ0 p))) :=
    MulEquiv.ofBijective (basedHomotopyGroupHom (SSet.toTop.map (gBase p)).hom (vertex_naturality _ _).symm)
      (bijective_basedHomotopyGroupMap _ _ (gBase_weak_bij p _ n))
  let c4 := counitMulEquiv (PUp p K0) n (vertex (τ0 p))
  have hpt : (sSetTopAdj.counit.app (PUp p K0)).hom (vertex (τ0 p)) = (thetaPU p K0).hom (vPt K0 xb) := by
    have h := counit_vertex (PUp p K0) ((thetaPU p K0).hom (vPt K0 xb))
    rw [← τ0_eq] at h
    exact h
  c1.trans (c2.trans (c3.symm.trans (c4.trans (castMulEquiv hpt n))))

/-- **Every `π_{k+2}(|sLocV(𝟏)|, ∗)` is `SP(p)`-local.** -/
theorem isLocal_level (k : ℕ) : StableAdams.ArithmeticFractureSquare.LocalizationCalculus.IsLocal (StableAdams.ArithmeticFractureSquare.ArithmeticFracture.SP p)
    (Additive (HomotopyGroup (Fin (k + 2))
      (SSet.toTop.obj (PtSSet.toSSet.obj ((sLocV (pUFunctor p)).obj.obj (FinPt.of 1))))
      (PtSSet.realBase ((sLocV (pUFunctor p)).obj.obj (FinPt.of 1))))) := by
  obtain ⟨_, hsc, hH⟩ := hasGoodFib_sRank (FinPt.of 1) (zv _)
  have h := (pU_endpoint_general p K0 xb hH).2.2 k
  rw [← StableAdams.ArithmeticFractureSquare.StrictLocalizationFiber.isLocalMul_iff] at h ⊢
  exact isLocalMul_of_mulEquiv (levelMulEquiv p (k + 1)) h

/-! ### The stable groups of `∇ sLocV` -/

/-- `∇ sLocV 𝒫_p` is an `Ω`-spectrum. -/
theorem nabla_sLocV_omega : (nablaFunctor.obj (sLocV (pUFunctor p))).IsOmegaSpectrum :=
  GrouplikeOmegaSpectrum.nabla_isOmegaSpectrum_of_grouplike (isSpecial_sLocV_pU p) (sLocV_grouplike p)

theorem stableN0_add_two (n : ℕ) : stableN0 ((n : ℤ) + 2) + 0 = 0 := by unfold stableN0; omega

theorem stableS0_add_two (n : ℕ) : stableS0 ((n : ℤ) + 2) + 0 + 1 = n + 1 := by
  unfold stableS0 stableN0; omega

theorem stableN0_one : stableN0 (1 : ℤ) + 0 = 1 := by unfold stableN0; omega

theorem stableS0_one : stableS0 (1 : ℤ) + 0 + 1 = 1 := by unfold stableS0 stableN0; omega

/-- `π_{n+2}(∇ sLocV) ≃+ π_{n+2}(|sLocV(𝟏)|, ∗)`. -/
def nablaPiTwo (n : ℕ) : (nablaFunctor.obj (sLocV (pUFunctor p))).stableHomotopyGroup ((n : ℤ) + 2) ≃+
    Additive (HomotopyGroup (Fin (n + 2))
      (SSet.toTop.obj (PtSSet.toSSet.obj ((sLocV (pUFunctor p)).obj.obj (FinPt.of 1))))
      (PtSSet.realBase ((sLocV (pUFunctor p)).obj.obj (FinPt.of 1)))) :=
  let S := nablaFunctor.obj (sLocV (pUFunctor p))
  let q : ℤ := (n : ℤ) + 2
  let e0 : Additive (HomotopyGroup (Fin (stableS0 q + 0 + 1 + 1))
        (SSet.toTop.obj (PtSSet.toSSet.obj (S.E (stableN0 q + 0)))) (S.rb (stableN0 q + 0))) ≃+
      Additive (HomotopyGroup (Fin (n + 2)) (SSet.toTop.obj (PtSSet.toSSet.obj (S.E 0))) (S.rb 0)) :=
    MulEquiv.toAdditive ((piLevelCast S (stableS0 q + 0 + 1) (stableN0_add_two n)).trans
      (piDegCast (S.rb 0) (stableS0_add_two n)))
  ((omegaStableIso (nabla_sLocV_omega p) q).symm.addCommGroupIsoToAddEquiv.trans e0).trans
    (MulEquiv.toAdditive (realIsoMulEquiv (sLocV (pUFunctor p)).nablaZeroIso (n + 1)))

/-- `π₁(∇ sLocV) ≃+ π₁(|sLocV(𝟏)|, ∗)`. -/
def nablaPiOne : (nablaFunctor.obj (sLocV (pUFunctor p))).stableHomotopyGroup 1 ≃+
    Additive (HomotopyGroup (Fin 1)
      (SSet.toTop.obj (PtSSet.toSSet.obj ((sLocV (pUFunctor p)).obj.obj (FinPt.of 1))))
      (PtSSet.realBase ((sLocV (pUFunctor p)).obj.obj (FinPt.of 1)))) :=
  let S := nablaFunctor.obj (sLocV (pUFunctor p))
  let e0 : Additive (HomotopyGroup (Fin (stableS0 (1 : ℤ) + 0 + 1 + 1))
        (SSet.toTop.obj (PtSSet.toSSet.obj (S.E (stableN0 (1 : ℤ) + 0)))) (S.rb (stableN0 (1 : ℤ) + 0))) ≃+
      Additive (HomotopyGroup (Fin 2) (SSet.toTop.obj (PtSSet.toSSet.obj (S.E 1))) (S.rb 1)) :=
    MulEquiv.toAdditive ((piLevelCast S (stableS0 (1 : ℤ) + 0 + 1) stableN0_one).trans
      (piDegCast (S.rb 1) stableS0_one))
  ((omegaStableIso (nabla_sLocV_omega p) 1).symm.addCommGroupIsoToAddEquiv.trans e0).trans
    (MulEquiv.toAdditive ((suspOneEquiv (nabla_sLocV_omega p)).symm.trans
      (realIsoMulEquiv (sLocV (pUFunctor p)).nablaZeroIso 0)))

theorem subsingleton_nabla_sLocV_one :
    Subsingleton ((nablaFunctor.obj (sLocV (pUFunctor p))).stableHomotopyGroup 1) := by
  have := piOneTriv_sLocV_one p (PtSSet.realBase ((sLocV (pUFunctor p)).obj.obj (FinPt.of 1)))
  exact (nablaPiOne p).toEquiv.subsingleton

/-- **For `q ≥ 1`, `π_q(∇ sLocV 𝒫_p)` is `SP(p)`-local.** -/
theorem isLocal_nabla_sLocV_pos (q : ℤ) (hq : 1 ≤ q) :
    StableAdams.ArithmeticFractureSquare.LocalizationCalculus.IsLocal (StableAdams.ArithmeticFractureSquare.ArithmeticFracture.SP p)
      ((nablaFunctor.obj (sLocV (pUFunctor p))).stableHomotopyGroup q) := by
  obtain rfl | ⟨n, rfl⟩ : q = 1 ∨ ∃ n : ℕ, q = (n : ℤ) + 2 :=
    (eq_or_lt_of_le hq).imp Eq.symm fun h => ⟨(q - 2).toNat, by omega⟩
  · have := subsingleton_nabla_sLocV_one p
    exact isLocal_of_subsingleton _
  · exact isLocal_of_addEquiv (nablaPiTwo p n) (isLocal_level p n)

/-! ### Transfer to the actual `E = kuLoc 𝒫_p` -/

/-- The stable groups of `E` and `∇ sLocV` along the zigzag `E ⟵ ∇ kLocV ⟶ ∇ sLocV`. -/
def kuLocPiEquiv (q : ℤ) : (kuLoc (pUFunctor p)).stableHomotopyGroup q ≃+
    (nablaFunctor.obj (sLocV (pUFunctor p))).stableHomotopyGroup q :=
  (AddEquiv.ofBijective (stableHomotopyGroupMap (GammaSpace.nablaMap (kLocVToK (pUFunctor p))) q).hom
      ((RelativeCategoryHammocks.isStableWeakEquivalence_iff_bijective _).1 (kuLoc_zigzag_sLocV p).1 q)).symm.trans
    (AddEquiv.ofBijective (stableHomotopyGroupMap (GammaSpace.nablaMap (kLocVToS (pUFunctor p))) q).hom
      ((RelativeCategoryHammocks.isStableWeakEquivalence_iff_bijective _).1 (kuLoc_zigzag_sLocV p).2.1 q))

/-- **For `q ≥ 1`, `π_q(kuLoc 𝒫_p)` is `SP(p)`-local.** -/
theorem isLocal_kuLoc_pos (q : ℤ) (hq : 1 ≤ q) :
    StableAdams.ArithmeticFractureSquare.LocalizationCalculus.IsLocal (StableAdams.ArithmeticFractureSquare.ArithmeticFracture.SP p)
      ((kuLoc (pUFunctor p)).stableHomotopyGroup q) :=
  isLocal_of_addEquiv (kuLocPiEquiv p q) (isLocal_nabla_sLocV_pos p q hq)

end StableAdams.AlgebraicPermutativeCategories.RankLocal
