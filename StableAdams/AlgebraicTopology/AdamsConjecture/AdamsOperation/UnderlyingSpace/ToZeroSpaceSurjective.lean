module

public import StableAdams.AlgebraicTopology.AdamsConjecture.AdamsOperation.UnderlyingSpace.ToZeroSpaceInvariance
import all StableAdams.AlgebraicTopology.KTheory.Connective.ZeroSpace.IntegerTimesBU
public import StableAdams.AlgebraicTopology.KTheory.Connective.Localization.RankFiber
public import StableAdams.AlgebraicTopology.AdamsConjecture.StableJHomomorphism.OrbitComparison
public import StableAdams.AlgebraicTopology.AdamsConjecture.AdamsOperation.UnderlyingSpace.ToZeroSpace
import Batteries.Tactic.OpenPrivate
import StableAdams.AlgebraicTopology.KTheory.Connective.Localization.RankFiberUniverseZero
import StableAdams.AlgebraicTopology.KTheory.Connective.Localization.Homology.StableGroupsLocal
import StableAdams.AlgebraicTopology.KTheory.Connective.Localization.GroupCompletion.StableEquivalence
import StableAdams.AlgebraicTopology.Spectra.Sequential.UniverseLift.StableHomotopyGroup
import StableAdams.AlgebraicTopology.Spectra.Sequential.OmegaSpectrum.Replacement.DetectsStableEquivalence
import StableAdams.AlgebraicTopology.ModelCategory.BousfieldFriedlander.Stable.TensorInvariance
import StableAdams.Topology.Grassmannian.InfiniteFrameContractible
import StableAdams.AlgebraicTopology.AdamsConjecture.FractureSquare.LocalizationZigzag.ZeroSectionSpectrumIso
import StableAdams.AlgebraicTopology.KTheory.Connective.ZeroSpace.PositiveFramedStage

@[expose] public section

open CategoryTheory Simplicial Opposite StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.SegalSpectrification StableAdams.GammaSpaceHomotopyTheory.MonoidGamma
open StableAdams.AlgebraicPermutativeCategories.RankLocal StableAdams.ConnectiveComplexKTheory.KGeom StableAdams.ConnectiveComplexKTheory.KGeom.Virtual.SInv
open StableAdams.ArithmeticFractureSquare.ModP StableAdams.ArithmeticFractureSquare.Coherent StableAdams.ArithmeticFractureSquare.SpectrumUniverseLift
open StableAdams.ArithmeticFractureSquare.RigidReedyU StableAdams.ArithmeticFractureSquare.RigidReedyU.Constr StableAdams.ConnectiveComplexKTheory.GammaSpaceRigidSections StableAdams.ArithmeticFractureSquare.Serre
open StableAdams.ArithmeticFractureSquare.ClassicalAdams.RankOneFractureMappingTorus
open StableAdams.SectionedFibrationClassification StableAdams.SectionedFibrationClassification.ContArrowCat StableAdams.EtaleHomotopyType.RigidNerveEtaleComparison
open StableAdams.ArithmeticFractureSquare.ModP.Et StableAdams.ArithmeticFractureSquare.PointNerve StableAdams.SectionedFibrationClassification.CBar
open private virtualCmp_weak from StableAdams.AlgebraicTopology.KTheory.Connective.ZeroSpace.IntegerTimesBU

noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace StableAdams.PLocalStableAdamsConjecture

universe u

private abbrev L (p : ℕ) [Fact p.Prime] := pUFunctor.{0} p
private abbrev X := FinPt.of 1
private abbrev U := SSet.uliftFunctor.{1, 0}
private abbrev vn (m : ℕ) := StableAdams.AlgebraicPermutativeCategories.RankLocal.vecOne m
private abbrev castRank := Nat.castAddMonoidHom ℤ
private abbrev vi (m : ℕ) := vecMap castRank X (vn m)

private def fibForget {M : Type} [AddCommMonoid M] {A : GammaSpace.{0}}
    (r : A ⟶ gammaSpace M) (v : Vec M X) : fib r X v ⟶ PtSSet.toSSet.obj (A.obj.obj X) where
  app _ := ↾fun x => x.val
  naturality _ _ _ := rfl

private abbrev R {K T : SSet.{u}} (f : K ⟶ T) := (SSet.toTop.map f).hom
private abbrev surj {K T : SSet.{u}} (f : K ⟶ T) (k : ℕ) :=
  ∀ a, Function.Surjective (homotopyGroupMap (Fin (k + 1)) (R f) a)

private theorem R_comp {K T Z : SSet.{u}} (f : K ⟶ T) (g : T ⟶ Z) :
    R (f ≫ g) = (R g).comp (R f) :=
  congrArg (fun t => t.hom) (SSet.toTop.map_comp f g)

private theorem surj_comp {K T Z : SSet.{u}} (f : K ⟶ T) (g : T ⟶ Z) (k : ℕ)
    (hf : surj f k) (hg : surj g k) : surj (f ≫ g) k := by
  intro a
  have hb := (hg (R f a)).comp (hf a)
  rw [← StableAdams.GammaSpaceHomotopyTheory.homotopyGroupMap_comp] at hb
  exact (congrArg (fun t => Function.Surjective (homotopyGroupMap (Fin (k + 1)) t a))
    (R_comp f g)).mpr hb

private theorem surj_of_postcomp {K T Z : SSet.{u}} (f : K ⟶ T) (g : T ⟶ Z) (k : ℕ)
    (hg : SSetW.IsWeakEquivalence g) (h : surj (f ≫ g) k) : surj f k := by
  intro a b
  have ht := (congrArg (fun t => Function.Surjective (homotopyGroupMap (Fin (k + 1)) t a))
    (R_comp f g)).mp (h a)
  rw [StableAdams.GammaSpaceHomotopyTheory.homotopyGroupMap_comp] at ht
  obtain ⟨c, hc⟩ := ht (homotopyGroupMap (Fin (k + 1)) (R g) (R f a) b)
  exact ⟨c, (hg.2 k (R f a)).injective hc⟩

private theorem surj_of_precomp_weak {K T Z : SSet.{u}} (f : K ⟶ T) (g : T ⟶ Z) (k : ℕ)
    (hf : SSetW.IsWeakEquivalence f) (h : surj (f ≫ g) k) : surj g k := by
  intro b
  obtain ⟨z, hz⟩ := hf.1.surjective (ZerothHomotopy.mk b)
  obtain ⟨a, rfl⟩ := Quotient.exists_rep z
  have hpath : Joined (R f a) b := Quotient.exact hz
  apply placHomotopyGroupMap_surjective_of_path (R g) (k + 1) hpath.somePath
  have ht := (congrArg (fun t => Function.Surjective (homotopyGroupMap (Fin (k + 1)) t a))
    (R_comp f g)).mp (h a)
  rw [StableAdams.GammaSpaceHomotopyTheory.homotopyGroupMap_comp] at ht
  exact Function.Surjective.of_comp ht

private theorem surj_fibForget {M : Type} [AddCommMonoid M] {A : GammaSpace.{0}}
    (r : A ⟶ gammaSpace M) (v : Vec M X) (k : ℕ) : surj (fibForget r v) k := by
  have h : fibForget r v = ιSS (fib r X) v ≫ (fibSigmaIso r X).inv := rfl
  rw [h]
  exact surj_comp _ _ k (fun b => (bijective_ιSS (fib r X) v b k).surjective)
    (fun b => ((SSetW.isWeakEquivalence_of_isIso (fibSigmaIso r X).inv).2 k b).surjective)

private theorem surj_ulift {K T : SSet.{0}} (f : K ⟶ T) (k : ℕ) (hf : surj f k) :
    surj (U.map f) k := by
  open MixedVarianceBarComparison.ULiftReal in
  let a := realULiftHomeo.{1, 0} K
  open MixedVarianceBarComparison.ULiftReal in
  let b := realULiftHomeo.{1, 0} T
  have h : (b : C(_, _)).comp (R (U.map f)) = (R f).comp (a : C(_, _)) := by
    ext x
    have ht := congrArg (fun t => (t x).down) (MixedVarianceBarComparison.ULiftReal.realULiftIso_naturality.{1, 0} f)
    exact ht
  exact (placSurjOnPi_iff_of_weak_square _ _ _ _
    (IsWeakHomotopyEquivalence.of_homeomorph a) (IsWeakHomotopyEquivalence.of_homeomorph b) h k).mpr hf

private abbrev KGraded (p : ℕ) [Fact p.Prime] :=
  ofOverNat (Over.mk (locRankV rankHom (L p)))

private abbrev BLGraded (p : ℕ) [Fact p.Prime] :=
  ofOverNat (Over.mk (bRank (L p)))

private abbrev KLifted (p : ℕ) [Fact p.Prime] := ggUL (KGraded p)

private def kToB (p : ℕ) [Fact p.Prime] : GradedHom (KGraded p) (BLGraded p) where
  f := kLocVToK (L p) ≫ klToBl (L p)
  grade_f n K x := by
    have h : (kLocVToK (L p) ≫ klToBl (L p)) ≫ bRank (L p) = locRankV rankHom (L p) := by
      rw [Category.assoc, klToBl_rank, kLocVToK_rank]
    exact congrArg (fun f : kLocV (L p) ⟶ natGammaSpace =>
      ((f.hom.app (FinPt.of n)).app K).toFun x) h

private theorem kToB_weak (p : ℕ) [Fact p.Prime] : GammaSpace.IsLevelWeakEquivalence (ghUL (kToB p)).f.hom := by
  intro n
  change SSetW.IsWeakEquivalence (U.map (PtSSet.toSSet.map ((kToB p).f.hom.app n)))
  apply MixedVarianceBarComparison.ULiftReal.isWeakEquivalence_ulift
  change SSetW.IsWeakEquivalence (PtSSet.toSSet.map
    ((kLocVToK (L p) ≫ klToBl (L p)).hom.app n))
  rw [ObjectProperty.FullSubcategory.comp_hom, NatTrans.comp_app, Functor.map_comp]
  exact (kLocVToK_isLevelWeak_pU p n).comp (klToBl_levelWeak_pU p n)

private abbrev kToVirtual (p : ℕ) [Fact p.Prime] := gammaULMap (kLocVToS (L p))

private theorem kToVirtual_qWeak (p : ℕ) [Fact p.Prime] :
    SSetW.IsWeakEquivalence (PtSSet.toSSet.map
      ((Spectrum.qFunctor.map (GammaSpace.nablaMap (kToVirtual p))).f 0)) := by
  have hn := nablaULIso_natural (kLocVToS (L p))
  have hw := spectrumUL_stableWeak _ (nabla_kLocVToS_stable p)
  have hc : RelativeCategoryHammocks.stableWeakEquivalences ((nablaULIso (kLocV (L p))).hom ≫
      GammaSpace.nablaMap (kToVirtual p)) := by
    exact hn ▸ hw.comp (StablePushoutMayerVietoris.isStableWeak_of_isIso _)
  have hi : RelativeCategoryHammocks.stableWeakEquivalences (nablaULIso (kLocV (L p))).hom :=
    StablePushoutMayerVietoris.isStableWeak_of_isIso _
  have hstab := RelativeCategoryHammocks.stableWeakEquivalences.of_precomp _ _ hi hc
  exact ((TwoSidedGrothendieckInvariance.isStableWeak_iff_isLevelWeak_qMap _).1 hstab) 0

private abbrev toVirtFib (m : ℕ) :=
  fibHomOver castRank unitΓ sRank_unit_triangle X (vn m)

private theorem localVirtualFibre_surj (p : ℕ) [Fact p.Prime] (m k : ℕ)
    (hk : k + 2 ≤ 2 * m) : surj ((L p).map (toVirtFib m)) (k + 1) := by
  let K := fib rankHom X (vn m)
  obtain ⟨x⟩ : Nonempty ((frameAction m).actionCat.singNerve _⦋0⦌) := by
    exact ⟨singBase (frameAction m).actionCat (stgF m m (oneFrame m)) _⟩
  let a := R ((L p).map (placFrameAtKGeomFibre m))
    (R ((varthetaNat p).app _) (vPt _ x))
  have ha : Function.Surjective (homotopyGroupMap (Fin (k + 2)) (R ((L p).map (toVirtFib m))) a) :=
    placLocalizedVirtualUnit_pi_surjective p m k hk x
  have hK := isConnected_pU p K (hasGoodFib_rankHom X (vn m))
  have hpc := StableAdams.ArithmeticFractureSquare.BKCompleteness.pathConnectedSpace_realization
    ((varthetaNat p).app K |>.app _ ((placFrameAtKGeomFibre m).app _ x))
    ((SSet.isConnected_iff _).1 hK).1
  let := hpc
  intro b
  exact placHomotopyGroupMap_surjective_of_path _ _ (PathConnectedSpace.joined a b).somePath ha

private theorem locV_positive_unit_square (p : ℕ) [Fact p.Prime] (m : ℕ) :
    facV rankHom (L p) X (vn m) ≫ fibForget (locRankV rankHom (L p)) (vn m) ≫
      PtSSet.toSSet.map ((kLocVToS (L p)).hom.app X) =
    (L p).map (toVirtFib m) ≫ facV sRank (L p) X (vi m) ≫
      fibForget (locRankV sRank (L p)) (vi m) := by
  refine NatTrans.ext (funext fun K => ConcreteCategory.hom_ext _ _ fun x => ?_)
  change eltOverV castRank (L p) unitΓ sRank_unit_triangle
    (nrm rankHom (L p) X (vn m) x) =
    nrm sRank (L p) X (vi m) (((L p).map (toVirtFib m)).app K x)
  exact eltOverV_nrm castRank (L p) unitΓ sRank_unit_triangle (vn m) x

private abbrev virtRanked (p : ℕ) [Fact p.Prime] := locRankV sRank (L p)

private abbrev liftedStageChart (p : ℕ) [Fact p.Prime] (m : ℕ) :=
  U.map (facV rankHom (L p) X (vn m)) ≫ (fibUL (KGraded p) 1 (vn m)).hom

private theorem liftedStageChart_weak (p : ℕ) [Fact p.Prime] (m : ℕ) :
    SSetW.IsWeakEquivalence (liftedStageChart p m) :=
  (MixedVarianceBarComparison.ULiftReal.isWeakEquivalence_ulift _
    (facV_weak rankHom (L p) X (contractible_pU_ptS p) (vn m))).comp
      (SSetW.isWeakEquivalence_of_isIso _)

private abbrev virtualSrc (p : ℕ) [Fact p.Prime] :=
  PtSSet.toSSet.map (SegalGroupCompletionComparison.srcCmp (gammaUL (sLocV (L p))))

private abbrev virtualLeg (p : ℕ) [Fact p.Prime] :=
  PtSSet.toSSet.map ((Spectrum.qFunctor.map (GammaSpace.nablaMap (kToVirtual p))).f 0)

private theorem liftedStageEntrance_square (p : ℕ) [Fact p.Prime] (m : ℕ) :
    liftedStageChart p m ≫ placGradedUnaryEntrance (KLifted p) (vn m) ≫ virtualLeg p =
      U.map ((L p).map (toVirtFib m) ≫ facV sRank (L p) X (vi m) ≫
        fibForget (virtRanked p) (vi m)) ≫ virtualSrc p := by
  let a := U.map (facV rankHom (L p) X (vn m))
  let b := (fibUL (KGraded p) 1 (vn m)).hom
  let i := fv (KLifted p) 1 (vn m)
  let h := U.map (fibForget (locRankV rankHom (L p)) (vn m))
  let v := PtSSet.toSSet.map (SegalGroupCompletionComparison.srcCmp (KLifted p).E)
  let t := U.map (PtSSet.toSSet.map ((kLocVToS (L p)).hom.app X))
  have hbi : b ≫ i = h := rfl
  have hn := congrArg PtSSet.toSSet.map (SegalGroupCompletionComparison.srcCmp_natural (kToVirtual p))
  rw [Functor.map_comp, Functor.map_comp] at hn
  have hnat : v ≫ virtualLeg p = t ≫ virtualSrc p := hn.symm
  change (a ≫ b) ≫ (i ≫ v) ≫ virtualLeg p = _
  calc
    _ = a ≫ (b ≫ i) ≫ (v ≫ virtualLeg p) := by simp only [Category.assoc]
    _ = (a ≫ h ≫ t) ≫ virtualSrc p := by simp only [hbi, hnat, Category.assoc]
    _ = _ := by
      apply congrArg (· ≫ virtualSrc p)
      change U.map (facV rankHom (L p) X (vn m)) ≫
        U.map (fibForget (locRankV rankHom (L p)) (vn m)) ≫
        U.map (PtSSet.toSSet.map ((kLocVToS (L p)).hom.app X)) = _
      rw [← Functor.map_comp, ← Functor.map_comp, locV_positive_unit_square]

/-- The sharp finite-rank range detects the higher homotopy of the completed unary BGL entrance. -/
theorem placLiftedBLocUnaryEntranceSurjective (p : ℕ) [Fact p.Prime] (m k : ℕ)
    (hk : k + 2 ≤ 2 * m) :
    placGradedUnaryEntranceSurjective (liftedBLocGraded p) (vn m) (k + 1) := by
  apply (placGradedUnaryEntranceSurjective_iff_of_weak (ghUL (kToB p))
    (kToB_weak p) (vn m) (k + 1)).mp
  let E := placGradedUnaryEntrance (KLifted p) (vn m)
  have hs := surj_comp _ _ (k + 1) (localVirtualFibre_surj p m k hk)
    (surj_comp _ _ (k + 1)
      (fun a => ((facV_weak sRank (L p) X (contractible_pU_ptS p) (vi m)).2 (k + 1) a).surjective)
      (surj_fibForget (virtRanked p) (vi m) (k + 1)))
  have hfin := surj_comp _ _ (k + 1) (surj_ulift _ _ hs)
    (fun a => ((virtualCmp_weak p).2 (k + 1) a).surjective)
  have hsq : surj ((liftedStageChart p m ≫ E) ≫ virtualLeg p) (k + 1) := by
    rw [Category.assoc, liftedStageEntrance_square]
    exact hfin
  exact surj_of_precomp_weak _ _ _ (liftedStageChart_weak p m)
    (surj_of_postcomp _ _ _ (kToVirtual_qWeak p) hsq)

/-- The actual marked fracture unary entrance detects every higher class in the sharp stable range. -/
theorem placMarkedUnaryEntranceSurjective (p q : ℕ) [Fact p.Prime] [Fact q.Prime] (hpq : p ≠ q)
    (m k : ℕ) (hk : k + 2 ≤ 2 * m) :
    placUnaryEntranceSurjective
      (RF.obj (arithmeticFractureBGL p (StableAdams.ArithmeticFractureSquare.wittComplexEmbedding q)
        (completedPointBaseVertex p) (pairingBaseVertex p) (etaleBaseVertex p) (etaleBaseVertex p) (etaleBaseVertex p))) (vn m) (k + 1) :=
  (placUnaryEntranceSurjective_iff_of_IsZeroSectionZigzag
    (paperRFZeroLadderIso_zigzag p q hpq) (vn m) (k + 1)).mpr
      ((placClassicalUnaryEntranceSurjective_iff_liftedBLoc p (vn m) (k + 1)).mpr
        (placLiftedBLocUnaryEntranceSurjective p m k hk))

/-- Stable-range detection stated directly for the marked Adams entrance square. -/
theorem placMarkedUnaryZero_toQZero_surjective (p q : ℕ) [Fact p.Prime] [Fact q.Prime]
    (hpq : p ≠ q) (m k : ℕ) (hk : k + 2 ≤ 2 * m) :
    ∀ a, Function.Surjective (homotopyGroupMap (Fin (k + 2))
      (SSet.toTop.map (placMarkedUnaryZero_toQZero p q (StableAdams.AlgebraicPermutativeCategories.RankLocal.vecOne m))).hom a) :=
  placMarkedUnaryEntranceSurjective p q hpq m k hk

end StableAdams.PLocalStableAdamsConjecture
