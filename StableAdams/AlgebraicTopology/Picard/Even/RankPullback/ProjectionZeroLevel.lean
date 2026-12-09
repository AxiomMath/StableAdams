module

public import StableAdams.AlgebraicTopology.Spectra.Sequential.OmegaSpectrum.StableIffLevelEquivalence
public import StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.RankGrading.EvenRankTarget
import StableAdams.AlgebraicTopology.SimplicialSet.Realization.Constant
import StableAdams.AlgebraicTopology.Spectra.Sequential.OmegaSpectrum.Replacement.PreservesPullback
import StableAdams.AlgebraicTopology.GammaSpace.Delooping.PathComponent
import StableAdams.AlgebraicTopology.ModelCategory.BousfieldFriedlander.GammaSpace.Limits
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory Limits StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.Spectrum
open StableAdams.SectionedFibrationClassification.BFGamma
open scoped Topology.Homotopy unitInterval

universe u v

noncomputable section

namespace StableAdams.EvenPicardSpectrum.MayRectification

private theorem constant_of_discrete {T : Type v} {D : Type u} [TopologicalSpace T] [PreconnectedSpace T]
    [TopologicalSpace D] [DiscreteTopology D] (f : C(T, D)) (t : T) :
    f = ContinuousMap.const _ (f t) :=
  ContinuousMap.ext fun s =>
    TotallyDisconnectedSpace.eq_of_continuous f f.continuous s t

private theorem basedHomotopyGroupMap_ctPullback_discrete
    {P A B D : PtTop.{u}} {a : P ⟶ A} {b : P ⟶ B} {f : A ⟶ D} {g : B ⟶ D}
    (sq : PtTop.IsCTPullback a b f g) [DiscreteTopology B.X] [DiscreteTopology D.X] (n : ℕ) :
    Function.Bijective (basedHomotopyGroupMap (N := Fin (n + 1)) a.f a.map_pt) := by
  have lift {T : Type} [TopologicalSpace T] [CompactSpace T] [T2Space T] [PreconnectedSpace T]
      (φ : C(T, A.X)) (t : T) (h : φ t = A.pt) :
      ∃ ψ : C(T, P.X), a.f.comp ψ = φ ∧ b.f.comp ψ = ContinuousMap.const T B.pt := by
    let lower : C(ULift.{u} T, T) := ⟨ULift.down, continuous_uliftDown⟩
    let raise : C(T, ULift.{u} T) := ⟨ULift.up, continuous_uliftUp⟩
    have compatible : f.f.comp (φ.comp lower) =
        g.f.comp (ContinuousMap.const (ULift.{u} T) B.pt) := by
      have eq := constant_of_discrete (f.f.comp φ) t
      refine ContinuousMap.ext fun s => ?_
      change f.f (φ s.down) = g.f B.pt
      exact (congrArg (fun ω : C(T, D.X) => ω s.down) eq).trans
        ((congrArg f.f h).trans (f.map_pt.trans g.map_pt.symm))
    obtain ⟨ψ, ha, hb⟩ := sq.surj (ULift.{u} T) (φ.comp lower) _ compatible
    exact ⟨ψ.comp raise, ContinuousMap.ext fun s =>
      congrArg (fun ω : C(ULift.{u} T, A.X) => ω (ULift.up s)) ha,
      ContinuousMap.ext fun s =>
        congrArg (fun ω : C(ULift.{u} T, B.X) => ω (ULift.up s)) hb⟩
  have overBase {T : Type} [TopologicalSpace T] {ψ : C(T, P.X)}
      (hb : b.f.comp ψ = ContinuousMap.const T B.pt) (z : T)
      (ha : a.f (ψ z) = A.pt) : ψ z = P.pt :=
    sq.inj_point _ _ (ha.trans a.map_pt.symm)
      ((congrArg (fun ω : C(T, B.X) => ω z) hb).trans b.map_pt.symm)
  have atBoundary := GammaSpaceConnectedCover.boundary_zero n
  have cubeRank (x : GenLoop (Fin (n + 1)) P.X P.pt) (z : Fin (n + 1) → I) :
      b.f (x.1 z) = B.pt := by
    have eq := constant_of_discrete (b.f.comp x.1) (fun _ => 0)
    exact (congrArg (fun ω : C(_, B.X) => ω z) eq).trans
      ((congrArg b.f (x.2 _ atBoundary)).trans b.map_pt)
  constructor
  · intro x y equal
    induction x using Quotient.inductionOn with | h x => ?_
    induction y using Quotient.inductionOn with | h y => ?_
    obtain ⟨H⟩ := Quotient.exact equal
    obtain ⟨K, Ka, Kb⟩ := lift H.toContinuousMap (0, fun _ => 0) (by
      change H (0, fun _ => 0) = A.pt
      rw [H.apply_zero]
      exact congrArg a.f (x.2 _ atBoundary) |>.trans a.map_pt)
    have ap : ∀ z, a.f (K z) = H z :=
      fun z => congrArg (fun ω : C(_, A.X) => ω z) Ka
    have bp : ∀ z, b.f (K z) = B.pt :=
      fun z => congrArg (fun ω : C(_, B.X) => ω z) Kb
    apply Quotient.sound
    refine ⟨{ toFun := K
              continuous_toFun := K.continuous
              map_zero_left := fun z => sq.inj_point _ _ ((ap _).trans (H.apply_zero z))
                ((bp _).trans (cubeRank x z).symm)
              map_one_left := fun z => sq.inj_point _ _ ((ap _).trans (H.apply_one z))
                ((bp _).trans (cubeRank y z).symm)
              prop' := fun t z hz => (overBase Kb (t, z)
                ((ap _).trans ((H.prop' t z hz).trans
                  ((congrArg a.f (x.2 _ hz)).trans a.map_pt)))).trans (x.2 z hz).symm }⟩
  · intro y
    induction y using Quotient.inductionOn with | h y => ?_
    obtain ⟨K, Ka, Kb⟩ := lift y.1 (fun _ => 0) (y.2 _ atBoundary)
    refine ⟨Quotient.mk _ ⟨K, fun z hz => overBase Kb z
      ((congrArg (fun ω : C(_, A.X) => ω z) Ka).trans (y.2 z hz))⟩, ?_⟩
    apply congrArg (Quotient.mk _)
    exact Subtype.ext Ka

private theorem unaryPullback (p : ℕ) [Fact p.Prime] :
    IsPullback ((strictEvenRankPicard p).hom.app (FinPt.of 1))
      ((strictEvenRankHalfRank p).hom.app (FinPt.of 1))
      ((rankGamma p).hom.app (FinPt.of 1)) (doubleGamma.hom.app (FinPt.of 1)) := by
  let evaluate := StableAdams.GammaSpaceHomotopyTheory.IsReduced.{1}.ι ⋙ (evaluation FinPt PtSSet.{1}).obj (FinPt.of 1)
  exact (IsPullback.of_hasPullback (rankGamma p) doubleGamma).map evaluate

theorem strictEvenRankPicard_zeroLevel_homotopy_bijective (p : ℕ) [Fact p.Prime] (n : ℕ) :
    Function.Bijective (RelativeCategoryHammocks.lev (GammaSpace.nablaMap (strictEvenRankPicard p)) 0 (n + 1)) := by
  let toZero (A : GammaSpace.{1}) := A.nablaZeroIso.symm
  have square := (unaryPullback p).of_iso (toZero (strictEvenRankGamma p))
    (toZero (picardGamma p)) (toZero rankGammaTarget) (toZero rankGammaTarget)
    (ParametrizedSpectrification.nablaZeroIso_inv_naturality (strictEvenRankPicard p)).symm
    (ParametrizedSpectrification.nablaZeroIso_inv_naturality (strictEvenRankHalfRank p)).symm
    (ParametrizedSpectrification.nablaZeroIso_inv_naturality (rankGamma p)).symm
    (ParametrizedSpectrification.nablaZeroIso_inv_naturality doubleGamma).symm
  have discrete : DiscreteTopology (SSet.toTop.obj
      (PtSSet.toSSet.obj (rankGammaTarget.obj.obj (FinPt.of 1)))) := constantRealization_discrete _
  let : DiscreteTopology (realPtOf (rankGammaTarget.nablaLevel 0)).X :=
    (TopCat.homeoOfIso (SSet.toTop.mapIso (PtSSet.toSSet.mapIso rankGammaTarget.nablaZeroIso))).isEmbedding.discreteTopology
  exact basedHomotopyGroupMap_ctPullback_discrete (isCTPullback_real square) n

end StableAdams.EvenPicardSpectrum.MayRectification
