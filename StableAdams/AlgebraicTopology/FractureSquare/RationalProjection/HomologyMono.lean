module

public import StableAdams.AlgebraicTopology.FractureSquare.RationalProjection.Basic
import all StableAdams.AlgebraicTopology.Localization.Rationalization.HurewiczInjectivity
public import StableAdams.AlgebraicTopology.Localization.HomologyCriterion.WeakEquivalence
import Batteries.Tactic.OpenPrivate
import StableAdams.AlgebraicTopology.AdamsConjecture.FractureSquare.SectionedFibration.FiberType.Localization
import StableAdams.AlgebraicTopology.SimplicialSet.Realization.SingularCounit.CWTriad
import StableAdams.AlgebraicTopology.FractureSquare.RationalProjection.UnitHomologyIso

@[expose] public section

open CategoryTheory Simplicial StableAdams.ArithmeticFractureSquare StableAdams.GammaSpaceHomotopyTheory
open StableAdams.ArithmeticFractureSquare.ModP StableAdams.ArithmeticFractureSquare.BKCompleteness StableAdams.ArithmeticFractureSquare.BKRational
open StableAdams.ArithmeticFractureSquare.Serre StableAdams.ArithmeticFractureSquare.SerreSingularTransport
open StableAdams.ArithmeticFractureSquare.SimplicialModel StableAdams.ArithmeticFractureSquare.SerreLocal

noncomputable section
set_option autoImplicit false
universe u
namespace StableAdams.RankOneFiberDegree

open private low_homotopy_subsingleton from StableAdams.AlgebraicTopology.Localization.Rationalization.HurewiczInjectivity

variable (p : ℕ) [Fact p.Prime]

/-- On a first possible positive homology group, the localized source
maps injectively to its rational comparison when its underlying
homotopy group is torsion free. -/
theorem pURationalSourceProjection_normalizedHomology_mono
    (K : SSet.{u}) [SSet.KanComplex K] (x : K _⦋0⦌)
    [SimplyConnectedSpace (SSet.toTop.obj K)]
    (hH : ∀ n, Module.Finite ℤ
      (SerreSS.singH (ULift.{u} ℤ) (TopCat.of (SSet.toTop.obj K)) n))
    (n : ℕ)
    (hX : ∀ i < n + 2, Subsingleton (HomotopyGroup (Fin i) (SSet.toTop.obj K) (realPt K x)))
    (htf : ∀ (s : ℤ), s ≠ 0 →
      ∀ a : Additive (HomotopyGroup (Fin (n + 2)) (SSet.toTop.obj K) (realPt K x)),
        s • a = 0 → a = 0) :
    Mono (nH (RP.{u} p) (n + 2) (TopCat.toSSet.map (TopCat.ofHom (pURationalSourceProjection p K)))) := by
  have : Module.Flat ℤ (RP.{u} p) := by
    have hf : ∀ m : Module ℤ (LocalizationCalculus.R (ArithmeticFracture.SP p)),
        @Module.Flat ℤ (LocalizationCalculus.R (ArithmeticFracture.SP p)) _ _ m := by
      intro m
      obtain rfl : m = (Algebra.toModule : Module ℤ
        (LocalizationCalculus.R (ArithmeticFracture.SP p))) := Subsingleton.elim _ _
      exact IsLocalization.flat _ (ArithmeticFracture.SP p)
    have : Module.Flat ℤ (LocalizationCalculus.R (ArithmeticFracture.SP p)) := hf _
    exact Module.Flat.of_linearEquiv (ULift.moduleEquiv (R := ℤ))
  have hK := StableAdams.ArithmeticFractureSquare.RigidReedyU.PlTop.pi01_of_sc K
  have := rationalUnit_normalizedHomology_mono (RP.{u} p) K x hK.1 hK.2 n hX htf
  let e := thetaPUNormalizedHomologyIso p K x hH (n + 2)
  have h := congrArg (fun f ↦ nH (RP.{u} p) (n + 2) (TopCat.toSSet.map (TopCat.ofHom f)))
    (pURationalSourceProjection_unit p K)
  rw [TopCat.ofHom_comp, Functor.map_comp, nH_comp] at h
  change e.hom ≫ nH (RP.{u} p) (n + 2)
    (TopCat.toSSet.map (TopCat.ofHom (pURationalSourceProjection p K))) =
      nH (RP.{u} p) (n + 2) (TopCat.toSSet.map (TopCat.ofHom (aU K))) at h
  have he : nH (RP.{u} p) (n + 2)
      (TopCat.toSSet.map (TopCat.ofHom (pURationalSourceProjection p K))) =
      e.inv ≫ nH (RP.{u} p) (n + 2) (TopCat.toSSet.map (TopCat.ofHom (aU K))) := by
    rw [← h, Iso.inv_hom_id_assoc]
    rfl
  rw [he]
  infer_instance

/-- The strict-fibre comparison transports injectivity in the first
possible positive degree to the actual projection between path fibres. -/
theorem pURationalFibreProjection_normalizedHomology_mono
    {E B : TopCat.{u}} (q : E ⟶ B) (b : B) (hq : IsSerreFibration q.hom)
    [SimplyConnectedSpace E] [SimplyConnectedSpace B] [SimplyConnectedSpace (fiberTop q b)]
    (xF : (TopCat.toSSet.obj (fiberTop q b)) _⦋0⦌)
    (hHF : ∀ n, Module.Finite ℤ (SerreSS.singH (ULift.{u} ℤ) (fiberTop q b) n))
    (hHE : ∀ n, Module.Finite ℤ (SerreSS.singH (ULift.{u} ℤ) E n))
    (hHB : ∀ n, Module.Finite ℤ (SerreSS.singH (ULift.{u} ℤ) B n))
    (n : ℕ)
    (hX : ∀ i < n + 2, Subsingleton (HomotopyGroup (Fin i)
      (SSet.toTop.obj (TopCat.toSSet.obj (fiberTop q b))) (realPt _ xF)))
    (htf : ∀ (s : ℤ), s ≠ 0 →
      ∀ a : Additive (HomotopyGroup (Fin (n + 2))
        (SSet.toTop.obj (TopCat.toSSet.obj (fiberTop q b))) (realPt _ xF)),
        s • a = 0 → a = 0) :
    Mono (nH (RP.{u} p) (n + 2) (TopCat.toSSet.map (TopCat.ofHom
      (pURationalFibreProjection p (TopCat.toSSet.map q)
        (realPt _ (strictFibreSingularBase b)))))) := by
  let Fq := fiberTop q b
  let _ := StableAdams.ArithmeticFractureSquare.RigidReedyU.PlTop.sc_sing Fq
  have hF := StableAdams.ArithmeticFractureSquare.RigidReedyU.PlTop.fh_of_weq (sSetTopAdj.counit.app Fq)
    (SingularCounitTriad.isCubicalWeakEquivalence_counit Fq) hHF
  have := pURationalSourceProjection_normalizedHomology_mono p
    (TopCat.toSSet.obj Fq) xF hF n hX htf
  let eP := weakSingularHomologyIso (RP.{u} p) (n + 2)
    (TopCat.ofHom (localizedStrictFibreComparison p q b))
    (localizedStrictFibreComparison_weak p q b hq hHF hHE hHB)
  let eQ := rationalStrictFibreHomologyIso q b (RP.{u} p) (n + 2) hq
  have h := pURationalFibreProjection_homology_square p (RP.{u} p) (n + 2) q b
  change eP.hom ≫ nH (RP.{u} p) (n + 2) (TopCat.toSSet.map (TopCat.ofHom
      (pURationalFibreProjection p (TopCat.toSSet.map q)
        (realPt _ (strictFibreSingularBase b))))) =
    nH (RP.{u} p) (n + 2) (TopCat.toSSet.map (TopCat.ofHom
      (pURationalSourceProjection p (TopCat.toSSet.obj Fq)))) ≫ eQ.hom at h
  have he : nH (RP.{u} p) (n + 2) (TopCat.toSSet.map (TopCat.ofHom
      (pURationalFibreProjection p (TopCat.toSSet.map q)
        (realPt _ (strictFibreSingularBase b))))) =
      eP.inv ≫ nH (RP.{u} p) (n + 2) (TopCat.toSSet.map (TopCat.ofHom
        (pURationalSourceProjection p (TopCat.toSSet.obj Fq)))) ≫ eQ.hom := by
    rw [← h, Iso.inv_hom_id_assoc]
  rw [he]
  infer_instance

end StableAdams.RankOneFiberDegree
