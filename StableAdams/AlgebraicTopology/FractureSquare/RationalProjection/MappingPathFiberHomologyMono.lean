module

import all StableAdams.AlgebraicTopology.Localization.Rationalization.HurewiczInjectivity
public import StableAdams.AlgebraicTopology.Localization.HomologyCriterion.WeakEquivalence
public import StableAdams.AlgebraicTopology.FractureSquare.RationalProjection.Basic
import Batteries.Tactic.OpenPrivate
import StableAdams.AlgebraicTopology.AdamsConjecture.FractureSquare.SectionedFibration.FiberType.Localization
import StableAdams.AlgebraicTopology.SimplicialSet.Realization.SingularCounit.CWTriad
import StableAdams.AlgebraicTopology.FractureSquare.RationalProjection.HomologyMono

@[expose] public section

open CategoryTheory Simplicial StableAdams.ArithmeticFractureSquare StableAdams.GammaSpaceHomotopyTheory
open StableAdams.ArithmeticFractureSquare.ModP StableAdams.ArithmeticFractureSquare.BKCompleteness StableAdams.ArithmeticFractureSquare.Serre
open StableAdams.ArithmeticFractureSquare.SerreSingularTransport StableAdams.ArithmeticFractureSquare.SimplicialModel
open StableAdams.ArithmeticFractureSquare.RigidReedyU.PlTop StableAdams.ArithmeticFractureSquare.RigidReedyU.PLoc
open StableAdams.ArithmeticFractureSquare.PathModels StableAdams.ArithmeticFractureSquare.SerreLocal

noncomputable section
set_option autoImplicit false
universe u
namespace StableAdams.RankOneFiberDegree

variable (p : ℕ) [Fact p.Prime]

theorem puFactorizationSquare {K K' B : SSet.{u}} (a : K ⟶ K')
    (f : K ⟶ B) (f' : K' ⟶ B) (hf : a ≫ f' = f) :
    (PUMap p f').hom.comp (PUMap p a).hom = (ContinuousMap.id _).comp (PUMap p f).hom := by
  rw [← hf, PUMap_comp]
  rfl

theorem rationalFactorizationSquare {K K' B : SSet.{u}} (a : K ⟶ K')
    (f : K ⟶ B) (f' : K' ⟶ B) (hf : a ≫ f' = f) :
    (rationalRealization.map f').hom.comp (rationalRealization.map a).hom =
      (ContinuousMap.id _).comp (rationalRealization.map f).hom := by
  rw [← hf, Functor.map_comp]
  rfl

theorem pURationalFibreProjection_factorization {K K' B : SSet.{u}} (a : K ⟶ K')
    (f : K ⟶ B) (f' : K' ⟶ B) (hf : a ≫ f' = f) (b : SSet.toTop.obj B) :
    (pURationalFibreProjection p f' b).comp
      (homotopyFibreSquareMap (PUMap p a).hom (ContinuousMap.id _)
        (puFactorizationSquare p a f f' hf) ((thetaPU p B).hom b)) =
    (homotopyFibreSquareMap (rationalRealization.map a).hom (ContinuousMap.id _)
      (rationalFactorizationSquare a f f' hf) (aU B b)).comp
        (pURationalFibreProjection p f b) := by
  ext z <;> rfl

open private low_homotopy_subsingleton from StableAdams.AlgebraicTopology.Localization.Rationalization.HurewiczInjectivity

/-- The first positive degree of the actual localized mapping-path fibre
is detected in its rational comparison. -/
theorem pURationalMappingPathFibreProjection_normalizedHomology_mono
    {X Y : TopCat.{u}} (f : X ⟶ Y) (b : Y)
    [SimplyConnectedSpace X] [SimplyConnectedSpace Y]
    [SimplyConnectedSpace (fiber (endpointMap f.hom) b)]
    (xF : (TopCat.toSSet.obj (TopCat.of (fiber (endpointMap f.hom) b))) _⦋0⦌)
    (hHF : ∀ n, Module.Finite ℤ
      (SerreSS.singH (ULift.{u} ℤ) (TopCat.of (fiber (endpointMap f.hom) b)) n))
    (hHX : ∀ n, Module.Finite ℤ (SerreSS.singH (ULift.{u} ℤ) X n))
    (hHY : ∀ n, Module.Finite ℤ (SerreSS.singH (ULift.{u} ℤ) Y n))
    (n : ℕ)
    (hX : ∀ i < n + 2, Subsingleton (HomotopyGroup (Fin i)
      (SSet.toTop.obj (TopCat.toSSet.obj (TopCat.of (fiber (endpointMap f.hom) b))))
      (realPt _ xF)))
    (htf : ∀ (s : ℤ), s ≠ 0 →
      ∀ a : Additive (HomotopyGroup (Fin (n + 2))
        (SSet.toTop.obj (TopCat.toSSet.obj (TopCat.of (fiber (endpointMap f.hom) b))))
        (realPt _ xF)), s • a = 0 → a = 0) :
    Mono (nH (RP.{u} p) (n + 2) (TopCat.toSSet.map (TopCat.ofHom
      (pURationalFibreProjection p (TopCat.toSSet.map f)
        (realPt _ (strictFibreSingularBase b)))))) := by
  let M : TopCat.{u} := TopCat.of (mappingPath f.hom)
  let iM : X ⟶ M := TopCat.ofHom (mappingPathConst f.hom)
  let qM : M ⟶ Y := TopCat.ofHom (endpointMap f.hom)
  let _ : SimplyConnectedSpace (fiberTop qM b) :=
    inferInstanceAs (SimplyConnectedSpace (fiber (endpointMap f.hom) b))
  let _ : SimplyConnectedSpace M :=
    sc_of_weq_rev (mappingPathPr f.hom) (isCubicalWeakEquivalence_mappingPathPr f.hom)
  have hHM := fh_of_weq (X := M) (Y := X) (TopCat.ofHom (mappingPathPr f.hom))
    (isCubicalWeakEquivalence_mappingPathPr f.hom) hHX
  have hfac : TopCat.toSSet.map iM ≫ TopCat.toSSet.map qM = TopCat.toSSet.map f := by
    rw [← Functor.map_comp]
    rfl
  have hiM : IsCubicalWeakEquivalence (PUMap p (TopCat.toSSet.map iM)).hom :=
    weq_pbU_map p _ (isWeakEquivalence_toSSet_map iM
      (SingularCounitTriad.isWeakHomotopyEquivalence_of_isCubicalWeakEquivalence
        (isCubicalWeakEquivalence_mappingPathConst f.hom)))
  let left : C(fiber (endpointMap (PUMap p (TopCat.toSSet.map f)).hom)
      ((thetaPU p (TopCat.toSSet.obj Y)).hom (realPt _ (strictFibreSingularBase b))),
    fiber (endpointMap (PUMap p (TopCat.toSSet.map qM)).hom)
      ((thetaPU p (TopCat.toSSet.obj Y)).hom (realPt _ (strictFibreSingularBase b)))) :=
    homotopyFibreSquareMap (PUMap p (TopCat.toSSet.map iM)).hom
    (ContinuousMap.id _) (puFactorizationSquare p _ _ _ hfac)
    ((thetaPU p (TopCat.toSSet.obj Y)).hom (realPt _ (strictFibreSingularBase b)))
  let right : C(fiber (endpointMap (rationalRealization.map (TopCat.toSSet.map f)).hom)
      (aU (TopCat.toSSet.obj Y) (realPt _ (strictFibreSingularBase b))),
    fiber (endpointMap (rationalRealization.map (TopCat.toSSet.map qM)).hom)
      (aU (TopCat.toSSet.obj Y) (realPt _ (strictFibreSingularBase b)))) :=
    homotopyFibreSquareMap (rationalRealization.map (TopCat.toSSet.map iM)).hom
    (ContinuousMap.id _) (rationalFactorizationSquare _ _ _ hfac)
    (aU (TopCat.toSSet.obj Y) (realPt _ (strictFibreSingularBase b)))
  let e := weakSingularHomologyIso (RP.{u} p) (n + 2) (TopCat.ofHom left)
    (homotopyFibreSquareMap_weak _ _ _ hiM (isCubicalWeakEquivalence_id _) _)
  have := pURationalFibreProjection_normalizedHomology_mono p qM b
    (isSerreFibration_endpointMap f.hom) xF hHF hHM hHY n hX htf
  have h := congrArg (fun g ↦ nH (RP.{u} p) (n + 2) (TopCat.toSSet.map (TopCat.ofHom g)))
    (pURationalFibreProjection_factorization p _ _ _ hfac
      (realPt _ (strictFibreSingularBase b)))
  change nH (RP.{u} p) (n + 2) (TopCat.toSSet.map
      (TopCat.ofHom left ≫ TopCat.ofHom
        (pURationalFibreProjection p (TopCat.toSSet.map qM)
          (realPt _ (strictFibreSingularBase b))))) =
    nH (RP.{u} p) (n + 2) (TopCat.toSSet.map
      (TopCat.ofHom (pURationalFibreProjection p (TopCat.toSSet.map f)
        (realPt _ (strictFibreSingularBase b))) ≫ TopCat.ofHom right)) at h
  rw [Functor.map_comp, nH_comp, Functor.map_comp, nH_comp] at h
  change e.hom ≫ nH (RP.{u} p) (n + 2) (TopCat.toSSet.map (TopCat.ofHom
      (pURationalFibreProjection p (TopCat.toSSet.map qM)
        (realPt _ (strictFibreSingularBase b))))) =
    nH (RP.{u} p) (n + 2) (TopCat.toSSet.map (TopCat.ofHom
      (pURationalFibreProjection p (TopCat.toSSet.map f)
        (realPt _ (strictFibreSingularBase b))))) ≫
      nH (RP.{u} p) (n + 2) (TopCat.toSSet.map (TopCat.ofHom right)) at h
  have : Mono (nH (RP.{u} p) (n + 2) (TopCat.toSSet.map (TopCat.ofHom
      (pURationalFibreProjection p (TopCat.toSSet.map f)
        (realPt _ (strictFibreSingularBase b))))) ≫
      nH (RP.{u} p) (n + 2) (TopCat.toSSet.map (TopCat.ofHom right))) := by
    rw [← h]
    infer_instance
  exact mono_of_mono _ (nH (RP.{u} p) (n + 2) (TopCat.toSSet.map (TopCat.ofHom right)))

end StableAdams.RankOneFiberDegree
