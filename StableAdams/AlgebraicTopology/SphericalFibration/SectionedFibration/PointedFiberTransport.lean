module

public import StableAdams.AlgebraicTopology.SphericalFibration.SectionedFibration.Basic
public import StableAdams.AlgebraicTopology.SphericalFibration.SectionedFibration.Transfer.FiberTransport
import StableAdams.Topology.Homotopy.MappingPathSpace.LoopShift
import StableAdams.Topology.Homotopy.WellPointedFreeHomotopy
import StableAdams.AlgebraicTopology.Localization.SphereDegreeGenerator.Connectivity
import StableAdams.Topology.Homotopy.WeakHomotopyEquivalence.CubicalPredicate
import StableAdams.Topology.Homotopy.WeakHomotopyEquivalence.TwoOutOfThree
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory Topology StableAdams.ArithmeticFractureSquare.Serre StableAdams.ArithmeticFractureSquare.NDR
open StableAdams.GammaSpaceHomotopyTheory.OperadicCoendMonad.SmashCoh
open scoped unitInterval
noncomputable section
universe u

namespace StableAdams.SectionedFibrationInvariance

open StableAdams.SectionedSmashFibration.SectionedGammaSpace

theorem pointed_of_weak {A B : PSpace.{u}} (f : C(A.X, B.X))
    (hf : f A.pt = B.pt) (hw : IsCubicalWeakEquivalence f) :
    PointedWeaklyEquivalent A B :=
  .rel _ _ ⟨f, hf, hw⟩

theorem cweak_of_homotopic {A B : Type u} [TopologicalSpace A] [TopologicalSpace B]
    {f g : C(A, B)} (h : f.Homotopic g) (hf : IsCubicalWeakEquivalence f) :
    IsCubicalWeakEquivalence g :=
  (StableAdams.GammaSpaceHomotopyTheory.RestrictedEndRoofComparison.isWeakHomotopyEquivalence_iff_isCubical g).1
    (StableAdams.GammaSpaceHomotopyTheory.IsWeakHomotopyEquivalence.of_homotopic h
      ((StableAdams.GammaSpaceHomotopyTheory.RestrictedEndRoofComparison.isWeakHomotopyEquivalence_iff_isCubical f).2 hf))

def fibrePoint {E B : Type u} [TopologicalSpace E] [TopologicalSpace B]
    (p : C(E, B)) (s : C(B, E)) (hs : p.comp s = ContinuousMap.id B) (b : B) :
    fiber p b :=
  ⟨s b, DFunLike.congr_fun hs b⟩

theorem fibreCongr_val {E B : Type u} [TopologicalSpace E] [TopologicalSpace B]
    (p : C(E, B)) {b c : B} (h : b = c) (x : fiber p b) :
    (StableAdams.ArithmeticFractureSquare.RigidReedyU.FibTr.fiberCongr p h x).val = x.val := by
  subst c
  rfl

theorem pointed_fibre_of_joined {E B : Type u} [TopologicalSpace E]
    [TopologicalSpace B] (p : C(E, B)) (s : C(B, E))
    (hs : p.comp s = ContinuousMap.id B) (hp : IsSerreFibration p)
    {b c : B} (hbc : Joined b c)
    (hc : IsClosedHEP.{u} ({fibrePoint p s hs c} : Set (fiber p c))) :
    PointedWeaklyEquivalent
      ⟨fiber p b, fibrePoint p s hs b⟩ ⟨fiber p c, fibrePoint p s hs c⟩ := by
  obtain ⟨γ⟩ := hbc
  let g : C(I, B) := γ.toContinuousMap
  let q := pullbackFst g p
  have hq : IsSerreFibration q := isSerreFibration_pullbackFst hp g
  have hI : ∀ (k : ℕ) (t : I), Subsingleton (HomotopyGroup (Fin (k + 1)) I t) :=
    fun k t ↦ StableAdams.ArithmeticFractureSquare.EMPathFibration.subsingleton_homotopyGroup_of_contractible t (k + 1)
  let e0 : fiber p b ≃ₜ fiber q 0 :=
    (StableAdams.ArithmeticFractureSquare.RigidReedyU.FibTr.fiberCongr p γ.source.symm).trans
      (pullbackFiberHomeomorph g p 0).symm
  let e1 : fiber p c ≃ₜ fiber q 1 :=
    (StableAdams.ArithmeticFractureSquare.RigidReedyU.FibTr.fiberCongr p γ.target.symm).trans
      (pullbackFiberHomeomorph g p 1).symm
  let a0 : C(fiber p b, pullback g p) := (fiberIncl q 0).comp ⟨e0, e0.continuous⟩
  let a1 : C(fiber p c, pullback g p) := (fiberIncl q 1).comp ⟨e1, e1.continuous⟩
  have w0 : IsCubicalWeakEquivalence a0 :=
    (StableAdams.ArithmeticFractureSquare.RigidReedyU.FibTr.weq_fiberIncl hq hI 0).comp
      (isCubicalWeakEquivalence_homeomorph e0)
  have w1 : IsCubicalWeakEquivalence a1 :=
    (StableAdams.ArithmeticFractureSquare.RigidReedyU.FibTr.weq_fiberIncl hq hI 1).comp
      (isCubicalWeakEquivalence_homeomorph e1)
  have val0 : a0 (fibrePoint p s hs b) =
      ⟨(0, s (g 0)), (DFunLike.congr_fun hs (g 0)).symm⟩ := by
    apply Subtype.ext
    apply Prod.ext
    · rfl
    · change (StableAdams.ArithmeticFractureSquare.RigidReedyU.FibTr.fiberCongr p γ.source.symm
        (fibrePoint p s hs b)).val = s (g 0)
      rw [fibreCongr_val]
      exact congrArg s γ.source.symm
  have val1 : a1 (fibrePoint p s hs c) =
      ⟨(1, s (g 1)), (DFunLike.congr_fun hs (g 1)).symm⟩ := by
    apply Subtype.ext
    apply Prod.ext
    · rfl
    · change (StableAdams.ArithmeticFractureSquare.RigidReedyU.FibTr.fiberCongr p γ.target.symm
        (fibrePoint p s hs c)).val = s (g 1)
      rw [fibreCongr_val]
      exact congrArg s γ.target.symm
  let δ : Path (a1 (fibrePoint p s hs c)) (a0 (fibrePoint p s hs b)) :=
    { toFun t := ⟨(unitInterval.symm t, s (g (unitInterval.symm t))),
        (DFunLike.congr_fun hs _).symm⟩
      continuous_toFun := (unitInterval.continuous_symm.prodMk
        (s.continuous.comp (g.continuous.comp unitInterval.continuous_symm))).subtype_mk _
      source' := by simpa only [unitInterval.symm_zero] using val1.symm
      target' := by simpa only [unitInterval.symm_one] using val0.symm }
  obtain ⟨a1', hpt, hh⟩ := StableAdams.ArithmeticFractureSquare.ModP.exists_pointed_homotopic hc a1 δ
  let M : PSpace.{u} := ⟨pullback g p, a0 (fibrePoint p s hs b)⟩
  exact .trans _ M _ (pointed_of_weak a0 rfl w0)
    (.symm _ _ (pointed_of_weak a1' hpt (cweak_of_homotopic hh w1)))

end StableAdams.SectionedFibrationInvariance
