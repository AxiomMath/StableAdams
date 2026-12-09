module

import all Mathlib.AlgebraicTopology.SingularSet
import all Mathlib.RingTheory.OreLocalization.Basic
import all TauCeti.Topology.Homotopy.GenLoop.Map
import all TauCeti.Topology.Homotopy.HomotopyGroup.LoopSpace
public import StableAdams.Topology.Homotopy.HomotopyGroup.BasepointChange
public import StableAdams.AlgebraicTopology.SphericalFibration.SelfEquivalence.SmashStabilization.MappingSpaceMap
import Mathlib.Tactic.TypeStar
import StableAdams.Topology.Homotopy.Freudenthal.SuspensionTranslation
import StableAdams.AlgebraicTopology.SphericalFibration.SelfEquivalence.SmashStabilization.CubeSphereRestriction
import StableAdams.Tactic.Extensions

@[expose] public section

open Topology StableAdams.PLocalPicardGroup.HomotopyExcision StableAdams.ArithmeticFractureSquare.Serre StableAdams.ArithmeticFractureSquare.CompactTest
open StableAdams.ConnectiveComplexKTheory.ContData TauCeti
open scoped unitInterval Topology.Homotopy

noncomputable section
namespace StableAdams.SectionedFibrationClassification.CBar
variable (p : ℕ) [Fact p.Prime] (m d : ℕ) [NeZero d]
local notation "X" => singularLocalTwoSphere p
local notation "a" => rpt X (m+1)
local notation "b" => rpt X ((m+1)+1)
local notation "F" => originalMayPositiveSmashMappingFamily p m d

private def moveTwo (j : ℕ) : Fin ((d+j)+2) ≃ Fin ((d+2)+j) :=
  finSumFinEquiv.symm |>.trans (Equiv.sumCongr finSumFinEquiv.symm (Equiv.refl (Fin 2))) |>.trans
    (Equiv.sumAssoc _ _ _) |>.trans (Equiv.sumCongr (Equiv.refl (Fin d)) (Equiv.sumComm _ _)) |>.trans
    (Equiv.sumAssoc _ _ _).symm |>.trans (Equiv.sumCongr finSumFinEquiv (Equiv.refl (Fin j))) |>.trans finSumFinEquiv

theorem originalMayPositiveSmashMappingFamily_const :
    F (ptConst.{1} d a) = ptConst.{1} (d+2) b := by
  apply WithGeneratedByTopology.equiv.injective
  apply Subtype.ext
  apply ContinuousMap.ext
  intro y
  induction y using Quot.ind with | mk y => ?_
  apply (eP X m 0).injective
  change eP X m 0 ((eP X m 0).symm _) = eP X m 0 b
  rw [Homeomorph.apply_symm_apply, eP_rpt]
  exact Quot.sound ⟨Or.inl rfl, Or.inl rfl⟩

theorem originalMayPositiveSmashMappingFamily_const_coordinate (j : ℕ) [NeZero j]
    (v : HomotopyGroup (Fin j) (PtMap.{1} (sphereBase d) a) (ptConst d a)) :
    sphereMapHomotopyGroupMulEquiv.{1} b (d+2) j
      (StableAdams.CubicalRelativeHomotopy.HomotopyGroup.map F (originalMayPositiveSmashMappingFamily_const p m d) v) =
    HomotopyGroup.congrEquiv (moveTwo d j)
      (originalMayPositiveSmashPi p m (originalMayPositiveSphereUnitLoop p 0)
        (sphereMapHomotopyGroupMulEquiv.{1} a d j v)) := by
  induction v using Quotient.inductionOn with | h P => ?_
  apply congrArg Quotient.mk''
  apply GenLoop.ext
  intro y
  let e := eP X m 0
  let w := originalMayPositiveSphereUnitLoop p 0
  change e.symm (StableAdams.GammaSpaceHomotopyTheory.TopSmash.mk (kpair
    ((WithGeneratedByTopology.equiv (P.val (fun i => y (Fin.natAdd (d+2) i)))).val
      (sphereMk d (fun i => y (Fin.castAdd j (Fin.castAdd 2 i)))))
    (w.val (fun i => y (Fin.castAdd j (Fin.natAdd d i)))))) =
    e.symm (StableAdams.GammaSpaceHomotopyTheory.TopSmash.mk (kpair
    ((WithGeneratedByTopology.equiv (P.val (fun i => y (moveTwo d j (Fin.castAdd 2 (Fin.natAdd d i)))))).val
      (sphereMk d (fun i => y (moveTwo d j (Fin.castAdd 2 (Fin.castAdd j i))))))
    (w.val (fun i => y (moveTwo d j (Fin.natAdd (d+j) i))))))
  simp [moveTwo]

private abbrev familyLoop {l : ℕ} [NeZero l] {Z : Type*} [TopologicalSpace Z] {y : Z}
    (f : PtMap.{1} (sphereBase l) y) :=
  sphereLoopEquiv l y (WithGeneratedByTopology.equiv f)

theorem originalMayPositiveSmashMappingFamily_translate (f g : PtMap.{1} (sphereBase d) a) :
    F ((sphereTranslateAt.{1} d a 0 (familyLoop f)).toFun g) =
      (sphereTranslateAt.{1} (d+2) b (Fin.castAdd 2 (0 : Fin d)) (familyLoop (F f))).toFun (F g) := by
  apply ptMap_ext_sphereLoop.{1}
  rw [sphereLoopEquiv_sphereTranslateAt]
  change originalMayPositiveSmashLoop p m (sphereLoopEquiv d a (WithGeneratedByTopology.equiv
    ((sphereTranslateAt.{1} d a 0 (familyLoop f)).toFun g))) _ = _
  rw [sphereLoopEquiv_sphereTranslateAt]
  exact originalMayPositiveSmashLoop_transAt p m 0 _ _ _

theorem originalMayPositiveSmashMappingFamily_bijective_at
    (f : PtMap.{1} (sphereBase d) a) (j : ℕ) [NeZero j]
    (h : Function.Bijective (originalMayPositiveSmashPi p m (d := d+j) (originalMayPositiveSphereUnitLoop p 0))) :
    Function.Bijective (StableAdams.CubicalRelativeHomotopy.HomotopyGroup.map (N := Fin j) F (x := f) rfl) := by
  let o := ptConst.{1} d a
  let e := sphereTranslateAt.{1} d a 0 (familyLoop f)
  let e' := sphereTranslateAt.{1} (d+2) b (Fin.castAdd 2 (0 : Fin d)) (familyLoop (F f))
  have hc : Function.Bijective (StableAdams.CubicalRelativeHomotopy.HomotopyGroup.map (N := Fin j) F
      (originalMayPositiveSmashMappingFamily_const p m d)) := by
    let c := sphereMapHomotopyGroupMulEquiv.{1} b (d+2) j
    apply (Function.Bijective.of_comp_iff' c.bijective _).mp
    apply Eq.mpr (congrArg Function.Bijective (funext (originalMayPositiveSmashMappingFamily_const_coordinate p m d j)))
    exact (HomotopyGroup.congrEquiv (moveTwo d j)).bijective.comp
      (h.comp (sphereMapHomotopyGroupMulEquiv.{1} a d j).bijective)
  have ho := (map_bijective_reanchor F o (originalMayPositiveSmashMappingFamily_const p m d) j).mp hc
  exact (ContinuousMap.bijective_map_iff_of_path (N := Fin j) F (joined_sphereTranslateAt_const.{1} d a 0 f).somePath).mp
    (bijective_at_translate F e e' (originalMayPositiveSmashMappingFamily_translate p m d f) o j ho)

theorem originalMayPositiveTensorOne_bijective_of_smashPi (f : SM X (m+1)) (j : ℕ)
    (h : Function.Bijective (originalMayPositiveSmashPi p m (d := (2*m+2)+(j+1))
      (originalMayPositiveSphereUnitLoop p 0))) :
    Function.Bijective (StableAdams.CubicalRelativeHomotopy.HomotopyGroup.map (N := Fin (j+1))
      (StableAdams.EvenPicardSpectrum.selfEqTensorOneHom X (m+1)).toContinuousMap (x := f) rfl) :=
  (originalMayPositiveTensorOne_bijective_iff_mappingFamily p m f j).mpr
    (originalMayPositiveSmashMappingFamily_bijective_at p m _ _ _ h)

end StableAdams.SectionedFibrationClassification.CBar
