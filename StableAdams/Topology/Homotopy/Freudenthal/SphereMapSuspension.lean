module

public import StableAdams.Topology.Homotopy.Freudenthal.SuspensionToSphere
public import StableAdams.AlgebraicTopology.AdamsConjecture.SuspensionSmash.CellNaturality
import Mathlib.Data.Nat.Totient
import Mathlib.Data.Sym.Sym2.Init
import Mathlib.Geometry.Convex.ConvexSpace.Defs
import Mathlib.Tactic.ContinuousFunctionalCalculus
import Mathlib.Tactic.NormNum.GCD
import Mathlib.Tactic.Positivity.Finset
import Mathlib.Tactic.TypeStar
import StableAdams.AlgebraicTopology.Localization.SphereDegreeGenerator.WellPointed

@[expose] public section

open StableAdams.ArithmeticFractureSquare.Serre StableAdams.ArithmeticFractureSquare.SuspensionSmash StableAdams.ArithmeticFractureSquare.CompactTest
open scoped unitInterval Topology.Homotopy
namespace StableAdams.PLocalPicardGroup.HomotopyExcision

variable {m n : ℕ} [NeZero m] [NeZero n]

private noncomputable def suspendLoop (f : PtMapSet (sphereBase m) (sphereBase n)) :
    Ω^ (Fin (m+1)) (CubeSphere (n+1)) (sphereBase (n+1)) :=
  ⟨⟨fun y => suspCyl n (f.1 (sphereMk m fun i => y (Fin.castAdd 1 i)), y (Fin.natAdd m 0)),
    by fun_prop⟩, fun y hy => by
    rw [cube_eq_append m y] at hy
    rcases (append_mem_cubeBoundary_iff _ _).mp hy with h | h
    · change suspCyl n (f.val (sphereMk m _), _) = _
      rw [sphereMk_boundary h, f.property, suspCyl_base]
    · exact suspCyl_end n _ ((lastCube_mem_iff _).mp h)⟩

noncomputable def cubeSphereSuspendMap (f : PtMapSet (sphereBase m) (sphereBase n)) :
    PtMapSet (sphereBase (m+1)) (sphereBase (n+1)) :=
  (sphereLoopEquiv (m+1) (sphereBase (n+1))).symm (suspendLoop f)

theorem cubeSphereSuspendMap_mk (f : PtMapSet (sphereBase m) (sphereBase n)) (a : Cube m) (t : I) :
    (cubeSphereSuspendMap f).val (sphereMk (m+1) (Fin.append a (lastCube t))) =
      suspCyl n (f.val (sphereMk m a), t) := by
  change suspCyl n (f.val (sphereMk m fun i => Fin.append a (lastCube t) (Fin.castAdd 1 i)),
    Fin.append a (lastCube t) (Fin.natAdd m 0)) = _
  simp only [Fin.append_left, Fin.append_right]
  rfl

theorem cubeSphereSuspendMap_pole (f : PtMapSet (sphereBase m) (sphereBase n)) (z : Susp (CubeSphere m)) :
    (cubeSphereSuspendMap f).val (poleToCubeSphere m z) =
      poleToCubeSphere n (suspLabelMap f.val z) := by
  obtain ⟨⟨a,t⟩,rfl⟩ := Susp.mk_surjective _ z
  induction a using Quot.ind with | mk a => exact cubeSphereSuspendMap_mk f a t

theorem cubeSphereSuspendMap_family_continuous {T : Type*} [TopologicalSpace T] [LocallyCompactSpace T]
    (F : T → PtMapSet (sphereBase m) (sphereBase n))
    (hF : Continuous (fun p : CubeSphere m × T => (F p.2).val p.1)) :
    Continuous (fun p : CubeSphere (m+1) × T => (cubeSphereSuspendMap (F p.2)).val p.1) := by
  apply (isQuotientMap_quot_mk (r := sphereRel (m+1))).continuous_lift_prod_left
  change Continuous (fun p : Cube (m+1) × T =>
    suspCyl n ((F p.2).val (sphereMk m (fun i => p.1 (Fin.castAdd 1 i))), p.1 (Fin.natAdd m 0)))
  apply (suspCyl n).continuous.comp
  exact (hF.comp (((sphereMk m).continuous.comp (continuous_pi fun i =>
    (continuous_apply (Fin.castAdd 1 i)).comp continuous_fst)).prodMk continuous_snd)).prodMk
      ((continuous_apply (Fin.natAdd m 0)).comp continuous_fst)

end StableAdams.PLocalPicardGroup.HomotopyExcision
