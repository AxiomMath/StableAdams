module

public import StableAdams.AlgebraicTopology.AdamsConjecture.TeichmullerCharacter.RadialComparison
public import Mathlib.Topology.Homotopy.Equiv
public import StableAdams.AlgebraicTopology.AdamsConjecture.SuspensionSmash.CellNaturality
import StableAdams.AlgebraicTopology.GammaSpace.SegalSpectrum.RealizedStructureMap
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Radial comparison for the analytic fibre power

The radial retraction of the complex units is compatible with power maps.
Its deformation induces a homotopy of indexed suspension smashes.
-/

open Topology

noncomputable section

namespace StableAdams.ArithmeticFractureSquare.SuspensionSmash

variable {G H : Type} [TopologicalSpace G] [TopologicalSpace H] [One G] [One H]

/-- Apply a homotopy of label maps to every coordinate of the suspension smash. -/
def smashLabelHomotopy (n : ℕ) {f g : C(G, H)} (h : f.Homotopy g) :
    (⟨smashLabelMap n f, continuous_smashLabelMap n f.continuous⟩ :
      C(Smash (Susp G) (vMinus G) n, Smash (Susp H) (vMinus H) n)).Homotopy
      ⟨smashLabelMap n g, continuous_smashLabelMap n g.continuous⟩ where
  toFun p := smashLabelMap n (fun z => h (p.1, z)) p.2
  continuous_toFun := by
    have hs : Continuous (fun p : Susp G × unitInterval =>
        suspLabelMap (fun z => h (p.2, z)) p.1) := by
      apply (Susp.isQuotientMap_mk G).continuous_lift_prod_left
      change Continuous (fun p : (G × unitInterval) × unitInterval =>
        Susp.mk H (h (p.2, p.1.1), p.1.2))
      exact (Susp.continuous_mk H).comp
        ((h.continuous.comp (continuous_snd.prodMk (continuous_fst.comp continuous_fst))).prodMk
          (continuous_snd.comp continuous_fst))
    have hc : Continuous (fun p : Smash (Susp G) (vMinus G) n × unitInterval =>
        smashLabelMap n (fun z => h (p.2, z)) p.1) := by
      apply (Smash.isQuotientMap_mk _ _ n).continuous_lift_prod_left
      have : UCompactlyGeneratedSpace.{0} (KPi (Susp G) n × unitInterval) :=
        StableAdams.GammaSpaceHomotopyTheory.uCompactlyGeneratedSpace_prod_of_compact
      refine (Smash.continuous_mk _ _ n).comp ((KPi.continuous_iff _ _ _).2 ?_)
      exact continuous_pi fun i => hs.comp
        (((continuous_apply i).comp ((KPi.continuous_toPi _ n).comp continuous_fst)).prodMk
          continuous_snd)
    exact hc.comp continuous_swap
  map_zero_left x := congrArg (fun k : G → H => smashLabelMap n k x)
    (funext h.map_zero_left)
  map_one_left x := congrArg (fun k : G → H => smashLabelMap n k x)
    (funext h.map_one_left)

/-- Continuous map on suspension smashes induced by a continuous label map. -/
def smashLabelContinuous (n : ℕ) (f : C(G, H)) :
    C(Smash (Susp G) (vMinus G) n, Smash (Susp H) (vMinus H) n) :=
  ⟨smashLabelMap n f, continuous_smashLabelMap n f.continuous⟩

end StableAdams.ArithmeticFractureSquare.SuspensionSmash

namespace StableAdams.ArithmeticFractureSquare.PointNerve

open StableAdams.ArithmeticFractureSquare.SuspensionSmash StableAdams.ArithmeticFractureSquare.Radial

/-- The indexed smash of the radial retraction and its section. -/
def analyticSphereRadialEquiv (n : ℕ) :
    ContinuousMap.HomotopyEquiv (Smash (Susp ℂˣ) (vMinus ℂˣ) n)
      (Smash (Susp Circle) (vMinus Circle) n) where
  toFun := smashLabelContinuous n ⟨retr, continuous_retr⟩
  invFun := smashLabelContinuous n ⟨incl, continuous_incl⟩
  left_inv := by
    have hcomp : (smashLabelContinuous n ⟨incl, continuous_incl⟩).comp
        (smashLabelContinuous n ⟨retr, continuous_retr⟩) =
        smashLabelContinuous n ((⟨incl, continuous_incl⟩ : C(Circle, ℂˣ)).comp
          ⟨retr, continuous_retr⟩) :=
      ContinuousMap.ext (congrFun (smashLabelMap_comp n retr incl).symm)
    have hid : smashLabelContinuous n (ContinuousMap.id ℂˣ) = ContinuousMap.id _ :=
      ContinuousMap.ext (congrFun (smashLabelMap_id n))
    rw [hcomp, ← hid]
    exact ⟨(smashLabelHomotopy n deformation.toHomotopy).symm⟩
  right_inv := by
    have h : (retr : ℂˣ → Circle) ∘ incl = id := funext retr_incl
    have he := (smashLabelMap_comp n incl retr).symm
    rw [h, smashLabelMap_id] at he
    have hcomp : (smashLabelContinuous n ⟨retr, continuous_retr⟩).comp
        (smashLabelContinuous n ⟨incl, continuous_incl⟩) = ContinuousMap.id _ :=
      ContinuousMap.ext (congrFun he)
    rw [hcomp]

/-- The radial comparison strictly intertwines complex and circle label powers. -/
theorem analyticSphereRadialPower (n q : ℕ) (x : Smash (Susp ℂˣ) (vMinus ℂˣ) n) :
    analyticSphereRadialEquiv n (smashLabelMap n (fun z : ℂˣ => z ^ q) x) =
      smashLabelMap n (fun z : Circle => z ^ q) (analyticSphereRadialEquiv n x) := by
  change (smashLabelMap n retr ∘ smashLabelMap n (fun z : ℂˣ => z ^ q)) x =
    (smashLabelMap n (fun z : Circle => z ^ q) ∘ smashLabelMap n retr) x
  rw [← smashLabelMap_comp, ← smashLabelMap_comp]
  exact congrArg (fun f : ℂˣ → Circle => smashLabelMap n f x)
    (funext fun z => map_pow retr z q)

end StableAdams.ArithmeticFractureSquare.PointNerve
