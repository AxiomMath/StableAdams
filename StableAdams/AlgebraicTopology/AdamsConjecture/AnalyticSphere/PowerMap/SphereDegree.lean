module

public import StableAdams.AlgebraicTopology.AdamsConjecture.AnalyticSphere.PowerMap.RadialComparison
public import StableAdams.AlgebraicTopology.AdamsConjecture.AdamsOperation.FieldPoints.TopologicalSpherePower
public import StableAdams.AlgebraicTopology.SingularHomology.Smash.Product
public import StableAdams.AlgebraicTopology.SimplicialObject.GeometricRealization.Coend.Basic
public import TauCeti.AlgebraicTopology.Singular.ModuleChains.Basic
import Mathlib.Algebra.Module.StablyFree.Basic
import StableAdams.AlgebraicTopology.AdamsConjecture.AnalyticSphere.PowerMap.SmashPowerHomeomorph
import StableAdams.AlgebraicTopology.AdamsConjecture.SuspensionSmash.CircleSmashPower
import StableAdams.AlgebraicTopology.AdamsConjecture.SuspensionSmash.BlockDecomposition
import StableAdams.AlgebraicTopology.AdamsConjecture.SuspensionSmash.Collars
import StableAdams.AlgebraicTopology.SingularHomology.Smash.TopDegree
import StableAdams.AlgebraicTopology.SingularHomology.Degree.CirclePower
import StableAdams.AlgebraicTopology.SingularHomology.Degree.SmashPowerOne
import StableAdams.AlgebraicTopology.SingularHomology.Degree.Semiconjugacy
import StableAdams.AlgebraicTopology.SingularHomology.Degree.SuspensionSecondHomology
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The power degree on the literal positive analytic sphere

The circle power has degree `q` in dimension two. The actual pointed smash
coordinates multiply this scalar at each rank. The result is transported
along the radial equivalence and the realization homeomorphism.
-/

open CategoryTheory AlgebraicTopology TauCeti
open StableAdams.GammaSpaceHomotopyTheory.OperadicCoendMonad.SmashCoh StableAdams.ArithmeticFractureSquare.SmashHomologyInputs
open StableAdams.ArithmeticFractureSquare.SuspensionSmash StableAdams.ArithmeticFractureSquare.TeichFrob StableAdams.SuspendedPowerMapDegree StableAdams.SimplicialSpaceRealization Topology

noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace StableAdams.ArithmeticFractureSquare.SuspensionSmash

private def circlePower (q : ℕ) : C(Circle, Circle) :=
  ⟨fun z => z ^ q, continuous_pow q⟩

/-- Raise each circle label in the finite suspension smash to the power `q`. -/
def circleSmashPower (n q : ℕ) :
    C(Smash (Susp Circle) (vMinus Circle) n, Smash (Susp Circle) (vMinus Circle) n) :=
  smashLabelContinuous n (circlePower q)

private theorem suspensionCirclePower_homology (q : ℕ)
    (z : H (ModuleCat.of ℤ ℤ) (TopCat.of (Susp Circle)) 2) :
    ContinuousMap.singularHomologyMap ℤ 2 (suspContinuousMap (circlePower q)) z = q • z := by
  let e := suspensionSecondHomologyIso (G := Circle)
  apply (ConcreteCategory.bijective_of_isIso e.hom).injective
  have h := ConcreteCategory.congr_hom
    (suspensionSecondHomologyIso_naturality (circlePower q)) z
  change ContinuousMap.singularHomologyMap ℤ 1 (circlePower q) (e.hom z) =
    e.hom (ContinuousMap.singularHomologyMap ℤ 2 (suspContinuousMap (circlePower q)) z) at h
  change _ = e.hom (q • z)
  exact h.symm.trans ((circle_power_homology q (e.hom z)).trans
    (map_nsmul e.hom.hom q z).symm)

private theorem oneSmashPower_homology (q : ℕ) :
    Hmap (ModuleCat.of ℤ ℤ) (TopCat.ofHom (circleSmashPower 1 q)) 2 = q • 𝟙 _ := by
  apply ConcreteCategory.hom_ext
  intro z
  exact homology_scalar_of_semiconjugacy
    (oneSmashHomeomorph (vMinus Circle)).toHomotopyEquiv (circleSmashPower 1 q)
    (suspContinuousMap (circlePower q))
    (ContinuousMap.ext (oneSmashProjection_label_natural (circlePower q)))
    2 q (suspensionCirclePower_homology q) z

/-- The labelled circle power in positive rank `n` has scalar `q ^ n` on
integral homology in degree `2 * n`. -/
theorem circleSmashPower_homology (n q : ℕ) (hn : 0 < n) :
    Hmap (ModuleCat.of ℤ ℤ) (TopCat.ofHom (circleSmashPower n q)) (2 * n) =
      q ^ n • 𝟙 _ := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  clear hn
  induction m with
  | zero => simpa only [Nat.zero_add, Nat.mul_one, pow_one] using oneSmashPower_homology q
  | succ m ih =>
    let A : PSpace := ⟨Smash (Susp Circle) (vMinus Circle) (m + 1), Smash.base _ _ _⟩
    let B : PSpace := ⟨Smash (Susp Circle) (vMinus Circle) 1, Smash.base _ _ _⟩
    have : ∀ j, Module.Free ℤ (H (ModuleCat.of ℤ ℤ) (TopCat.of A.X) j) :=
      circleSuspensionSmash_homology_free (Nat.succ_pos m)
    have : ∀ j, Module.Free ℤ (H (ModuleCat.of ℤ ℤ) (TopCat.of B.X) j) :=
      circleSuspensionSmash_homology_free Nat.one_pos
    let f := circleSmashPower (m + 1) q
    let g := circleSmashPower 1 q
    have hf : f A.pt = A.pt := smashLabelMap_base _ _
    have hg : g B.pt = B.pt := smashLabelMap_base _ _
    let h := BinarySmashRelativeHomology.smashMap (A := A) (B := B) (A' := A) (B' := B) f g hf hg
    have hh : Hmap (ModuleCat.of ℤ ℤ) (TopCat.ofHom h) (2 * (m + 1) + 2) =
        (q ^ (m + 1) * q) • 𝟙 _ :=
      BinarySmashRelativeHomology.homologyMap_smash_top_nsmul (A := A) (B := B) f g hf hg
        (isClosedHEP_base Circle (m + 1)) (isClosedHEP_base Circle 1)
        (2 * (m + 1)) 2 (q ^ (m + 1)) q (by omega) (by decide)
        (fun _ => circleSuspensionSmash_homology_above (Nat.succ_pos m))
        (fun _ => circleSuspensionSmash_homology_above Nat.one_pos) ih (oneSmashPower_homology q)
    have hd : 2 * (m + 1 + 1) = 2 * (m + 1) + 2 := by omega
    rw [hd, pow_succ q (m + 1)]
    apply ConcreteCategory.hom_ext
    intro z
    exact homology_scalar_of_semiconjugacy
      (compactSmashBlockHomeomorph (Y := Susp Circle) (y := vMinus Circle)
        (Nat.succ_pos m) Nat.one_pos).toHomotopyEquiv (circleSmashPower (m + 1 + 1) q) h
      (ContinuousMap.ext (compactSmashBlockHomeomorph_label (Nat.succ_pos m) Nat.one_pos
        (circlePower q))) (2 * (m + 1) + 2) (q ^ (m + 1) * q)
      (fun w => ConcreteCategory.congr_hom hh w) z

end StableAdams.ArithmeticFractureSquare.SuspensionSmash

namespace StableAdams.ArithmeticFractureSquare.PointNerve


/-- The actual realized analytic power in rank `m + 1` has integral degree
`q ^ (m + 1)`. -/
theorem powTopSK_krealization_homology (m q : ℕ)
    (z : H (ModuleCat.of ℤ ℤ) (TopCat.of (Qk (sphTop (m + 1)))) (2 * (m + 1))) :
    ContinuousMap.singularHomologyMap ℤ (2 * (m + 1)) (kmap (powTopSK q (m + 1))) z =
      q ^ (m + 1) • z := by
  let e := (analyticSphereKPowerHomeomorph m).toHomotopyEquiv.trans
    (analyticSphereRadialEquiv (m + 1))
  have he (x : Qk (sphTop (m + 1))) :
      e (kmap (powTopSK q (m + 1)) x) = circleSmashPower (m + 1) q (e x) := by
    change analyticSphereRadialEquiv (m + 1)
      (analyticSphereKPowerHomeomorph m (kmap (powTopSK q (m + 1)) x)) = _
    rw [analyticSphereKPowerHomeomorph_natural, analyticSphereRadialPower]
    rfl
  exact homology_scalar_of_semiconjugacy e (kmap (powTopSK q (m + 1)))
    (circleSmashPower (m + 1) q) (ContinuousMap.ext he) (2 * (m + 1)) (q ^ (m + 1))
    (fun w => ConcreteCategory.congr_hom (circleSmashPower_homology (m + 1) q
      (Nat.succ_pos m)) w) z

end StableAdams.ArithmeticFractureSquare.PointNerve
