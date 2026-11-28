module

public import StableAdams.Topology.Homotopy.Freudenthal.SphereMapSuspension
public import StableAdams.Topology.Homotopy.Freudenthal.PoleCoverSuspension
import all Mathlib.Basic.Real.Basic
import all TauCeti.Topology.Homotopy.GenLoop.Map
import Mathlib.Tactic.TypeStar
import StableAdams.Topology.Homotopy.Freudenthal.Naturality
import StableAdams.Topology.Homotopy.Freudenthal.MeridianHEP
import StableAdams.AlgebraicTopology.Localization.SphereDegreeGenerator.CellularChain.DegreeMapHomology
import StableAdams.Tactic.Extensions

@[expose] public section
open StableAdams.SuspendedPowerMapDegree StableAdams.ArithmeticFractureSquare.Serre StableAdams.ArithmeticFractureSquare.SphereDegreeGen
open TauCeti
namespace StableAdams.PLocalPicardGroup.HomotopyExcision
universe u

private noncomputable def markedEquator (n : ℕ) [NeZero n] : openEquator (G := CubeSphere n) :=
  openEquatorHomeomorph (sphereBase n, midpoint)

private theorem markedEquator_label (n : ℕ) [NeZero n] :
    openEquatorHomotopyEquiv.toFun (markedEquator n) = sphereBase n := by
  change (openEquatorHomeomorph.symm (openEquatorHomeomorph (sphereBase n,midpoint))).1 = _
  rw [Homeomorph.symm_apply_apply]

noncomputable def cubeSphereSuspension (n j : ℕ) [NeZero n] :
    HomotopyGroup (Fin j) (CubeSphere n) (sphereBase n) →
      HomotopyGroup (Fin (j+1)) (CubeSphere (n+1)) (sphereBase (n+1)) :=
  StableAdams.CubicalRelativeHomotopy.HomotopyGroup.map (poleToCubeSphere n)
    (x := (markedEquator n).val) (poleToCubeSphere_baseMeridian n midpoint.val) ∘
    poleCoverSuspension (markedEquator n) j ∘
      Equiv.cast (congrArg (HomotopyGroup (Fin j) (CubeSphere n)) (markedEquator_label n).symm)

theorem cubeSphereSuspension_bijective (n j : ℕ) [NeZero n] (hj : j ≤ 2*n-2) :
    Function.Bijective (cubeSphereSuspension n j) := by
  have h : ∀ y i, i < n → Subsingleton (HomotopyGroup (Fin i) (CubeSphere n) y) := by
    intro y i hi
    let : Subsingleton (HomotopyGroup (Fin i) (CubeSphere n) (sphereBase n)) :=
      subsingleton_homotopyGroup_cubeSphere n i hi
    exact (basepointChange (PathConnectedSpace.somePath (sphereBase n) y) i).surjective.subsingleton
  have weak := isCubicalWeakEquivalence_of_homotopyEquiv (poleToCubeSphere_homotopyEquiv n)
  have hb (y : CubeSphere (n+1)) (he : poleToCubeSphere n (markedEquator n).val = y) :
      Function.Bijective (StableAdams.CubicalRelativeHomotopy.HomotopyGroup.map (N := Fin (j+1)) (poleToCubeSphere n) he) := by
    subst y
    exact weak.2.2 _ _
  exact (hb _ (poleToCubeSphere_baseMeridian n midpoint.val)).comp
    ((freudenthal_suspension_bijective _ _ (Nat.pos_of_ne_zero (NeZero.ne n)) hj h).comp
    (Equiv.cast _).bijective)

private theorem map_cast_source {Y Z : Type*} [TopologicalSpace Y] [TopologicalSpace Z]
    {a b : Y} {c d : Z} (e : a = b) (h : c = d) (f : C(Y,Z)) (hf : f a = c)
    (j : ℕ) (x : HomotopyGroup (Fin j) Y a) :
    StableAdams.CubicalRelativeHomotopy.HomotopyGroup.map f ((congrArg f e.symm).trans (hf.trans h))
      (Equiv.cast (congrArg (HomotopyGroup (Fin j) Y) e) x) =
    Equiv.cast (congrArg (HomotopyGroup (Fin j) Z) h) (StableAdams.CubicalRelativeHomotopy.HomotopyGroup.map f hf x) := by
  subst b; subst d; rfl

private theorem poleNaturalityAt {Y Z : Type u} [TopologicalSpace Y] [TopologicalSpace Z]
    (f : C(Y,Z)) (c : openEquator (G := Y)) (d : openEquator (G := Z))
    (hd : openEquatorLabelMap f c = d) (j : ℕ)
    (x : HomotopyGroup (Fin j) Y (openEquatorHomotopyEquiv.toFun c)) :
    poleCoverSuspension d j (StableAdams.CubicalRelativeHomotopy.HomotopyGroup.map f
      ((openEquatorHomotopyEquiv_label_natural f c).symm.trans (congrArg openEquatorHomotopyEquiv.toFun hd)) x) =
      HomotopyGroup.map (⟨StableAdams.ArithmeticFractureSquare.SuspensionSmash.suspLabelMap f,
        StableAdams.ArithmeticFractureSquare.SuspensionSmash.continuous_suspLabelMap f.continuous⟩ :
          C(StableAdams.ArithmeticFractureSquare.SuspensionSmash.Susp Y,StableAdams.ArithmeticFractureSquare.SuspensionSmash.Susp Z))
        (congrArg Subtype.val hd) (poleCoverSuspension c j x) := by
  subst d
  exact poleCoverSuspension_natural f c j x

open StableAdams.ArithmeticFractureSquare.CompactTest StableAdams.ArithmeticFractureSquare.SuspensionSmash

theorem cubeSphereSuspension_natural {m n : ℕ} [NeZero m] [NeZero n]
    (f : PtMapSet (sphereBase m) (sphereBase n)) (j : ℕ)
    (x : HomotopyGroup (Fin j) (CubeSphere m) (sphereBase m)) :
    cubeSphereSuspension n j (StableAdams.CubicalRelativeHomotopy.HomotopyGroup.map f.val f.property x) =
      StableAdams.CubicalRelativeHomotopy.HomotopyGroup.map (cubeSphereSuspendMap f).val (cubeSphereSuspendMap f).property
        (cubeSphereSuspension m j x) := by
  have hd : openEquatorLabelMap f.val (markedEquator m) = markedEquator n := by
    change openEquatorLabelMap f.val (openEquatorHomeomorph _) = openEquatorHomeomorph _
    rw [openEquatorHomeomorph_natural, f.property]
  let a := Equiv.cast (congrArg (HomotopyGroup (Fin j) (CubeSphere m)) (markedEquator_label m).symm) x
  have h := poleNaturalityAt f.val _ _ hd j a
  have eqn := map_cast_source (markedEquator_label m).symm (markedEquator_label n).symm f.val f.property j x
  unfold cubeSphereSuspension
  dsimp only [Function.comp]
  rw [← eqn]
  apply Eq.trans (congrArg (StableAdams.CubicalRelativeHomotopy.HomotopyGroup.map (poleToCubeSphere n)
    (poleToCubeSphere_baseMeridian n midpoint.val)) h)
  generalize poleCoverSuspension (markedEquator m) j a = v
  induction v using Quotient.inductionOn with | h γ => ?_
  apply congrArg Quotient.mk''
  exact GenLoop.ext _ _ fun t => (cubeSphereSuspendMap_pole f (γ.val t)).symm

end StableAdams.PLocalPicardGroup.HomotopyExcision
