module

public import Mathlib.Topology.Homotopy.HSpaces
import all TauCeti.AlgebraicTopology.Cohomology.Kronecker
import all TauCeti.Topology.PathSpace.Moore
import all TauCeti.Algebra.Homology.Kronecker
public import StableAdams.AlgebraicTopology.Cohomology.Cup.KroneckerPairing
import Mathlib.Algebra.Category.ModuleCat.Algebra
import Mathlib.Combinatorics.Quiver.ReflQuiver
import Mathlib.RingTheory.WittVector.IsPoly
import Mathlib.Tactic.ReduceModChar
import StableAdams.Algebra.Category.ModuleCat.InjectiveOverRat
import StableAdams.AlgebraicTopology.Cohomology.Cup.PrimitivePowers
import TauCeti.AlgebraicTopology.Cohomology.HomotopyInvariance
import TauCeti.AlgebraicTopology.Singular.Contractible
import StableAdams.Tactic.Extensions

@[expose] public section

set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory
open TauCeti
noncomputable section

namespace StableAdams.OddSphereHomotopyType.Rational.Cohomology

def push {X Y : TopCat.{0}} (f : X ⟶ Y) (n : ℕ) : HQ X n ⟶ HQ Y n :=
  ((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℚ) n).obj QObj).map f

theorem pairing_push {X Y : TopCat.{0}} (f : X ⟶ Y) {n : ℕ}
    (a : H Y n) (z : HQ X n) :
    pairing a (push f n z) = pairing (pullback f n a) z :=
  (ConcreteCategory.congr_hom (TopCat.singularKronecker_naturality
    (R := QObj) (M := QObj) f ℚ n a) z).symm

theorem eq_of_pullback_eq_of_span {A B C : TopCat.{0}}
    (f : A ⟶ C) (g : B ⟶ C) (n : ℕ)
    (hspan : Function.Surjective
      (fun p : HQ A n × HQ B n => push f n p.1 + push g n p.2))
    (a b : H C n) (hf : pullback f n a = pullback f n b)
    (hg : pullback g n a = pullback g n b) : a = b := by
  let : CategoryTheory.Injective QObj := module_injective _
  apply (C.singularKroneckerEquiv (R := QObj) (M := QObj) ℚ n).injective
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro z
  obtain ⟨⟨x,y⟩, rfl⟩ := hspan z
  change pairing a (push f n x + push g n y) = pairing b (push f n x + push g n y)
  change (C.singularKronecker ℚ n a) (push f n x + push g n y) =
    (C.singularKronecker ℚ n b) (push f n x + push g n y)
  erw [map_add, map_add]
  change pairing a (push f n x) + pairing a (push g n y) =
    pairing b (push f n x) + pairing b (push g n y)
  rw [pairing_push, pairing_push, pairing_push, pairing_push, hf, hg]

theorem point_cohomology_subsingleton (n : ℕ) (hn : n ≠ 0) :
    Subsingleton (H (TopCat.of PUnit.{1}) n) := by
  let : CategoryTheory.Injective QObj := module_injective _
  have hz := isZero_singularHomologyFunctor_of_contractibleSpace QObj
    (TopCat.of PUnit.{1}) hn
  let e := (TopCat.of PUnit.{1}).singularKroneckerEquiv (R := QObj) (M := QObj) ℚ n
  have : Subsingleton (((AlgebraicTopology.singularHomologyFunctor
    (ModuleCat.{0} ℚ) n).obj QObj).obj (TopCat.of PUnit.{1}) ⟶ QObj) :=
    ⟨fun f g => (hz.eq_of_src f g)⟩
  exact e.injective.subsingleton

theorem pullback_const_zero {X Y : TopCat.{0}} (y : Y) (n : ℕ) (hn : n ≠ 0)
    (a : H Y n) :
    pullback (TopCat.ofHom (ContinuousMap.const X y)) n a = 0 := by
  let f : X ⟶ TopCat.of PUnit.{1} := TopCat.ofHom (ContinuousMap.const X PUnit.unit)
  let g : TopCat.of PUnit.{1} ⟶ Y := TopCat.ofHom (ContinuousMap.const PUnit y)
  have h : TopCat.ofHom (ContinuousMap.const X y) = f ≫ g := rfl
  rw [h, pullback_comp]
  have : Subsingleton (H (TopCat.of PUnit.{1}) n) := point_cohomology_subsingleton n hn
  rw [Subsingleton.elim (pullback g n a) 0, map_zero]

def axisLeft {X : Type} [TopologicalSpace X] (e : X) :
    TopCat.of X ⟶ TopCat.of X ⊗ TopCat.of X :=
  TopCat.ofHom ((ContinuousMap.id X).prodMk (ContinuousMap.const X e))

def axisRight {X : Type} [TopologicalSpace X] (e : X) :
    TopCat.of X ⟶ TopCat.of X ⊗ TopCat.of X :=
  TopCat.ofHom ((ContinuousMap.const X e).prodMk (ContinuousMap.id X))

theorem hspace_primitive {X : Type} [TopologicalSpace X] [h : HSpace X]
    (n : ℕ) (hn : n ≠ 0)
    (hspan : Function.Surjective (fun p : HQ (TopCat.of X) n × HQ (TopCat.of X) n =>
      push (axisLeft h.e) n p.1 + push (axisRight h.e) n p.2))
    (a : H (TopCat.of X) n) :
    pullback (TopCat.ofHom h.hmul) n a =
      pullback (fst (TopCat.of X) (TopCat.of X)) n a +
        pullback (snd (TopCat.of X) (TopCat.of X)) n a := by
  apply eq_of_pullback_eq_of_span (axisLeft h.e) (axisRight h.e) n hspan
  · erw [← pullback_comp, map_add, ← pullback_comp, ← pullback_comp]
    change pullback (TopCat.ofHom (h.hmul.comp
      ((ContinuousMap.id X).prodMk (ContinuousMap.const X h.e)))) n a =
      pullback (𝟙 (TopCat.of X)) n a +
        pullback (TopCat.ofHom (ContinuousMap.const X h.e)) n a
    have hh := TopCat.Homotopy.congr_singularCohomologyMap
      (f := TopCat.ofHom (h.hmul.comp ((ContinuousMap.id X).prodMk
        (ContinuousMap.const X h.e)))) (g := 𝟙 (TopCat.of X)) h.hmulE.1 QObj ℚ QObj n
    change pullback _ n = pullback (𝟙 (TopCat.of X)) n at hh
    rw [hh, pullback_const_zero (X := TopCat.of X) (Y := TopCat.of X) h.e n hn, add_zero]
  · erw [← pullback_comp, map_add, ← pullback_comp, ← pullback_comp]
    change pullback (TopCat.ofHom (h.hmul.comp
      ((ContinuousMap.const X h.e).prodMk (ContinuousMap.id X)))) n a =
      pullback (TopCat.ofHom (ContinuousMap.const X h.e)) n a +
        pullback (𝟙 (TopCat.of X)) n a
    have hh := TopCat.Homotopy.congr_singularCohomologyMap
      (f := TopCat.ofHom (h.hmul.comp ((ContinuousMap.const X h.e).prodMk
        (ContinuousMap.id X)))) (g := 𝟙 (TopCat.of X)) h.eHmul.1 QObj ℚ QObj n
    change pullback _ n = pullback (𝟙 (TopCat.of X)) n at hh
    rw [hh, pullback_const_zero (X := TopCat.of X) (Y := TopCat.of X) h.e n hn, zero_add]

end StableAdams.OddSphereHomotopyType.Rational.Cohomology
