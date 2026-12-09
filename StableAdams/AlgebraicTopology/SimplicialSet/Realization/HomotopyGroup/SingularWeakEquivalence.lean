module

public import StableAdams.AlgebraicTopology.SimplicialSet.Realization.HomotopyGroup.KanComplex
public import StableAdams.AlgebraicTopology.Completion.Rational.Basic
import all Mathlib.AlgebraicTopology.SingularSet
import all Mathlib.Basic.Real.Basic
import all TauCeti.Topology.Homotopy.GenLoop.Map
public import TauCeti.Topology.Homotopy.HomotopyGroup.WeakHomotopyEquivalence
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar
import StableAdams.AlgebraicTopology.ModelCategory.KanQuillen.ModelStructure
import StableAdams.AlgebraicTopology.SimplicialSet.Realization.PiZero
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Topological glue for the Eilenberg–Mac Lane bridge

* `isWeakHomotopyEquivalence_of_continuousMap`: the Tau Ceti predicate
  `ContinuousMap.IsWeakHomotopyEquivalence` implies the `StableAdams.GammaSpaceHomotopyTheory` one.
* `isWeakEquivalence_toSSet_map`: `Sing` sends weak homotopy equivalences to weak equivalences of
  simplicial sets (through the counit `|Sing Y| → Y`, a weak homotopy equivalence).
* `isRatHomologyEquiv_*`: two-out-of-three for rational homology equivalences; weak equivalences
  and `Sing` of homotopic maps.
* `realPt`, `realPiMulEquiv`, `pathConnectedSpace_realization`: homotopy groups and path
  components of the realization `|K|` of a Kan complex at the realized vertex.
-/

open CategoryTheory Simplicial
open scoped Topology.Homotopy

universe u

noncomputable section

namespace StableAdams.ArithmeticFractureSquare.BKCompleteness

open StableAdams.ArithmeticFractureSquare.BKRational

/-! ### Weak homotopy equivalences -/

section Weak

variable {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]

lemma homotopyGroupMap_eq_map (N : Type*) (f : C(X, Y)) (x : X) :
    StableAdams.GammaSpaceHomotopyTheory.homotopyGroupMap N f x = HomotopyGroup.map (N := N) f rfl := by
  funext a
  induction a using Quotient.inductionOn
  exact rfl

/-- **The Tau Ceti weak homotopy equivalences are `StableAdams.GammaSpaceHomotopyTheory` weak homotopy equivalences.** -/
theorem isWeakHomotopyEquivalence_of_continuousMap {f : C(X, Y)}
    (hf : f.IsWeakHomotopyEquivalence) : StableAdams.GammaSpaceHomotopyTheory.IsWeakHomotopyEquivalence f := by
  refine ⟨⟨fun a b h => ?_, fun b => ?_⟩, fun n x => ?_⟩
  · induction a with | mk a => ?_
    induction b with | mk b => ?_
    have hj : Joined (f a) (f b) := Quotient.exact h
    exact Quotient.sound (hf.joined_iff.1 hj)
  · induction b with | mk y => ?_
    obtain ⟨x, hx⟩ := hf.exists_joined y
    exact ⟨.mk x, ZerothHomotopy.sound hx.somePath⟩
  · rw [homotopyGroupMap_eq_map]
    exact hf.bijective (n + 1) x

end Weak

/-- **`Sing` preserves weak homotopy equivalences.** -/
theorem isWeakEquivalence_toSSet_map {X Y : TopCat.{u}} (f : X ⟶ Y)
    (hf : StableAdams.GammaSpaceHomotopyTheory.IsWeakHomotopyEquivalence f.hom) :
    StableAdams.GammaSpaceHomotopyTheory.SSetW.IsWeakEquivalence (TopCat.toSSet.map f) := by
  unfold StableAdams.GammaSpaceHomotopyTheory.SSetW.IsWeakEquivalence
  have hn := sSetTopAdj.counit.naturality f
  have h : StableAdams.GammaSpaceHomotopyTheory.IsWeakHomotopyEquivalence
      ((sSetTopAdj.counit.app Y).hom.comp (SSet.toTop.map (TopCat.toSSet.map f)).hom) := by
    rw [← TopCat.hom_comp]
    erw [hn]
    rw [TopCat.hom_comp]
    exact hf.comp (StableAdams.GammaSpaceHomotopyTheory.KanQuillen.isWeakHomotopyEquivalence_counit X)
  exact StableAdams.GammaSpaceHomotopyTheory.IsWeakHomotopyEquivalence.of_comp_left
    (StableAdams.GammaSpaceHomotopyTheory.KanQuillen.isWeakHomotopyEquivalence_counit Y) h

/-- `Sing` of a Tau Ceti weak homotopy equivalence. -/
theorem isWeakEquivalence_toSSet_map' {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    (f : C(X, Y)) (hf : f.IsWeakHomotopyEquivalence) :
    StableAdams.GammaSpaceHomotopyTheory.SSetW.IsWeakEquivalence
      (TopCat.toSSet.map (TopCat.ofHom f : TopCat.of X ⟶ TopCat.of Y)) :=
  isWeakEquivalence_toSSet_map _ (isWeakHomotopyEquivalence_of_continuousMap hf)

/-! ### Rational homology equivalences -/

section RatHomology

variable {A B C : SSet.{u}}

lemma isRatHomologyEquiv_comp {f : A ⟶ B} {g : B ⟶ C} (hf : IsRatHomologyEquiv f)
    (hg : IsRatHomologyEquiv g) : IsRatHomologyEquiv (f ≫ g) := fun n => by
  have := hf n
  have := hg n
  rw [SSet.homologyMap_comp]
  infer_instance

lemma isRatHomologyEquiv_of_comp_left {f : A ⟶ B} {g : B ⟶ C} (hg : IsRatHomologyEquiv g)
    (hfg : IsRatHomologyEquiv (f ≫ g)) : IsRatHomologyEquiv f := fun n => by
  have := hg n
  have := hfg n
  rw [SSet.homologyMap_comp] at this
  exact IsIso.of_isIso_comp_right _ (SSet.homologyMap g QMod.{u} n)

lemma isRatHomologyEquiv_of_comp_right {f : A ⟶ B} {g : B ⟶ C} (hf : IsRatHomologyEquiv f)
    (hfg : IsRatHomologyEquiv (f ≫ g)) : IsRatHomologyEquiv g := fun n => by
  have := hf n
  have := hfg n
  rw [SSet.homologyMap_comp] at this
  exact IsIso.of_isIso_comp_left (SSet.homologyMap f QMod.{u} n) _

end RatHomology

/-! ### The realization of a Kan complex -/

section Realization

open StableAdams.ArithmeticFractureSquare.SimplicialModel.KanCubical

variable (K : SSet.{u}) [SSet.KanComplex K] (x : K _⦋0⦌)

/-- The point of `|K|` at which `kanCubicalMulEquivBaseline` is based. -/
abbrev realPt : SSet.toTop.obj K := StableAdams.GammaSpaceHomotopyTheory.Models.theta.hom.app K (basePt K x)

/-- `π_{n+1}(K, x) ≃* π_{n+1}(|K|, x)`. -/
abbrev realPiMulEquiv (n : ℕ) :
    StableAdams.GammaSpaceHomotopyTheory.KanCx.π K (n + 1) x ≃* HomotopyGroup (Fin (n + 1)) (SSet.toTop.obj K) (realPt K x) :=
  kanCubicalMulEquivBaseline K x n

variable {K}

omit [SSet.KanComplex K] in
/-- The realization of a simplicial set with a vertex and one component is path connected. -/
theorem pathConnectedSpace_realization (x : K _⦋0⦌) (h : Subsingleton (SSet.π₀ K)) :
    PathConnectedSpace (SSet.toTop.obj K) := by
  rw [pathConnectedSpace_iff_zerothHomotopy]
  exact ⟨⟨ZerothHomotopy.mk (StableAdams.GammaSpaceHomotopyTheory.RealizationPiZero.vertex x)⟩,
    (StableAdams.GammaSpaceHomotopyTheory.piZeroRealizationEquiv K).injective.subsingleton⟩

lemma subsingleton_homotopyGroup_zero_of_pathConnected {T : Type*} [TopologicalSpace T]
    [PathConnectedSpace T] (t : T) : Subsingleton (HomotopyGroup (Fin 0) T t) := by
  have : Subsingleton (ZerothHomotopy T) :=
    (pathConnectedSpace_iff_zerothHomotopy.1 inferInstance).2
  exact (homotopyGroupEquivZerothHomotopyOfIsEmpty (Fin 0) t).injective.subsingleton

end Realization

end StableAdams.ArithmeticFractureSquare.BKCompleteness
