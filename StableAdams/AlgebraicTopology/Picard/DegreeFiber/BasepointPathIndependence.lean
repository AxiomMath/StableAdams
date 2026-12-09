module

public import StableAdams.Topology.Homotopy.HomotopyGroup.BasepointChange
public import StableAdams.Topology.Homotopy.HSpaceAction
public import StableAdams.AlgebraicTopology.Picard.DegreeFiber.Basic
public import StableAdams.AlgebraicTopology.Picard.Core.LocalizationComparison
public import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Basepoint path independence in the Picard degree fibre

The realization of the Picard core maps to the ordinary loop space of the first spectrum level.
Right translation moves any loop to the constant component, where the H-space action is trivial.
Transporting this fact through the actual degree-fibre comparison checks the Picard chart
against the specified-edge chart used in the comparison in Kitchloo, proof of Theorem 5.12.
-/

open scoped unitInterval Topology Topology.Homotopy
open StableAdams.ArithmeticFractureSquare.Serre StableAdams.ArithmeticFractureSquare.CompactTest TauCeti
open StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.RelativeCategoryHammocks.LoopWeak
open StableAdams.ArithmeticFractureSquare.ClassicalAdams.Stable

noncomputable section
namespace StableAdams.PLocalStableAdamsConjecture

universe u v

private theorem basepointChange_eq_transport {X : Type u} [TopologicalSpace X]
    {x y : X} (δ : Path x y) (n : ℕ) (a : HomotopyGroup (Fin n) X x) :
    basepointChange δ n a = homotopyGroupTransport δ a := by
  induction a using Quotient.inductionOn with
  | h γ =>
    obtain ⟨L, hL⟩ := exists_isPathLift δ γ
    let H : GenLoop.HomotopyAlong δ γ (pathEnd δ hL) :=
      { toFun := fun tz => L (tz.2, tz.1)
        continuous_toFun := L.continuous.comp continuous_swap
        map_zero_left := hL.1
        map_one_left := fun _ => rfl
        map_boundary := fun t z hz => hL.2 z hz t }
    rw [basepointChange_mk _ _ hL, homotopyGroupTransport_mk]
    exact Quotient.sound H.homotopic_transport

private theorem basepointChange_eq_of_trivialLoop {X : Type u} [TopologicalSpace X]
    {x y : X} (n : ℕ) (δ ε : Path x y)
    (h : ∀ (ℓ : Path x x) a, basepointChange ℓ n a = a)
    (a : HomotopyGroup (Fin n) X x) : basepointChange δ n a = basepointChange ε n a := by
  have h' := h (δ.trans ε.symm) a
  rw [basepointChange_trans, Equiv.trans_apply, ← basepointChange_symm] at h'
  exact (Equiv.symm_apply_eq _).mp h'

private theorem basepointChange_loop_of_transport {X : Type u} [TopologicalSpace X]
    {x y : X} (δ : Path x y) (n : ℕ)
    (h : ∀ (ℓ : Path y y) a, basepointChange ℓ n a = a)
    (ℓ : Path x x) (a : HomotopyGroup (Fin n) X x) : basepointChange ℓ n a = a := by
  have h' := h ((δ.symm.trans ℓ).trans δ) (basepointChange δ n a)
  rw [basepointChange_trans, basepointChange_trans, Equiv.trans_apply, Equiv.trans_apply,
    ← basepointChange_symm, Equiv.symm_apply_apply] at h'
  exact (basepointChange δ n).injective h'

private theorem basepointChange_loop_of_map {X : Type u} {Y : Type v}
    [TopologicalSpace X] [TopologicalSpace Y] (f : C(X, Y)) (x : X) (n : ℕ)
    (hinj : Function.Injective (StableAdams.CubicalRelativeHomotopy.HomotopyGroup.map (N := Fin n) f (rfl : f x = f x)))
    (h : ∀ (ℓ : Path (f x) (f x)) a, basepointChange ℓ n a = a)
    (ℓ : Path x x) (a : HomotopyGroup (Fin n) X x) : basepointChange ℓ n a = a := by
  apply hinj
  rw [← basepointChange_map, h]

private theorem basepointChange_loop_path_refl {X : Type u} [TopologicalSpace X] (x : X)
    (n : ℕ) (ℓ : Path (Path.refl x) (Path.refl x)) (a : HomotopyGroup (Fin n) (Path x x) (Path.refl x)) :
    basepointChange ℓ n a = a := by
  rw [basepointChange_eq_transport]
  have h := loop_smul_eq (FundamentalGroup.fromPath ⟦ℓ⟧) a
  exact (fundamentalGroup_smul_mk ℓ a).symm.trans h

private theorem basepointChange_loop_path {X : Type u} [TopologicalSpace X] {x : X}
    (α : Path x x) (n : ℕ) (ℓ : Path α α) (a : HomotopyGroup (Fin (n + 1)) (Path x x) α) :
    basepointChange ℓ (n + 1) a = a := by
  let f : C(Path x x, Path x x) := transR α.symm
  have hf := (isWeakHomotopyEquivalence_transR (x := x) α.symm).2 n α
  obtain ⟨H⟩ := Path.Homotopic.trans_symm α
  let ht : Path (f α) (Path.refl x) :=
    ⟨⟨H.eval, Path.continuous_uncurry_iff.1 H.continuous⟩, H.eval_zero, H.eval_one⟩
  exact basepointChange_loop_of_map f α (n + 1) hf.injective
    (basepointChange_loop_of_transport ht (n + 1) (basepointChange_loop_path_refl x (n + 1))) ℓ a

open CategoryTheory Simplicial Opposite
open StableAdams.GammaSpaceHomotopyTheory.RealizationPiZero
open StableAdams.EvenPicardSpectrum.MayRectification StableAdams.McDuffSegalGroupCompletion

open StableAdams.SectionedFibrationClassification.Core StableAdams.SectionedFibrationClassification.QCat StableAdams.PLocalStableAdamsConjecture.CoreLMap
open StableAdams.AlgebraicPermutativeCategories.SimplicialSymmetricSpectra StableAdams.SectionedFibrationClassification.SymSp StableAdams.SmashingLocalization
open StableAdams.ConnectiveComplexKTheory.SymStab StableAdams.PicardFundamentalGroup

private abbrev degreeCoreVertex (p : ℕ) [Fact p.Prime] (d : ℤ)
    (x : (originalPicardCoreDegreeFiber p d) _⦋0⦌) :=
  (toLL p).app _ ((originalPicardCoreDegreeFiberInclusion p d).app _ x)

attribute [local instance] symSimplicial

end StableAdams.PLocalStableAdamsConjecture
