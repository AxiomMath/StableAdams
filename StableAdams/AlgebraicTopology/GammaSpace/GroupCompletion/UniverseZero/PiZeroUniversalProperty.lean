module

public import StableAdams.AlgebraicTopology.GammaSpace.SegalSpectrum.EdgeLoop
public import StableAdams.AlgebraicTopology.GammaSpace.Spectrification.Grouplike
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar
import StableAdams.AlgebraicTopology.GammaSpace.Special.EckmannHilton
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Ingredients for the group completion `π₀ A(𝟏) → π₀ G_A^s(𝟏)`

For a special Γ-space `A`, the monoid homomorphism
`unitPi0Hom A hA : π₀ A(𝟏) →* π₀ G_A^s(𝟏)` is initial among monoid homomorphisms from `π₀ A(𝟏)`
to abelian groups (`unitPi0Hom_groupCompletion`): every `f : π₀ A(𝟏) →* G` factors uniquely.
This file contains inputs of the uniqueness half:

* `gasPiZeroMulEquiv`: the identification `π₀ G_A^s(𝟏) ≃* π₁(|∇(A_𝟏)₁|, *)` is multiplicative
  (`gasPiZeroEquiv_mul`);
* `piZeroToPiOne_eq_edgeLoop`: the `π₁`-class of a vertex of `∇(B)₀` is the edge loop of its
  structure edge (through `realLoop_eq`; `hgFG` compares the cubical `π₁` with the fundamental
  group at an equal basepoint);
* `smashRightInv`: the inverse of `smashRight 𝟏 𝟏 1` (`smashRightInv_comp`).

No comparison of homology group completions is claimed.
-/

open CategoryTheory Simplicial Opposite
open scoped Topology.Homotopy

universe u

noncomputable section

namespace StableAdams.GammaSpaceHomotopyTheory.ComponentMonoidGroupCompletion

open StableAdams.GammaSpaceHomotopyTheory.SegalSpectrification StableAdams.GammaSpaceHomotopyTheory.SegalSpectrification.CoherentGamma StableAdams.GammaSpaceHomotopyTheory.ParametrizedSpectrification StableAdams.GammaSpaceHomotopyTheory.SpectrificationSegalCondition
  PtSSet Spectrum RealizationPiZero StableAdams.GammaSpaceHomotopyTheory.ComponentMonoidGroupCompletion.EdgePath StableAdams.GammaSpaceHomotopyTheory.ComponentMonoidGroupCompletion.NablaEdge
  StableAdams.GammaSpaceHomotopyTheory.RelativeCategoryHammocks.LoopWeak

/-! ### (R5a) is multiplicative -/

theorem gasPiZeroEquiv_mul (A : GammaSpace.{u}) (hA : A.IsSpecial)
    (a b : (lev (gasSp A hA) 1).π₀) :
    gasPiZeroEquiv A hA 1 (a * b) = gasPiZeroEquiv A hA 1 a * gasPiZeroEquiv A hA 1 b := by
  set e₁ := gasPiZeroEquiv A hA 1
  set e₂ := gasPiZeroEquiv A hA 2
  have hφ : ∀ (i : Fin 2) u, e₁ (SSet.mapπ₀ (projMap (gasSp A hA) i) u) =
      gasHom A (FinPt.proj 2 i) (e₂ u) := fun i u =>
    gasPiZeroEquiv_naturality A hA (FinPt.proj 2 i) u
  have hψ : ∀ u, e₁ (SSet.mapπ₀ (mulMap (gasSp A hA)) u) = gasHom A (FinPt.fold 2) (e₂ u) :=
    fun u => gasPiZeroEquiv_naturality A hA (FinPt.fold 2) u
  have h1 : e₁ 1 = 1 := gasPiZeroEquiv_one A hA
  have h := pMul_eq_of_hom (gasSp A hA) (fun a b => e₁.symm (e₁ a * e₁ b))
    (fun u v => e₂.symm (e₂ u * e₂ v))
    (fun a => by rw [h1, one_mul, Equiv.symm_apply_apply])
    (fun a => by rw [h1, mul_one, Equiv.symm_apply_apply])
    (fun i u v => by
      apply e₁.injective
      rw [hφ, Equiv.apply_symm_apply, Equiv.apply_symm_apply, map_mul, hφ, hφ])
    (fun u v => by
      apply e₁.injective
      rw [hψ, Equiv.apply_symm_apply, Equiv.apply_symm_apply, map_mul, hψ, hψ]) a b
  rw [h, Equiv.apply_symm_apply]

/-- **(R5a) as a group isomorphism** `π₀ G_A^s(𝟏) ≃* π₁(|∇(A_𝟏)₁|, *)`. -/
def gasPiZeroMulEquiv (A : GammaSpace.{u}) (hA : A.IsSpecial) : (lev (gasSp A hA) 1).π₀ ≃* nG A 1 :=
  MulEquiv.mk' (gasPiZeroEquiv A hA 1) (gasPiZeroEquiv_mul A hA)

/-! ### Cubical `π₁` versus the fundamental group at an equal basepoint -/

/-- `π₁` (cubical) at `y` versus the fundamental group at `y' = y`. -/
def hgFG {T : Type*} [TopologicalSpace T] {y y' : T} (h : y = y') :
    HomotopyGroup (Fin 1) T y ≃* FundamentalGroup T y' :=
  h ▸ HomotopyGroup.pi1MulEquivFundamentalGroup

lemma hgFG_mk {T : Type*} [TopologicalSpace T] {y y' : T} (h : y = y') (γ : Path y y) :
    hgFG h (unitFinEquiv y (pathComponentsEquiv y (ZerothHomotopy.mk γ))) =
      .of (pc (γ.cast h.symm h.symm)) := by
  subst h
  rfl

/-! ### The image of the unit consists of structure-edge loops -/

lemma piZero_qZero_equiv_unit (E : Spectrum.{u}) (hE : IsPositiveOmegaSpectrum E)
    (c : (toSSet.obj (E.E 0)).π₀) :
    piZero_qZero_equiv E hE (SSet.mapπ₀ (toSSet.map ((qu E).f 0)) c) = piZeroToPiOne E c := by
  apply (unitPiOne_bijective E hE).injective
  rw [unitPiOne_piZero_qZero_equiv]
  exact piZeroToPiOne_naturality (qu E) c

lemma rb_eq (B : GammaSpace.{u}) : (nablaFunctor.obj B).rb 1 = vertex (x1 B) :=
  (vertex_pt0 _).symm

/-- **The `π₁`-class of a vertex of `∇(B)₀` is the edge loop of its structure edge.** -/
theorem piZeroToPiOne_eq_edgeLoop (B : GammaSpace.{u})
    (v : (toSSet.obj ((nablaFunctor.obj B).E 0)) _⦋0⦌) :
    hgFG (rb_eq B) (piZeroToPiOne (nablaFunctor.obj B) (SSet.π₀.mk v)) =
      edgeLoop (x1_unique B) (structEdge B v) := by
  change hgFG (rb_eq B) (unitFinEquiv _ (pathComponentsEquiv _
    (ZerothHomotopy.mk ((nablaFunctor.obj B).realLoop 0 (vertex v))))) = _
  rw [hgFG_mk]
  unfold edgeLoop
  refine congrArg (fun p : Path (vertex (x1 B)) (vertex (x1 B)) => End.of (pc p))
    (Path.ext (funext fun t => ?_))
  change (nablaFunctor.obj B).realLoop 0 (vertex v) t = simplex (structEdge B v) (segP 0 1 t)
  rw [realLoop_eq]
  have : (![0, 1] : Fin 2 → Fin 2) = id := by
    funext k; fin_cases k <;> rfl
  rw [segP_apply, this, stdSimplex.map_id_apply]

/-- The inverse of `smashRight 𝟏 𝟏 1`. -/
def smashRightInv : FinPt.of (1 * 1) ⟶ FinPt.of 1 := ⟨fun j => j, rfl⟩

lemma smashRightInv_comp :
    smashRightInv ≫ FinPt.smashRight (FinPt.of 1) (FinPt.of 1) 1 = 𝟙 _ :=
  FinPt.hom_ext fun j => by fin_cases j <;> decide

end StableAdams.GammaSpaceHomotopyTheory.ComponentMonoidGroupCompletion
