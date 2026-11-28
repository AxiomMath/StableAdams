module

public import StableAdams.AlgebraicTopology.Spectra.Sequential.OmegaSpectrum.Positive.ZeroSpaceComponents
public import StableAdams.AlgebraicTopology.GammaSpace.GroupCompletion.PiZero.UnitHom
import Mathlib.Tactic.Lemma
import StableAdams.AlgebraicTopology.GammaSpace.SegalSpectrum.PositiveOmegaSpectrum
import StableAdams.AlgebraicTopology.GammaSpace.Special.EckmannHilton
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# `G_A^s` is grouplike for every special `A`

With no
grouplikeness hypothesis on `A`: for a special Γ-space `A` (any universe) the special Γ-space
`G_A^s : S ↦ (Q ∇ A_S)₀` is grouplike (`GAs_isGrouplike`).

Route. Put `E_n = ∇(A_𝐧)`, a positive `Ω`-spectrum (`A_𝐧` is special, BF Theorem 4.2). By
`piZero_qZero_equiv`, `π₀ G_A^s(𝐧) = π₀ (Q E_n)₀ ≃ π₁(|(E_n)₁|, *)`, naturally in maps of
positive `Ω`-spectra and carrying the basepoint component to `1`. The Segal projections and the
fold of `G_A^s` are `(Q ∇ A_f)₀` for `f = pᵢ, fold`, so under these bijections they become the
group homomorphisms `π₁(|∇(A_f)₁|)`. `isGrouplike_of_groups` (Eckmann–Hilton) concludes.
-/

open CategoryTheory Limits Opposite Simplicial
open scoped Topology.Homotopy

universe u

noncomputable section

namespace StableAdams.GammaSpaceHomotopyTheory.ComponentMonoidGroupCompletion

open StableAdams.GammaSpaceHomotopyTheory.SegalSpectrification StableAdams.GammaSpaceHomotopyTheory.SegalSpectrification.CoherentGamma StableAdams.GammaSpaceHomotopyTheory.ParametrizedSpectrification StableAdams.GammaSpaceHomotopyTheory.SpectrificationSegalCondition
  Spectrum PtSSet

variable (A : GammaSpace.{u}) (hA : A.IsSpecial)

/-- The spectrum `∇(A_𝐧)`. -/
abbrev nE (n : ℕ) : Spectrum.{u} := nablaFunctor.obj (shift A (FinPt.of n))

lemma nE_isPositiveOmega (A : GammaSpace.{u}) (hA : A.IsSpecial) (n : ℕ) : IsPositiveOmegaSpectrum (nE A n) :=
  nabla_isPositiveOmegaSpectrum _ (shift_isSpecial A hA _)

/-- The group `π₁(|∇(A_𝐧)₁|, *)`. -/
abbrev nG (n : ℕ) : Type u :=
  HomotopyGroup (Fin 1) (|toSSet.obj ((nE A n).E 1)|) ((nE A n).rb 1)

/-- **`π₀ G_A^s(𝐧) ≃ π₁(|∇(A_𝐧)₁|, *)`.** -/
def gasPiZeroEquiv (n : ℕ) : (lev (gasSp A hA) n).π₀ ≃ nG A n :=
  piZero_qZero_equiv (nE A n) (nE_isPositiveOmega A hA n)

lemma gasPiZeroEquiv_one : gasPiZeroEquiv A hA 1 1 = 1 :=
  piZero_qZero_equiv_one (nE A 1) (nE_isPositiveOmega A hA 1)

/-- The homomorphism `π₁(|∇(A_f)₁|)` of a based map `f : 𝐦 ⟶ 𝐧`. -/
def gasHom {m n : ℕ} (f : FinPt.of m ⟶ FinPt.of n) : nG A m →* nG A n :=
  hgHom (rl (nablaFunctor.map (shiftMap A f)) 1) (rl_pt (nablaFunctor.map (shiftMap A f)) 1)

/-- **Naturality**: `π₀ G_A^s(f)` is `π₁(|∇(A_f)₁|)` under `gasPiZeroEquiv`. -/
theorem gasPiZeroEquiv_naturality {m n : ℕ} (f : FinPt.of m ⟶ FinPt.of n)
    (c : (lev (gasSp A hA) m).π₀) :
    gasPiZeroEquiv A hA n (SSet.mapπ₀ (toSSet.map ((gasSp A hA).obj.obj.map f)) c) =
      gasHom A f (gasPiZeroEquiv A hA m c) :=
  piZero_qZero_equiv_naturality (nE_isPositiveOmega A hA m) (nE_isPositiveOmega A hA n)
    (nablaFunctor.map (shiftMap A f)) c

/-- **`G_A^s` is grouplike for every special `A`.** -/
theorem GAs_isGrouplike (A : GammaSpace.{u}) (hA : A.IsSpecial) :
    CoherentGamma.IsGrouplike (gasSp A hA) :=
  isGrouplike_of_groups (gasSp A hA) (gasPiZeroEquiv A hA 1) (gasPiZeroEquiv A hA 2)
    (gasPiZeroEquiv_one A hA) (fun i => gasHom A (FinPt.proj 2 i)) (gasHom A (FinPt.fold 2))
    (fun i u => gasPiZeroEquiv_naturality A hA (FinPt.proj 2 i) u)
    (fun u => gasPiZeroEquiv_naturality A hA (FinPt.fold 2) u)

end StableAdams.GammaSpaceHomotopyTheory.ComponentMonoidGroupCompletion
