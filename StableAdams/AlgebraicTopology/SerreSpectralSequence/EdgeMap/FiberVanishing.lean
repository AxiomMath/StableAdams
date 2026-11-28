module

public import StableAdams.AlgebraicTopology.SerreSpectralSequence.EdgeMap.BottomRow
import Mathlib.Tactic.Lemma
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The bottom-row edge of a Kan fibration of simplicial sets

Let `p : X ⟶ Y` be a Kan fibration of simplicial sets and `R` a commutative ring. For the base
skeletal filtration `F_a N_*(X; R)` (`baseFiltration p R`) and its homology filtration
`F_a H_n(X; R)` (`FH`):

* `FH_eq_of_E_zero`: in any first-quadrant filtered complex, if the first page `E¹_{a,n}`
  vanishes (`a ≥ 0`), then `F_a H_n = F_{a-1} H_n`;
* `E_zero_of_fibre_vanish`: `E¹_{a,a+b}(p) = 0` as soon as `H_b` of every vertex fibre vanishes
  (`firstPageGradedHomologyEquiv`);
* `ker_projHmap`: the simplicial bottom-row edge: if every vertex fibre has `H_0 = R`, the kernel of
  `p_* : H_n(X; R) ⟶ H_n(Y; R)` is `F_{n-1} H_n(X; R)`.

No connectivity of the base is assumed.
-/

open CategoryTheory Simplicial HomotopicalAlgebra

universe u

noncomputable section

namespace StableAdams.ArithmeticFractureSquare.BKCompleteness.ProConvergence

open SSet.modelCategoryQuillen StableAdams.GammaSpaceHomotopyTheory.KanQuillen StableAdams.ArithmeticFractureSquare.SimplicialFiltration
  StableAdams.ArithmeticFractureSquare.SimplicialModel StableAdams.ArithmeticFractureSquare.FilteredSpectral StableAdams.ArithmeticFractureSquare.SerreSS
  StableAdams.ArithmeticFractureSquare.FieldDuality

section Generic

variable {R : Type u} [Ring R] {C : ChainComplex (ModuleCat.{u} R) ℕ} (Fl : Filtration C)

/-- **A vanishing first page collapses one step of the homology filtration.** -/
theorem FH_eq_of_E_zero (hF : FirstQuadrant Fl) {a : ℤ} (ha : 0 ≤ a) {n : ℕ}
    (h : ∀ e : E Fl 0 a n, e = 0) : FH Fl a n = FH Fl (a - 1) n := by
  have hE := E_eq_zero_of_le (Fl := Fl) (Nat.zero_le (a.toNat + n + 1)) h
  let e := convergenceEquiv Fl hF (a.toNat + n + 1) a n (by omega) (by omega)
  refine le_antisymm (fun x hx => ?_) (FH_mono (by omega) n)
  have h0 : (Submodule.Quotient.mk ⟨x, hx⟩ : SubQuot (FH Fl a n) (FH Fl (a - 1) n)) = 0 := by
    apply e.symm.injective
    rw [map_zero]
    exact hE _
  rw [Submodule.Quotient.mk_eq_zero, Submodule.mem_comap] at h0
  exact h0

end Generic

variable (R : Type u) [CommRing R] {X Y : SSet.{u}} (p : X ⟶ Y) [Fibration p]

/-- `E¹_{a,a+b}(p) = 0` when `H_b` of every vertex fibre vanishes. -/
theorem E_zero_of_fibre_vanish (a b : ℕ)
    (hb : ∀ y : Y _⦋0⦌, Subsingleton (NH R b (fibre p y : SSet.{u}))) :
    ∀ e : E (baseFiltration p R) 0 (a : ℤ) (a + b), e = 0 := by
  classical
  intro e
  apply (firstPageGradedHomologyEquiv p R a b).injective
  rw [map_zero]
  have : ∀ σ : Y.nonDegenerate a, Subsingleton
      (((fibre p (vertex0 σ.1) : SSet.{u}).normalizedChainComplex
        (ModuleCat.of R R)).homology b) := fun σ => hb (vertex0 σ.1)
  exact Subsingleton.elim _ _

omit [Fibration p] in
lemma projHom_w : p ≫ 𝟙 Y = p ≫ 𝟙 Y := rfl

omit [Fibration p] in
/-- The projection `p` as a filtered chain map to the skeletal filtration of `N_*(Y)`. -/
abbrev projHom : FilteredHom (baseFiltration p R) (baseFiltration (𝟙 Y) R) :=
  baseFilteredHom R p (𝟙 Y) p (𝟙 Y) (projHom_w p)

/-- The simplicial bottom-row comparison `E²_{n,0}(p) ⟶ H_n(Y; R)` is bijective when every
vertex fibre has `H_0 = R`. -/
theorem projBottomRow_bijective
    (hF : ∀ y : Y _⦋0⦌, IsIso (εN R (fibre p y : SSet.{u}))) (n : ℕ) :
    Function.Bijective ((projHom R p).bottomRowMap (baseFiltration_firstQuadrant _ R)
      (rowConcentrated_id R) n) := by
  have hE := Emap_one_bijective_of_coef R p (𝟙 Y) p (projHom_w p) n 0 fun a σ => by
    have := hF (vertex0 σ.1)
    exact (ConcreteCategory.isIso_iff_bijective _).1 (isIso_nH_zero R _)
  exact (rowEquiv (baseFiltration_firstQuadrant (𝟙 Y) R) (rowConcentrated_id (Y := Y) R)
    n).bijective.comp hE

/-- **Simplicial bottom-row edge**: `ker (p_* : H_n(X) ⟶ H_n(Y)) = F_{n-1} H_n(X)`. -/
theorem ker_projHmap (hF : ∀ y : Y _⦋0⦌, IsIso (εN R (fibre p y : SSet.{u}))) (n : ℕ) :
    LinearMap.ker ((projHom R p).Hmap n) = FH (baseFiltration p R) ((n : ℤ) - 1) n :=
  ((projHom R p).rowConcentrated_range_ker' (baseFiltration_firstQuadrant p R)
    (baseFiltration_firstQuadrant _ R) (rowConcentrated_id R) n
    (projBottomRow_bijective R p hF n)).2

end StableAdams.ArithmeticFractureSquare.BKCompleteness.ProConvergence
