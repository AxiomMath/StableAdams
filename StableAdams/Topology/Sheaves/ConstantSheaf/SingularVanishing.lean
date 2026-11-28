/-
Copyright (c) 2026 AxiomMath. All rights reserved.
-/
module

public import StableAdams.Topology.Sheaves.ConstantSheaf.ComplexPointsComparisonPullback
public import StableAdams.Topology.Sheaves.DirectImage.BaseChangeVanishing
import Mathlib.Tactic.Lemma
import StableAdams.Topology.Sheaves.ConstantSheaf.SingularRestriction
import StableAdams.Topology.Sheaves.Cohomology.GlobalClassPullbackComp
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Sheaf killing of constant-coefficient classes is singular killing

For finite-type complex algebras `A`, `B`, a continuous `g : AffPt B ⟶ AffPt A` and a global constant-coefficient
class `x ∈ Ext^{n+1}(ℤ, k)` on `AffPt A`:

* **`pullTop_const_eq_zero_iff`**: `pullTop g x = 0` iff the singular class `affPtConstExtEquivSucc x` dies along
  `g`, i.e. `Hmap (Sing g) (affPtConstExtEquivSucc x) = 0`.

The proof combines the naturality `affPtConstExtEquivSucc_pull`, `isIso_cPull` and `comp_iso_eq_zero_iff`/`pullTop_eq_zero_iff`.
-/

noncomputable section

open CategoryTheory Limits Opposite TopologicalSpace Abelian StableAdams.EtaleHomotopyType StableAdams.EtaleHomotopyType.SheafCech
  StableAdams.EtaleHomotopyType.FiniteAnalytic StableAdams.AlgebraicPermutativeCategories StableAdams.AlgebraicPermutativeCategories.SheafComparison

namespace StableAdams.EtaleHomotopyType.ConstructibleEffacement

variable (k : Type) [Field k] {A B : Type} [CommRing A] [Algebra ℂ A] [Algebra.FiniteType ℂ A]
  [CommRing B] [Algebra ℂ B] [Algebra.FiniteType ℂ B] (g : TopCat.of (AffPt B) ⟶ TopCat.of (AffPt A))

/-- `cTransfer` vanishes iff the plain pullback does. -/
lemma cTransfer_eq_zero_iff (U : Opens (TopCat.of (AffPt A))) (n : ℕ) (x : Ext.{0} (freeOpen U) (kX k A) n) :
    cTransfer k g U n x = 0 ↔ x.mapExactFunctor (oPull g) = 0 := by
  have := isIso_cPull k g
  exact comp_iso_eq_zero_iff (freePullOpenIso g U).symm (asIso (cPull k g)) _

/-- **Sheaf killing of a global constant-coefficient class is singular killing.** -/
theorem pullTop_const_eq_zero_iff (n : ℕ) (x : Ext.{0} (topFree (TopCat.of (AffPt A))) (kX k A) (n + 1)) :
    pullTop g x = 0 ↔
      ConstCoh.Hmap k (TopCat.toSSet.map (restrMap g ⊤)) (n + 1) (affPtConstExtEquivSucc k ⊤ n x) = 0 := by
  rw [pullTop_eq_zero_iff, ← cTransfer_eq_zero_iff k g ⊤ (n + 1) x, ← affPtConstExtEquivSucc_pull k g ⊤ n x]
  constructor
  · intro h
    rw [h, map_zero]
  · intro h
    exact (affPtConstExtEquivSucc k ((Opens.map g).obj ⊤) n).injective (h.trans (map_zero _).symm)

end StableAdams.EtaleHomotopyType.ConstructibleEffacement
