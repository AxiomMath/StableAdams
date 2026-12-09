module

public import StableAdams.Topology.Sheaves.Cohomology.MayerVietorisConnecting
import Mathlib.Tactic.Lemma
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Restriction of sheaf cohomology classes commutes with postcomposition

For opens `V ≤ U`, restriction of classes in `Ext(ℤ_U, A)` to `V` commutes with postcomposition by
a class in `Ext(A, B)` (`extRes_comp_right`).
-/

noncomputable section

universe u

open CategoryTheory Limits Opposite TopologicalSpace Abelian StableAdams.EtaleHomotopyType.SheafCech

namespace StableAdams.AlgebraicPermutativeCategories.SheafComparison

variable {X Y : TopCat.{u}}

/-- Restriction commutes with postcomposition by an `Ext` class. -/
lemma extRes_comp_right {V U : Opens X} (h : V ≤ U) {A B : Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u}}
    {m k p : ℕ} (c : Ext.{u} (freeOpen U) A m) (β : Ext.{u} A B k) (hp : m + k = p) :
    extRes h (c.comp β hp) = (extRes h c).comp β hp :=
  (Ext.comp_assoc (Ext.mk₀ (freeOpenMap (homOfLE h))) c β (zero_add m) hp (by omega)).symm

variable {S : ShortComplex (Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u})} (hS : S.ShortExact)

variable (f : X ⟶ Y)

end StableAdams.AlgebraicPermutativeCategories.SheafComparison
