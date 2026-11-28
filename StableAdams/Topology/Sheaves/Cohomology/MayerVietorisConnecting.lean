module

public import StableAdams.Topology.Sheaves.Cohomology.FlasqueAcyclic
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Restriction of sections and of sheaf cohomology classes

For an abelian sheaf `F` and opens `V ≤ U`: restriction of sections of `F` from `U` to `V`
(`secRes`), and restriction `Ext^m(ℤ_U, F) → Ext^m(ℤ_V, F)` by precomposition with `ℤ_V ⟶ ℤ_U`
(`extRes`).
-/

noncomputable section

universe u

open CategoryTheory Limits Opposite TopologicalSpace Abelian StableAdams.EtaleHomotopyType.SheafCech

namespace StableAdams.AlgebraicPermutativeCategories.SheafComparison

variable {X : TopCat.{u}}

/-- Restriction of sections along `V ≤ U`. -/
abbrev secRes (F : Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u}) {V U : Opens X} (h : V ≤ U)
    (s : F.obj.obj (op U)) : F.obj.obj (op V) := F.obj.map (homOfLE h).op s

variable (R : CochainComplex (Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u}) ℕ)
  (hfl : ∀ p, TopCat.Sheaf.IsFlasque (C := AddCommGrpCat.{u}) (R.X p))

variable {R} {F : Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u}} (η : F ⟶ R.X 0)
  (wη : η ≫ R.d 0 1 = 0) (hη : Mono η) (hex₀ : (ShortComplex.mk η (R.d 0 1) wη).Exact)
  (hex : ∀ n, (ShortComplex.mk (R.d n (n + 1)) (R.d (n + 1) (n + 2))
      (HomologicalComplex.d_comp_d _ _ _ _)).Exact)

/-- Restriction of `Ext` classes along `V ≤ U`. -/
abbrev extRes {V U : Opens X} (h : V ≤ U) {m : ℕ} (x : Ext.{u} (freeOpen U) F m) : Ext.{u} (freeOpen V) F m :=
  (Ext.mk₀ (freeOpenMap (homOfLE h))).comp x (zero_add _)

end StableAdams.AlgebraicPermutativeCategories.SheafComparison
