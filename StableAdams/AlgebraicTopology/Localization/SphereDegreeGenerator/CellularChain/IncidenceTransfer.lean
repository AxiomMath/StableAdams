module

public import StableAdams.AlgebraicTopology.Localization.SphereDegreeGenerator.CellularChain.CharacteristicMaps
public import StableAdams.AlgebraicTopology.CellularHomology.BaseChange
import Mathlib.CategoryTheory.EffectiveEpi.Comp
import Mathlib.CategoryTheory.ExtremalEpi
import Mathlib.RingTheory.WittVector.IsPoly
import Mathlib.Tactic.Polynomial.Basic
import Mathlib.Tactic.ReduceModChar
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Transferring a cellular incidence number from `ℤ` to every ring

Supporting API for the degree computation of the cellular differential of `j_{s,n,k}`.

* `isIso_cellClass`: with a single `n`-cell, the cell class `M ⟶ Hₙ(Xⁿ, Xⁿ⁻¹; M)` is an
  isomorphism for every coefficient module `M`;
* `exists_incidence_of_isIso_Zu`: if the integral cellular differential between two single-cell
  degrees is an isomorphism, it is `±1` on the cell classes;
* `incidence_transfer`: an integral incidence relation `[χ₂] ↦ c [χ₁]` holds with coefficients in
  every commutative ring `R`, provided `diskUnit R (n + 1) = diskUnit R n`
  (`b_cellClass`, from `b_diskClass`).
-/

open CategoryTheory Limits Topology TauCeti
open StableAdams.ArithmeticFractureSquare.IntegralCoeff StableAdams.ArithmeticFractureSquare.CellularBaseChange

noncomputable section

universe u

namespace StableAdams.ArithmeticFractureSquare.SphereDegreeGen

section Generic

variable {X : Type u} [TopologicalSpace X] [T2Space X] {D : Set X} (C : Set X) [RelCWComplex C D]

/-- The cell class as an inverse identification, for any coefficient module. -/
theorem uniqueIso_inv_eq_cellClass' (R : Type u) [CommRing R] (M : ModuleCat.{u} R) (n : ℕ)
    [Unique (RelCWComplex.cell C n)] :
    (CellularSingular.cellularChainGroupFinsuppIso C R M n ≪≫
        (Finsupp.uniqueLinearEquiv R M (default : RelCWComplex.cell C n)).toModuleIso).inv =
      cellClass C M n default := by
  rw [cellClass, charPair, ← CellularSingular.lsingle_comp_cellularChainGroupFinsuppIso_inv,
    Iso.trans_inv]
  congr 1

instance isIso_cellClass (R : Type u) [CommRing R] (M : ModuleCat.{u} R) (n : ℕ)
    [Unique (RelCWComplex.cell C n)] : IsIso (cellClass C M n default) := by
  rw [← uniqueIso_inv_eq_cellClass' C R M n]
  infer_instance

/-- An automorphism of `ULift ℤ` is `±1`. -/
theorem eq_units_of_isIso_Zu (φ : Zu.{u} ⟶ Zu.{u}) [IsIso φ] :
    φ = 𝟙 _ ∨ φ = -𝟙 _ := by
  have key : ∀ ψ : Zu.{u} ⟶ Zu.{u}, ψ = (ψ.hom (ULift.up 1)).down • 𝟙 _ := by
    intro ψ
    ext ⟨z⟩
    have : (ULift.up z : ULift.{u} ℤ) = z • (ULift.up 1 : ULift.{u} ℤ) := by
      ext; simp
    rw [this, map_zsmul]
    simp [mul_comm]
  have e1 : φ.hom (ULift.up 1) = (φ.hom (ULift.up 1)).down • (ULift.up 1 : ULift.{u} ℤ) := by
    ext; simp
  have h2 : (inv φ).hom (φ.hom (ULift.up 1)) = ULift.up 1 := by
    rw [← ModuleCat.comp_apply, IsIso.hom_inv_id]
    rfl
  rw [e1, map_zsmul] at h2
  have hac : (φ.hom (ULift.up 1)).down * ((inv φ).hom (ULift.up 1)).down = 1 := by
    have := congrArg ULift.down h2
    simpa using this
  rcases Int.eq_one_or_neg_one_of_mul_eq_one hac with h | h
  · left; exact (key φ).trans (by rw [h, one_smul])
  · right; exact (key φ).trans (by rw [h, neg_smul, one_smul])

end Generic

section Integral

variable {X : Type} [TopologicalSpace X] [T2Space X] {D : Set X} (C : Set X) [RelCWComplex C D]

/-- **An integral cellular differential that is an isomorphism is `±1` on cell classes.** -/
theorem exists_incidence_of_isIso_Zu (n : ℕ) [Unique (RelCWComplex.cell C n)]
    [Unique (RelCWComplex.cell C (n + 1))] (h : IsIso (cellularDifferential C Zu.{0} n)) :
    ∃ ε : ℤ, (ε = 1 ∨ ε = -1) ∧
      cellClass C Zu.{0} (n + 1) default ≫ cellularDifferential C Zu.{0} n =
        ε • cellClass C Zu.{0} n default := by
  have := isIso_cellClass C ℤ Zu.{0} n
  have := isIso_cellClass C ℤ Zu.{0} (n + 1)
  let φ := cellClass C Zu.{0} (n + 1) default ≫ cellularDifferential C Zu.{0} n ≫
    inv (cellClass C Zu.{0} n default)
  have hφ : cellClass C Zu.{0} (n + 1) default ≫ cellularDifferential C Zu.{0} n =
      φ ≫ cellClass C Zu.{0} n default := by
    simp [φ]
  have : IsIso φ := by dsimp [φ]; infer_instance
  rcases eq_units_of_isIso_Zu φ with h1 | h1
  · exact ⟨1, Or.inl rfl, by rw [hφ, h1, Category.id_comp, one_smul]⟩
  · exact ⟨-1, Or.inr rfl, by rw [hφ, h1, Preadditive.neg_comp, Category.id_comp, neg_smul,
      one_smul]⟩

end Integral

section Generic

variable {X : Type u} [TopologicalSpace X] [T2Space X] {D : Set X} (C : Set X) [RelCWComplex C D]

variable (R : Type u) [CommRing R]

theorem b_cellClass (n : ℕ) (j : RelCWComplex.cell C n) :
    (tensR R).map (cellClass C Zu.{u} n j) ≫ bCell C R n =
      (eR R).hom ≫ diskUnit R n ≫ cellClass C (ModuleCat.of R R) n j :=
  b_diskClass R n (charPair C n j)

/-- **Transfer of an incidence relation from `ℤ` to `R`.** -/
theorem incidence_transfer (n : ℕ) (j₁ : RelCWComplex.cell C n)
    (j₂ : RelCWComplex.cell C (n + 1)) (c : ℤ)
    (h : cellClass C Zu.{u} (n + 1) j₂ ≫ cellularDifferential C Zu.{u} n =
      c • cellClass C Zu.{u} n j₁)
    (hu : diskUnit R (n + 1) = diskUnit R n) :
    cellClass C (ModuleCat.of R R) (n + 1) j₂ ≫ cellularDifferential C (ModuleCat.of R R) n =
      c • cellClass C (ModuleCat.of R R) n j₁ := by
  have key : (eR R).hom ≫ diskUnit R n ≫ (cellClass C (ModuleCat.of R R) (n + 1) j₂ ≫
      cellularDifferential C (ModuleCat.of R R) n) =
        (eR R).hom ≫ diskUnit R n ≫ (c • cellClass C (ModuleCat.of R R) n j₁) := by
    have e₂ := b_cellClass C R (n + 1) j₂
    have e₁ := b_cellClass C R n j₁
    rw [hu] at e₂
    have hd := bCell_comm C R n
    calc (eR R).hom ≫ diskUnit R n ≫ (cellClass C (ModuleCat.of R R) (n + 1) j₂ ≫
          cellularDifferential C (ModuleCat.of R R) n)
        = (tensR R).map (cellClass C Zu.{u} (n + 1) j₂) ≫ bCell C R (n + 1) ≫
            cellularDifferential C (ModuleCat.of R R) n := by
          rw [← reassoc_of% e₂]
      _ = (tensR R).map (cellClass C Zu.{u} (n + 1) j₂ ≫ cellularDifferential C Zu.{u} n) ≫
            bCell C R n := by
          rw [← hd, Functor.map_comp, Category.assoc]
      _ = c • ((tensR R).map (cellClass C Zu.{u} n j₁) ≫ bCell C R n) := by
          rw [h, Functor.map_zsmul, Linear.smul_comp]
      _ = _ := by
          rw [e₁, Linear.comp_smul, Linear.comp_smul]
  have : IsIso (diskUnit R n) := isIso_diskUnit R n
  exact (cancel_epi (diskUnit R n)).1 ((cancel_epi (eR R).hom).1 key)

end Generic

end StableAdams.ArithmeticFractureSquare.SphereDegreeGen
