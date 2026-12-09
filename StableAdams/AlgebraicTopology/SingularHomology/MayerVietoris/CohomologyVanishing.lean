module

public import StableAdams.AlgebraicTopology.SimplicialSet.Homology.FieldCohomology
import Mathlib.Algebra.Module.StablyFree.Basic
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.Linter.Style
import StableAdams.AlgebraicTopology.SingularHomology.MayerVietoris.HomologyVanishing
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Mayer–Vietoris vanishing in the actual `ConstCoh` model

* **`coh_zero_iff_bd`**: for a chain complex `C` of vector spaces, the dual cohomology `Hdual C n` vanishes
  iff every `n`-cycle is a boundary (through `dualityEquiv` and separation of points by functionals);
* **`constCoh_zero_iff_isZero`**: so `ConstCoh.H k X n = 0` iff `H_n(X; k) = 0` in Mathlib's simplicial homology;
* **`constCoh_sup_eq_zero`**: for subcomplexes `A`, `B` of `K`, if `H^{n+1}(A) = H^{n+1}(B) = 0` and
  `H^n(A ∩ B) = 0` in `ConstCoh`, then `H^{n+1}(A ∪ B) = 0`.
-/

noncomputable section

open CategoryTheory Limits Simplicial StableAdams.ArithmeticFractureSquare.FieldDuality

namespace StableAdams.AlgebraicPermutativeCategories.HigherKilling

universe u

variable {k : Type u} [Field k]

/-- **Dual cohomology vanishes iff every cycle bounds.** -/
theorem coh_zero_iff_bd (C : ChainComplex (ModuleCat.{u} k) ℕ) (n : ℕ) :
    (∀ c : Hdual C n, c = 0) ↔
      ∀ x : C.X n, (C.d n (n - 1)).hom x = 0 → ∃ y : C.X (n + 1), (C.d (n + 1) n).hom y = x := by
  constructor
  · intro h x hx
    have hz : (Submodule.Quotient.mk ⟨x, hx⟩ : StableAdams.ArithmeticFractureSquare.FieldDuality.H C n) = 0 := by
      rw [← Module.forall_dual_apply_eq_zero_iff k]
      intro φ
      obtain ⟨c, rfl⟩ := (dualityEquiv C n).surjective φ
      rw [h c, LinearEquiv.map_zero]; rfl
    rw [Submodule.Quotient.mk_eq_zero, Submodule.mem_comap] at hz
    obtain ⟨y, hy⟩ := hz
    exact ⟨y, hy⟩
  · intro h c
    apply (dualityEquiv C n).injective
    rw [LinearEquiv.map_zero]
    refine LinearMap.ext fun w => ?_
    obtain ⟨⟨x, hx⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ w
    obtain ⟨y, hy⟩ := h x hx
    have : (Submodule.Quotient.mk ⟨x, hx⟩ : StableAdams.ArithmeticFractureSquare.FieldDuality.H C n) = 0 := by
      rw [Submodule.Quotient.mk_eq_zero, Submodule.mem_comap]; exact ⟨y, hy⟩
    rw [LinearMap.zero_apply, this, map_zero]

/-- **`ConstCoh` vanishes exactly when Mathlib's simplicial homology does.** -/
theorem constCoh_zero_iff_isZero (X : SSet.{u}) (n : ℕ) :
    (∀ c : StableAdams.EtaleHomotopyType.ConstCoh.H k X n, c = 0) ↔ IsZero (X.homology (ModuleCat.of k k) n) := by
  rw [bd_iff_isZero]
  exact coh_zero_iff_bd _ n

/-- The simplices of a supremum of subcomplexes. -/
lemma mem_sup_obj {K : SSet.{u}} (A B : K.Subcomplex) {m : SimplexCategoryᵒᵖ} {x : K.obj m} :
    x ∈ (A ⊔ B).obj m ↔ x ∈ A.obj m ∨ x ∈ B.obj m := Iff.rfl

/-- **Mayer–Vietoris vanishing in `ConstCoh`.** -/
theorem constCoh_sup_eq_zero {K : SSet.{u}} (A B : K.Subcomplex) (n : ℕ)
    (hA : ∀ c : StableAdams.EtaleHomotopyType.ConstCoh.H k (A : SSet.{u}) (n + 1), c = 0)
    (hB : ∀ c : StableAdams.EtaleHomotopyType.ConstCoh.H k (B : SSet.{u}) (n + 1), c = 0)
    (hI : ∀ c : StableAdams.EtaleHomotopyType.ConstCoh.H k ((A ⊓ B : K.Subcomplex) : SSet.{u}) n, c = 0) :
    ∀ c : StableAdams.EtaleHomotopyType.ConstCoh.H k ((A ⊔ B : K.Subcomplex) : SSet.{u}) (n + 1), c = 0 := by
  classical
  rw [constCoh_zero_iff_isZero] at hA hB hI ⊢
  rw [bd_iff_isZero]
  intro x hx
  have hcommS := map_comm (R := k) (A ⊔ B)
  -- push the cycle to `K`
  set z := ((SSet.chainComplexMap (A ⊔ B).ι (ModuleCat.of k k)).f (n + 1)).hom x
  have hzS : z ∈ SubCh (A ⊔ B) (n + 1) := map_mem_SubCh (A ⊔ B) (n + 1) x
  have hz : ((Ch k K).d (n + 1) n).hom z = 0 := by
    show ((Ch k K).d (n + 1) (n + 1 - 1)).hom z = 0
    rw [hcommS, hx, map_zero]
  set zA : (Ch k K).X (n + 1) := ofFin k K (n + 1) ((toFin k K (n + 1) z).filter (· ∈ A.obj _))
  set zB : (Ch k K).X (n + 1) := ofFin k K (n + 1) ((toFin k K (n + 1) z).filter (· ∉ A.obj _))
  have hzAB : zA + zB = z := by
    apply toFin_injective k K (n + 1)
    rw [map_add, toFin_ofFin, toFin_ofFin, Finsupp.filter_add_filter_not]
  have hzA : zA ∈ SubCh A (n + 1) := by
    intro y hy
    rw [toFin_ofFin, Finsupp.support_filter, Finset.mem_filter] at hy
    exact hy.2
  have hzB : zB ∈ SubCh B (n + 1) := by
    intro y hy
    rw [toFin_ofFin, Finsupp.support_filter, Finset.mem_filter] at hy
    exact ((mem_sup_obj A B).1 (hzS y hy.1)).resolve_left hy.2
  set d1 := ((Ch k K).d (n + 1) n).hom
  set e := d1 zA
  have hdz : d1 zA + d1 zB = 0 := by rw [← map_add, hzAB]; exact hz
  have heA : e ∈ SubCh A n := d_mem_SubCh A _ _ hzA
  have heB : e ∈ SubCh B n := by
    have : e = -d1 zB := eq_neg_of_add_eq_zero_left hdz
    rw [this]; exact SubCh_neg B n (d_mem_SubCh B _ _ hzB)
  have heI : e ∈ SubCh (A ⊓ B) n := fun y hy => ⟨heA y hy, heB y hy⟩
  have hde : ((Ch k K).d n (n - 1)).hom e = 0 := by
    have := congrArg (fun φ => ModuleCat.Hom.hom φ zA) ((Ch k K).d_comp_d (n + 1) n (n - 1))
    simp only [ModuleCat.hom_comp, LinearMap.coe_comp, Function.comp_apply, ModuleCat.hom_zero,
      LinearMap.zero_apply] at this
    exact this
  obtain ⟨w, hwI, hw⟩ := bd_SubCh (A ⊓ B) n hI heI hde
  have hwA : w ∈ SubCh A (n + 1) := SubCh_mono inf_le_left _ hwI
  have hwB : w ∈ SubCh B (n + 1) := SubCh_mono inf_le_right _ hwI
  have hsq : ∀ c : (Ch k K).X (n + 1), ((Ch k K).d (n + 1) (n + 1 - 1)).hom c = d1 c := fun c => rfl
  obtain ⟨uA, huAm, huA⟩ := bd_SubCh A (n + 1) hA (SubCh_add A _ hzA (SubCh_neg A _ hwA)) (by
    rw [hsq, map_add, map_neg, hw, add_neg_cancel])
  obtain ⟨uB, huBm, huB⟩ := bd_SubCh B (n + 1) hB (SubCh_add B _ hzB hwB) (by
    rw [hsq, map_add, hw, ← neg_eq_of_add_eq_zero_right hdz, neg_add_cancel])
  have huS : uA + uB ∈ SubCh (A ⊔ B) (n + 2) :=
    SubCh_add (A ⊔ B) _ (SubCh_mono le_sup_left _ huAm) (SubCh_mono le_sup_right _ huBm)
  obtain ⟨y, hy⟩ := exists_of_mem_SubCh (A ⊔ B) (n + 2) huS
  refine ⟨y, map_injective (A ⊔ B) (n + 1) ?_⟩
  rw [← hcommS, hy, map_add, huA, huB]
  change _ = z
  rw [← hzAB]
  abel

end StableAdams.AlgebraicPermutativeCategories.HigherKilling
