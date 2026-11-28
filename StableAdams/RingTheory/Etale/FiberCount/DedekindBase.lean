module

public import Mathlib.RingTheory.Finiteness.Defs
public import StableAdams.AlgebraicGeometry.Analytification.ComplexPoints.EvaluationTopology
import Mathlib.RingTheory.WittVector.IsPoly
import Mathlib.Tactic.Lemma
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Evaluation on the complex points of a fibre

Let `A` and `C` be `ℂ`-algebras with `C` an `A`-algebra. For a complex point `z` of `A` with maximal
ideal `m_z`, let `F_z = FibPt z` be the complex points of `C` over `z` and `J_z = m_z C`.

* `evFib z : C ⧸ J_z → (F_z → ℂ)`: evaluation at the points of the fibre;
* `surjective_evFib`: it is surjective when `F_z` is finite (Lagrange elements);
* `finite_quot`: `C ⧸ J_z` is finite-dimensional over `ℂ` when `C` is a finite `A`-algebra.
-/

noncomputable section

open Set Polynomial StableAdams.AlgebraicPermutativeCategories TensorProduct

namespace StableAdams.EtaleHomotopyType

namespace Artin

variable {A C : Type} [CommRing A] [Algebra ℂ A] [CommRing C] [Algebra ℂ C] [Algebra A C]
  [IsScalarTower ℂ A C]

/-- The structure map as an algebra map. -/
abbrev φAC (A C : Type) [CommRing A] [Algebra ℂ A] [CommRing C] [Algebra ℂ C] [Algebra A C]
    [IsScalarTower ℂ A C] : A →ₐ[ℂ] C := IsScalarTower.toAlgHom ℂ A C

/-- The complex points of `C` over `z`. -/
abbrev FibPt (z : AffPt A) : Type := {w : AffPt C // AffPt.comap (φAC A C) w = z}

/-- `m_z C`, as an `A`-submodule of `C`. -/
abbrev Jz (z : AffPt A) : Submodule A C := (RingHom.ker z) • (⊤ : Submodule A C)

omit [Algebra ℂ C] [IsScalarTower ℂ A C] in
lemma mem_Jz_iff (z : AffPt A) (c : C) :
    c ∈ Jz (C := C) z ↔ c ∈ (RingHom.ker z).map (algebraMap A C) := by
  rw [Jz, Ideal.smul_top_eq_map]
  rfl

/-- Points of the fibre kill `J_z`. -/
lemma fibPt_kill (z : AffPt A) (w : FibPt (C := C) z) {c : C} (hc : c ∈ Jz (C := C) z) :
    w.1 c = 0 := by
  rw [mem_Jz_iff] at hc
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hc
  · rintro _ ⟨a, ha, rfl⟩
    have h1 : w.1 (algebraMap A C a) = z a := by
      have := congrArg (fun χ : AffPt A => χ a) w.2
      exact this
    rw [h1]; exact ha
  · exact map_zero _
  · intro x y _ _ hx hy; rw [map_add, hx, hy, add_zero]
  · intro a x _ hx; rw [smul_eq_mul, map_mul, hx, mul_zero]

/-- **Evaluation at the fibre**, as a `ℂ`-linear map on `C ⧸ J_z`. -/
def evFib (z : AffPt A) : (C ⧸ Jz (C := C) z) →ₗ[ℂ] (FibPt (C := C) z → ℂ) :=
  (Submodule.liftQ ((Jz (C := C) z).restrictScalars ℂ)
    { toFun := fun c w => w.1 c
      map_add' := fun x y => funext fun w => map_add _ _ _
      map_smul' := fun r x => funext fun w => by simp }
    fun c hc => funext fun w => fibPt_kill z w hc)

lemma evFib_mk (z : AffPt A) (c : C) (w : FibPt (C := C) z) :
    evFib z (Submodule.Quotient.mk c) w = w.1 c := rfl

/-- **Lagrange elements**: evaluation at a finite fibre is surjective. -/
theorem surjective_evFib (z : AffPt A) [Finite (FibPt (C := C) z)] :
    Function.Surjective (evFib (C := C) z) := by
  classical
  have : Fintype (FibPt (C := C) z) := Fintype.ofFinite _
  have hL : ∀ w : FibPt (C := C) z, ∃ ε : C, w.1 ε = 1 ∧ ∀ w' : FibPt (C := C) z, w' ≠ w → w'.1 ε = 0 := by
    intro w
    have hsep : ∀ w' : FibPt (C := C) z, w' ≠ w → ∃ c : C, w.1 c ≠ w'.1 c := by
      intro w' hne
      by_contra h
      push Not at h
      exact hne (Subtype.ext (AlgHom.ext fun c => (h c).symm))
    choose c hc using hsep
    let fac : FibPt (C := C) z → C := fun w' =>
      if h : w' = w then 1 else (c w' h - algebraMap ℂ C (w'.1 (c w' h))) *
        algebraMap ℂ C ((w.1 (c w' h) - w'.1 (c w' h))⁻¹)
    refine ⟨∏ w', fac w', ?_, fun w' hw' => ?_⟩
    · rw [map_prod]
      refine Finset.prod_eq_one fun w' _ => ?_
      simp only [fac]
      split_ifs with h
      · exact map_one _
      · rw [map_mul, map_sub, AlgHom.commutes, AlgHom.commutes, Algebra.algebraMap_self_apply,
          Algebra.algebraMap_self_apply]
        exact mul_inv_cancel₀ (sub_ne_zero.2 (hc w' h))
    · rw [map_prod]
      refine Finset.prod_eq_zero (Finset.mem_univ w') ?_
      simp only [fac, dite_eq_right hw']
      rw [map_mul, map_sub, AlgHom.commutes, Algebra.algebraMap_self_apply, sub_self, zero_mul]
  choose ε hε1 hε0 using hL
  intro f
  refine ⟨Submodule.Quotient.mk (∑ w, f w • ε w), funext fun w' => ?_⟩
  rw [evFib_mk, map_sum]
  rw [Finset.sum_eq_single w']
  · rw [map_smul, hε1, smul_eq_mul, mul_one]
  · intro w _ hw
    rw [map_smul, hε0 w w' hw.symm, smul_zero]
  · intro h; exact absurd (Finset.mem_univ w') h

omit [Algebra ℂ C] [IsScalarTower ℂ A C] in
lemma isMaximal_ker (z : AffPt A) : (RingHom.ker z).IsMaximal :=
  RingHom.ker_isMaximal_of_surjective _ fun c => ⟨algebraMap ℂ A c, by simp⟩

omit [Algebra ℂ C] [IsScalarTower ℂ A C] in
lemma bijective_algebraMap_quot (z : AffPt A) :
    Function.Bijective (algebraMap ℂ (A ⧸ RingHom.ker z)) := by
  have : Nontrivial (A ⧸ RingHom.ker z) := Ideal.Quotient.nontrivial_iff.2 (isMaximal_ker z).ne_top
  refine ⟨(algebraMap ℂ (A ⧸ RingHom.ker z)).injective, fun x => ?_⟩
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
  refine ⟨z a, ?_⟩
  rw [IsScalarTower.algebraMap_apply ℂ A (A ⧸ RingHom.ker z), Ideal.Quotient.algebraMap_eq,
    Ideal.Quotient.eq, RingHom.mem_ker, map_sub, AlgHom.commutes, Algebra.algebraMap_self_apply,
    sub_self]

/-- `A` acts on `C ⧸ m_z C` through `z`. -/
lemma smul_mk_eq (z : AffPt A) (a : A) (c : C) :
    (Submodule.Quotient.mk (a • c) : C ⧸ Jz (C := C) z) = (z a) • Submodule.Quotient.mk c := by
  rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.eq]
  have : a • c - (z a) • c = (a - algebraMap ℂ A (z a)) • c := by
    rw [sub_smul, algebraMap_smul]
  rw [this]
  refine Submodule.smul_mem_smul ?_ Submodule.mem_top
  rw [RingHom.mem_ker, map_sub, AlgHom.commutes, Algebra.algebraMap_self_apply, sub_self]

/-- The fibre is finite-dimensional over `ℂ`. -/
theorem finite_quot [Module.Finite A C] (z : AffPt A) : Module.Finite ℂ (C ⧸ Jz (C := C) z) := by
  classical
  obtain ⟨s, hs⟩ := Module.Finite.fg_top (R := A) (M := C)
  refine ⟨⟨s.image (Submodule.Quotient.mk (p := Jz (C := C) z)), ?_⟩⟩
  rw [eq_top_iff]
  rintro x -
  obtain ⟨c, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  have hc : c ∈ Submodule.span A (s : Set C) := hs ▸ Submodule.mem_top
  refine Submodule.span_induction (p := fun c _ =>
    (Submodule.Quotient.mk c : C ⧸ Jz (C := C) z) ∈
      Submodule.span ℂ ((s.image (Submodule.Quotient.mk (p := Jz (C := C) z)) : Finset _) : Set _))
    ?_ ?_ ?_ ?_ hc
  · intro y hy
    exact Submodule.subset_span (by simpa using ⟨y, hy, rfl⟩)
  · rw [Submodule.Quotient.mk_zero]; exact Submodule.zero_mem _
  · intro x y _ _ hx hy
    rw [Submodule.Quotient.mk_add]; exact Submodule.add_mem _ hx hy
  · intro a x _ hx
    rw [smul_mk_eq]; exact Submodule.smul_mem _ _ hx

end Artin

end StableAdams.EtaleHomotopyType
