/-
Copyright (c) 2026 AxiomMath. All rights reserved.
-/
module

public import Mathlib.RingTheory.Henselian
public import StableAdams.RingTheory.Henselian.StrictHenselization.EtaleNeighbourhood
import Mathlib.RingTheory.TotallySplit
import Mathlib.RingTheory.WittVector.IsPoly
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar
import StableAdams.RingTheory.Henselian.FiniteDecomposition
import StableAdams.RingTheory.Henselian.StrictHenselization.SectionDescent
import StableAdams.RingTheory.Henselian.StrictHenselization.StrictlyHenselian
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Lifting idempotents modulo an ideal, over henselian bases and their pointed étale neighbourhoods

* **`exists_idem_lift_of_henselian`**: let `R` be a henselian local ring and `B` a finite `R`-algebra. Every
  idempotent of `B ⧸ I` lifts to an idempotent of `B`. `B` is a finite product of local rings (`exists_decomposition`), and an idempotent of a quotient of a local ring is `0` or `1`.
-/

noncomputable section

namespace StableAdams.EtaleHomotopyType.ConstructibleEffacement

/-- An idempotent of a local ring is `0` or `1`. -/
lemma idem_eq_zero_or_one_of_isLocalRing {Q : Type*} [CommRing Q] [IsLocalRing Q] {x : Q}
    (hx : IsIdempotentElem x) : x = 0 ∨ x = 1 := by
  have h0 : x * (1 - x) = 0 := by rw [mul_sub, mul_one, hx.eq, sub_self]
  rcases IsLocalRing.isUnit_or_isUnit_one_sub_self x with hu | hu
  · right
    have : 1 - x = 0 := (hu.mul_right_eq_zero).1 h0
    exact (sub_eq_zero.1 this).symm
  · left
    exact (hu.mul_left_eq_zero).1 h0

/-- **Idempotents of `B ⧸ I` lift to idempotents of `B`** for `B` finite over a henselian local ring. -/
theorem exists_idem_lift_of_henselian (R : Type) [CommRing R] [HenselianLocalRing R] (B : Type) [CommRing B]
    [Algebra R B] [Module.Finite R B] (I : Ideal B) (c : B) (hc : c * c - c ∈ I) :
    ∃ η : B, IsIdempotentElem η ∧ η - c ∈ I := by
  classical
  obtain ⟨m, e, he, hloc⟩ := exists_decomposition R B
  let J : Fin m → Ideal B := fun i => I ⊔ Ideal.span {1 - e i}
  have hcase : ∀ i, Ideal.Quotient.mk (J i) c = 1 ∨ Ideal.Quotient.mk (J i) c = 0 := fun i => by
    by_cases hnt : Nontrivial (B ⧸ J i)
    · have hle : Ideal.span {1 - e i} ≤ J i := le_sup_right
      have : IsLocalRing (B ⧸ J i) := by
        have := hloc i
        exact IsLocalRing.of_surjective' (Ideal.Quotient.factor hle) (Ideal.Quotient.factor_surjective hle)
      have hid : IsIdempotentElem (Ideal.Quotient.mk (J i) c) := by
        change _ * _ = _
        rw [← map_mul, ← sub_eq_zero, ← map_sub, Ideal.Quotient.eq_zero_iff_mem]
        exact le_sup_left (a := I) hc
      rcases idem_eq_zero_or_one_of_isLocalRing hid with h | h
      · exact Or.inr h
      · exact Or.inl h
    · left
      rw [not_nontrivial_iff_subsingleton] at hnt
      exact Subsingleton.elim _ _
  let T : Finset (Fin m) := Finset.univ.filter fun i => Ideal.Quotient.mk (J i) c = 1
  refine ⟨∑ i ∈ T, e i, he.toOrthogonalIdempotents.isIdempotentElem_sum, ?_⟩
  have hc' : c = ∑ i, c * e i := by rw [← Finset.mul_sum, he.complete, mul_one]
  have hkey : ∀ i, (if i ∈ T then e i else 0) - c * e i ∈ I := fun i => by
    have hJ : ∀ x : B, Ideal.Quotient.mk (J i) x = 0 → x * e i ∈ I := fun x hx => by
      rw [Ideal.Quotient.eq_zero_iff_mem] at hx
      obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 hx
      obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton'.1 hb
      have : r * (1 - e i) * e i = 0 := by
        rw [mul_assoc, sub_mul, one_mul, (he.idem i).eq, sub_self, mul_zero]
      rw [add_mul, this, add_zero]
      exact I.mul_mem_right _ ha
    by_cases hi : i ∈ T
    · simp only [hi, ↓reduceIte]
      have h1 : Ideal.Quotient.mk (J i) (1 - c) = 0 := by
        rw [map_sub, map_one, (Finset.mem_filter.1 hi).2, sub_self]
      have := hJ _ h1
      rw [sub_mul, one_mul] at this
      exact this
    · simp only [hi, ↓reduceIte, zero_sub]
      have h0 : Ideal.Quotient.mk (J i) c = 0 :=
        (hcase i).resolve_left fun h => hi (Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩)
      exact I.neg_mem_iff.2 (hJ c h0)
  have hsum : ∑ i ∈ T, e i - c = ∑ i, ((if i ∈ T then e i else 0) - c * e i) := by
    rw [Finset.sum_sub_distrib, ← hc', Finset.sum_ite_mem, Finset.univ_inter]
  rw [hsum]
  exact I.sum_mem fun i _ => hkey i

section stage

open TensorProduct StrictHenselization MvPolynomial

variable (A : Type) [CommRing A] (Ω : Type) [Field Ω] [Algebra A Ω] (B : Type) [CommRing B] [Algebra A B]

/-- **Idempotent lifts modulo `I` descend to a pointed étale neighbourhood.** -/
theorem exists_stage_idem_lift [Module.Finite A B] [IsNoetherianRing B] (I : Ideal B) (c : B)
    (hc : c * c - c ∈ I) :
    ∃ (N : PtNbhd A Ω) (η : N.P.Ring ⊗[A] B), IsIdempotentElem η ∧
      η - Algebra.TensorProduct.includeRight (R := A) (A := N.P.Ring) c ∈
        I.map (Algebra.TensorProduct.includeRight (R := A) (A := N.P.Ring) (B := B)) := by
  classical
  let f := Algebra.TensorProduct.includeRight (R := A) (A := Sh A Ω) (B := B)
  obtain ⟨η', hη', hη'c⟩ := exists_idem_lift_of_henselian (Sh A Ω) (Sh A Ω ⊗[A] B) (I.map f) (f c)
    (by rw [← map_mul, ← map_sub]; exact Ideal.mem_map_of_mem _ hc)
  obtain ⟨s, hs⟩ := (IsNoetherian.noetherian I : I.FG)
  let v : s → B := fun i => i
  have hIv : I = Ideal.span (Set.range v) := by
    rw [← hs]
    congr 1
    ext x
    simp [v]
  have hmap : I.map f = Ideal.span (Set.range (f ∘ v)) := by
    rw [hIv, Ideal.map_span, Set.range_comp]
  rw [hmap] at hη'c
  obtain ⟨z, hz⟩ := (Ideal.mem_span_range_iff_exists_fun).1 hη'c
  let r1 : MvPolynomial (Option s) B := X none * X none - X none
  let r2 : MvPolynomial (Option s) B := X none - C c - ∑ i, X (some i) * C (v i)
  let J : Ideal (MvPolynomial (Option s) B) := Ideal.span {r1, r2}
  let Cq := MvPolynomial (Option s) B ⧸ J
  have : Algebra.FiniteType B Cq :=
    Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ B J) (Ideal.Quotient.mkₐ_surjective B J)
  have : Algebra.FinitePresentation B Cq := Algebra.FinitePresentation.of_finiteType.1 inferInstance
  let σ0 : MvPolynomial (Option s) B →+* Sh A Ω ⊗[A] B :=
    eval₂Hom f.toRingHom (fun o => Option.elim o η' z)
  have hJ : J ≤ RingHom.ker σ0 := by
    rw [Ideal.span_le, Set.insert_subset_iff, Set.singleton_subset_iff]
    refine ⟨?_, ?_⟩
    · change σ0 r1 = 0
      simp only [r1, σ0, map_sub, map_mul, eval₂Hom_X', Option.elim_none]
      rw [hη'.eq, sub_self]
    · change σ0 r2 = 0
      simp only [r2, σ0, map_sub, map_sum, map_mul, eval₂Hom_X', eval₂Hom_C, Option.elim_none,
        Option.elim_some]
      rw [sub_eq_zero]
      exact hz.symm
  let σ : Cq →+* Sh A Ω ⊗[A] B := Ideal.Quotient.lift J σ0 fun a ha => hJ ha
  have hσ : σ.comp (algebraMap B Cq) = f.toRingHom := by
    ext b
    change σ0 (C b) = f b
    simp [σ0]
  obtain ⟨N, g, hg, -⟩ := exists_stage_hom A Ω B Cq σ hσ
  have hgC : ∀ b : B, g (Ideal.Quotient.mk J (C b)) =
      Algebra.TensorProduct.includeRight (R := A) (A := N.P.Ring) b := fun b =>
    congrArg (fun φ : B →+* N.P.Ring ⊗[A] B => φ b) hg
  have hrel : ∀ r ∈ J, g (Ideal.Quotient.mk J r) = 0 := fun r hr => by
    rw [Ideal.Quotient.eq_zero_iff_mem.2 hr, map_zero]
  refine ⟨N, g (Ideal.Quotient.mk J (X none)), ?_, ?_⟩
  · have h := hrel r1 (Ideal.subset_span (Set.mem_insert _ _))
    simp only [r1, RingHom.map_sub, RingHom.map_mul] at h
    exact sub_eq_zero.1 h
  · have h := hrel r2 (Ideal.subset_span (Set.mem_insert_of_mem _ rfl))
    have : AddMonoidHomClass (Cq →+* N.P.Ring ⊗[A] B) Cq (N.P.Ring ⊗[A] B) :=
      RingHom.instRingHomClass.toAddMonoidHomClass
    simp only [r2, RingHom.map_sub, map_sum, RingHom.map_mul, hgC] at h
    rw [sub_eq_zero] at h
    rw [h]
    exact Ideal.sum_mem _ fun i _ => Ideal.mul_mem_left _ _ (Ideal.mem_map_of_mem _ (by
      rw [hIv]
      exact Ideal.subset_span ⟨i, rfl⟩))

end stage

end StableAdams.EtaleHomotopyType.ConstructibleEffacement
