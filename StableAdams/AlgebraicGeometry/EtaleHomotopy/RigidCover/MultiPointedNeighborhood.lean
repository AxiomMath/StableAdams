module

public import Mathlib.CategoryTheory.Filtered.Basic
public import Mathlib.RingTheory.Etale.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Basic.NNReal.Defs
import Mathlib.Combinatorics.Matroid.Init
import Mathlib.Logic.Equiv.PartialEquiv
import Mathlib.RingTheory.Unramified.Finite
import Mathlib.Tactic.Continuity.Init
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.Linter.HaveILetI
import StableAdams.RingTheory.Henselian.StrictHenselization.EtaleNeighbourhood

@[expose] public section

/-!
# Multi-pointed étale neighbourhoods

Let `A` be a ring and `(Ω i)_{i : ι}` a family of fields with `A`-algebra structures (geometric
points). A *multi-pointed étale neighbourhood* is an étale `A`-algebra, presented as a quotient of
a polynomial ring in finitely many variables (so that these objects form a small type), together
with a lift `φ i` of every point `i`. Morphisms are `A`-algebra maps preserving all lifts.

* `exists_refine`: an étale `A`-algebra with lifts of all points is isomorphic, compatibly, to a
  multi-pointed neighbourhood;
* **`instIsFiltered`**: these form a small filtered category. Coequalizers come from localizing at
  the image `θ` of the unramified diagonal element, which is `1` at every point simultaneously.

Taking all primes as points (`Cover.lean`), the colimit of this diagram is an étale-acyclic
ind-étale cover. That is a single-level version of Hübner–Schmidt Prop. 7.12, with the points rigidifying
the category.
-/

noncomputable section

universe u

open CategoryTheory TensorProduct

namespace StableAdams.EtaleHomotopyType

namespace MultiNbhd

variable (A : Type u) [CommRing A] {ι : Type u} (Ω : ι → Type u) [∀ i, Field (Ω i)]
  [∀ i, Algebra A (Ω i)]

/-- A multi-pointed étale neighbourhood. -/
structure Obj where
  /-- Number of variables. -/
  n : ℕ
  /-- Relations. -/
  I : Ideal (MvPolynomial (Fin n) A)
  etale : Algebra.Etale A (MvPolynomial (Fin n) A ⧸ I)
  /-- The lifts of the points. -/
  φ : ∀ i, (MvPolynomial (Fin n) A ⧸ I) →ₐ[A] Ω i

variable {A Ω}

/-- The underlying algebra. -/
abbrev Obj.R (N : Obj A Ω) : Type u := MvPolynomial (Fin N.n) A ⧸ N.I

instance (N : Obj A Ω) : Algebra.Etale A N.R := N.etale

/-- Maps preserving all lifts. -/
@[ext]
structure Hom (M N : Obj A Ω) where
  /-- The algebra map. -/
  u : M.R →ₐ[A] N.R
  comm : ∀ i x, N.φ i (u x) = M.φ i x

instance : Category (Obj A Ω) where
  Hom := Hom
  id M := ⟨AlgHom.id A _, fun _ _ => rfl⟩
  comp f g := ⟨g.u.comp f.u, fun i x => (g.comm i _).trans (f.comm i x)⟩
  id_comp f := Hom.ext (AlgHom.comp_id f.u)
  comp_id f := Hom.ext (AlgHom.id_comp f.u)
  assoc f g h := Hom.ext (AlgHom.comp_assoc h.u g.u f.u).symm

@[simp] lemma comp_u {M N L : Obj A Ω} (f : M ⟶ N) (g : N ⟶ L) : (f ≫ g).u = g.u.comp f.u := rfl

@[ext] lemma hom_ext {M N : Obj A Ω} {f g : M ⟶ N} (h : f.u = g.u) : f = g := Hom.ext h

variable (A Ω) in
/-- **Refinement**: an étale algebra with lifts of all points is a multi-pointed neighbourhood. -/
theorem exists_refine (T : Type u) [CommRing T] [Algebra A T] [Algebra.Etale A T]
    (ψ : ∀ i, T →ₐ[A] Ω i) :
    ∃ (N : Obj A Ω) (w : T →ₐ[A] N.R), ∀ i t, N.φ i (w t) = ψ i t := by
  obtain ⟨n, f, hf, -⟩ := (inferInstance : Algebra.FinitePresentation A T).out
  let e := Ideal.quotientKerAlgEquivOfSurjective hf
  haveI : Algebra.Etale A (MvPolynomial (Fin n) A ⧸ RingHom.ker f.toRingHom) :=
    Algebra.Etale.of_equiv e.symm
  exact ⟨⟨n, RingHom.ker f.toRingHom, inferInstance, fun i => (ψ i).comp e.toAlgHom⟩,
    e.symm.toAlgHom, fun i t => by
      change ψ i (e (e.symm t)) = ψ i t
      rw [AlgEquiv.apply_symm_apply]⟩

instance instIsFiltered : IsFiltered (Obj A Ω) where
  nonempty := by
    obtain ⟨N, -, -⟩ := exists_refine A Ω A fun i => Algebra.ofId A (Ω i)
    exact ⟨N⟩
  cocone_objs M N := by
    haveI : Algebra.Etale A (M.R ⊗[A] N.R) := Algebra.Etale.comp A M.R _
    obtain ⟨L, w, hw⟩ := exists_refine A Ω (M.R ⊗[A] N.R)
      fun i => Algebra.TensorProduct.lift (M.φ i) (N.φ i) fun _ _ => Commute.all _ _
    refine ⟨L, ⟨w.comp Algebra.TensorProduct.includeLeft, fun i x => ?_⟩,
      ⟨w.comp Algebra.TensorProduct.includeRight, fun i x => ?_⟩, trivial⟩
    · simp [hw]
    · simp [hw]
  cocone_maps M N u v := by
    let θ : N.R := Algebra.TensorProduct.lift u.u v.u (fun _ _ => Commute.all _ _)
      (Algebra.FormallyUnramified.elem A M.R)
    have hθ : ∀ i, N.φ i θ = 1 := fun i => by
      have h₁ : (N.φ i).comp (Algebra.TensorProduct.lift u.u v.u fun _ _ => Commute.all _ _) =
          Algebra.TensorProduct.lift (M.φ i) (M.φ i) fun _ _ => Commute.all _ _ := by
        apply Algebra.TensorProduct.ext'
        intro a b
        simp only [AlgHom.comp_apply, Algebra.TensorProduct.lift_tmul, map_mul, u.comm, v.comm]
      have := congrArg (fun g => g (Algebra.FormallyUnramified.elem A M.R)) h₁
      simp only [AlgHom.comp_apply] at this
      rw [this, StrictHenselization.lift_self]
      have hl := Algebra.FormallyUnramified.lmul_elem (R := A) (S := M.R)
      rw [show Algebra.TensorProduct.lmul' A (Algebra.FormallyUnramified.elem A M.R) = 1 from
        hl, map_one]
    have hann : ∀ s : M.R, (v.u s - u.u s) * θ = 0 := fun s => by
      have := congrArg (Algebra.TensorProduct.lift u.u v.u fun _ _ => Commute.all _ _)
        (Algebra.FormallyUnramified.one_tmul_sub_tmul_one_mul_elem (R := A) (S := M.R) s)
      simpa using this
    have hne : ∀ i, N.φ i θ ≠ 0 := fun i => by rw [hθ]; exact one_ne_zero
    obtain ⟨L, w, hw⟩ := exists_refine A Ω (Localization.Away θ)
      fun i => StrictHenselization.awayLift (N.φ i) θ (hne i)
    refine ⟨L, ⟨w.comp (IsScalarTower.toAlgHom A N.R (Localization.Away θ)), fun i s => ?_⟩, ?_⟩
    · simp [hw, StrictHenselization.awayLift_algebraMap]
    · apply hom_ext
      refine AlgHom.ext fun s => ?_
      change w (algebraMap _ (Localization.Away θ) (u.u s)) =
        w (algebraMap _ (Localization.Away θ) (v.u s))
      congr 1
      have hu : IsUnit (algebraMap N.R (Localization.Away θ) θ) :=
        IsLocalization.Away.algebraMap_isUnit θ
      have h0 := congrArg (algebraMap N.R (Localization.Away θ)) (hann s)
      rw [map_mul, map_zero] at h0
      have := (hu.mul_left_eq_zero).mp h0
      rw [map_sub, sub_eq_zero] at this
      exact this.symm

end MultiNbhd

end StableAdams.EtaleHomotopyType
