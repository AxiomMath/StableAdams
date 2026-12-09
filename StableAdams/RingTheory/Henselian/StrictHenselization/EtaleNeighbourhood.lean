module

public import Mathlib.RingTheory.Etale.StandardEtale
public import Mathlib.CategoryTheory.Filtered.Basic
import Mathlib.RingTheory.Unramified.LocalStructure
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.Linter.HaveILetI

@[expose] public section

/-!
# Pointed standard étale neighbourhoods of a geometric point

Let `A` be a ring and `Ω` a field with an `A`-algebra structure (a geometric point of `Spec A`;
its kernel is the prime at which we henselize). A *pointed standard étale neighbourhood* is a
standard étale pair `P` over `A` together with an `A`-algebra map `φ : P.Ring → Ω` extending the
point. Morphisms are `A`-algebra maps commuting with the points.

* `exists_refine`: every étale `A`-algebra `T` with an `A`-algebra map `ψ : T → Ω` maps,
  compatibly with the points, to a pointed standard étale neighbourhood (Stacks 00UE, Mathlib's
  `Algebra.IsEtaleAt.exists_isStandardEtale`, at the prime `ker ψ`).
* **`PtNbhd` is a small filtered category** (`instIsFiltered`): upper bounds via the tensor product,
  coequalizers via localizing at the image of the unramified diagonal element
  `Algebra.FormallyUnramified.elem` (it is `1` at the point and annihilates `v s - u s`).

The ring diagram on this category is filtered; the opposite category of affine neighbourhoods is
cofiltered. These are kept distinct.
-/

noncomputable section

universe u

open CategoryTheory TensorProduct

namespace StableAdams.EtaleHomotopyType

namespace StrictHenselization

variable (A : Type u) [CommRing A] (Ω : Type u) [Field Ω] [Algebra A Ω]

/-- A pointed standard étale neighbourhood of the geometric point `A → Ω`. -/
structure PtNbhd where
  /-- The standard étale pair. -/
  P : StandardEtalePair A
  /-- The point. -/
  φ : P.Ring →ₐ[A] Ω

variable {A Ω}

/-- Maps of pointed neighbourhoods: `A`-algebra maps commuting with the points. -/
@[ext]
structure PtNbhd.Hom (M N : PtNbhd A Ω) where
  /-- The underlying algebra map. -/
  u : M.P.Ring →ₐ[A] N.P.Ring
  comm : ∀ x, N.φ (u x) = M.φ x

instance : Category (PtNbhd A Ω) where
  Hom := PtNbhd.Hom
  id M := ⟨AlgHom.id A _, fun _ => rfl⟩
  comp f g := ⟨g.u.comp f.u, fun x => (g.comm _).trans (f.comm x)⟩
  id_comp f := PtNbhd.Hom.ext (AlgHom.comp_id f.u)
  comp_id f := PtNbhd.Hom.ext (AlgHom.id_comp f.u)
  assoc f g h := PtNbhd.Hom.ext (AlgHom.comp_assoc h.u g.u f.u).symm

@[simp] lemma PtNbhd.id_u (M : PtNbhd A Ω) : (𝟙 M : M ⟶ M).u = AlgHom.id A _ := rfl
@[simp] lemma PtNbhd.comp_u {M N L : PtNbhd A Ω} (f : M ⟶ N) (g : N ⟶ L) :
    (f ≫ g).u = g.u.comp f.u := rfl

@[ext] lemma PtNbhd.hom_ext {M N : PtNbhd A Ω} {f g : M ⟶ N} (h : f.u = g.u) : f = g :=
  PtNbhd.Hom.ext h

/-- Extension of an algebra map to a localization away from an element not killed by it. -/
def awayLift {T : Type u} [CommRing T] [Algebra A T] (ψ : T →ₐ[A] Ω) (f : T) (hf : ψ f ≠ 0) :
    Localization.Away f →ₐ[A] Ω :=
  { IsLocalization.Away.lift f (g := ψ.toRingHom) (isUnit_iff_ne_zero.mpr hf) with
    commutes' := fun r => by
      change (IsLocalization.Away.lift f (g := ψ.toRingHom) (isUnit_iff_ne_zero.mpr hf))
        (algebraMap A (Localization.Away f) r) = _
      rw [IsScalarTower.algebraMap_apply A T (Localization.Away f),
        IsLocalization.Away.lift_eq f (isUnit_iff_ne_zero.mpr hf)]
      exact ψ.commutes r }

lemma awayLift_algebraMap {T : Type u} [CommRing T] [Algebra A T] (ψ : T →ₐ[A] Ω) (f : T)
    (hf : ψ f ≠ 0) (t : T) : awayLift ψ f hf (algebraMap T (Localization.Away f) t) = ψ t :=
  IsLocalization.Away.lift_eq f (isUnit_iff_ne_zero.mpr hf) t

variable (A Ω) in
/-- **Refinement**: an étale algebra with a point maps to a pointed standard étale
neighbourhood. -/
theorem exists_refine (T : Type u) [CommRing T] [Algebra A T] [Algebra.Etale A T]
    (ψ : T →ₐ[A] Ω) : ∃ (N : PtNbhd A Ω) (w : T →ₐ[A] N.P.Ring), ∀ t, N.φ (w t) = ψ t := by
  let Q := RingHom.ker ψ.toRingHom
  have : Q.IsPrime := RingHom.ker_isPrime _
  obtain ⟨f, hfQ, hst⟩ := Algebra.IsEtaleAt.exists_isStandardEtale (R := A) Q
  have hf : ψ f ≠ 0 := fun h => hfQ h
  obtain ⟨Pr⟩ := hst.nonempty_standardEtalePresentation
  refine ⟨⟨Pr.P, (awayLift ψ f hf).comp Pr.equivRing.symm.toAlgHom⟩,
    Pr.equivRing.toAlgHom.comp (IsScalarTower.toAlgHom A T (Localization.Away f)), fun t => ?_⟩
  simp [awayLift_algebraMap]

/-- On pure tensors, `lift g g` is `g ∘ mul`. -/
lemma lift_self {S : Type u} [CommRing S] [Algebra A S] (g : S →ₐ[A] Ω) (x : S ⊗[A] S) :
    Algebra.TensorProduct.lift g g (fun _ _ => Commute.all _ _) x =
      g (Algebra.TensorProduct.lmul' A x) := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul a b => simp
  | add x y hx hy => simp [map_add, hx, hy]

instance instIsFiltered : IsFiltered (PtNbhd A Ω) where
  nonempty := by
    obtain ⟨N, -, -⟩ := exists_refine A Ω A (Algebra.ofId A Ω)
    exact ⟨N⟩
  cocone_objs M N := by
    haveI : Algebra.Etale A (M.P.Ring ⊗[A] N.P.Ring) := Algebra.Etale.comp A M.P.Ring _
    obtain ⟨L, w, hw⟩ := exists_refine A Ω (M.P.Ring ⊗[A] N.P.Ring)
      (Algebra.TensorProduct.lift M.φ N.φ fun _ _ => Commute.all _ _)
    refine ⟨L, ⟨w.comp Algebra.TensorProduct.includeLeft, fun x => ?_⟩,
      ⟨w.comp Algebra.TensorProduct.includeRight, fun x => ?_⟩, trivial⟩
    · simp [hw]
    · simp [hw]
  cocone_maps M N u v := by
    let θ : N.P.Ring := Algebra.TensorProduct.lift u.u v.u (fun _ _ => Commute.all _ _)
      (Algebra.FormallyUnramified.elem A M.P.Ring)
    have hθ : N.φ θ = 1 := by
      have h₁ : N.φ.comp (Algebra.TensorProduct.lift u.u v.u fun _ _ => Commute.all _ _) =
          Algebra.TensorProduct.lift M.φ M.φ fun _ _ => Commute.all _ _ := by
        apply Algebra.TensorProduct.ext'
        intro a b
        simp only [AlgHom.comp_apply, Algebra.TensorProduct.lift_tmul, map_mul, u.comm, v.comm]
      have := congrArg (fun g => g (Algebra.FormallyUnramified.elem A M.P.Ring)) h₁
      simp only [AlgHom.comp_apply] at this
      rw [this, lift_self]
      have hl := Algebra.FormallyUnramified.lmul_elem (R := A) (S := M.P.Ring)
      rw [show Algebra.TensorProduct.lmul' A (Algebra.FormallyUnramified.elem A M.P.Ring) = 1 from
        hl, map_one]
    have hann : ∀ s : M.P.Ring, (v.u s - u.u s) * θ = 0 := fun s => by
      have := congrArg (Algebra.TensorProduct.lift u.u v.u fun _ _ => Commute.all _ _)
        (Algebra.FormallyUnramified.one_tmul_sub_tmul_one_mul_elem (R := A) (S := M.P.Ring) s)
      simpa using this
    have hne : N.φ θ ≠ 0 := by rw [hθ]; exact one_ne_zero
    obtain ⟨L, w, hw⟩ := exists_refine A Ω (Localization.Away θ) (awayLift N.φ θ hne)
    refine ⟨L, ⟨w.comp (IsScalarTower.toAlgHom A N.P.Ring (Localization.Away θ)), fun s => ?_⟩, ?_⟩
    · simp [hw, awayLift_algebraMap]
    · apply PtNbhd.hom_ext
      refine AlgHom.ext fun s => ?_
      change w (algebraMap _ (Localization.Away θ) (u.u s)) =
        w (algebraMap _ (Localization.Away θ) (v.u s))
      congr 1
      have hu : IsUnit (algebraMap N.P.Ring (Localization.Away θ) θ) :=
        IsLocalization.Away.algebraMap_isUnit θ
      have h0 := congrArg (algebraMap N.P.Ring (Localization.Away θ)) (hann s)
      rw [map_mul, map_zero] at h0
      have := (hu.mul_left_eq_zero).mp h0
      rw [map_sub, sub_eq_zero] at this
      exact this.symm

end StrictHenselization

end StableAdams.EtaleHomotopyType
