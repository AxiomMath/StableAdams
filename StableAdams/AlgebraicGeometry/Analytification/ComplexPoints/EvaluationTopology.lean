module

public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Analysis.CStarAlgebra.Classes
public import Mathlib.GroupTheory.MonoidLocalization.Away
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import Mathlib.RingTheory.Localization.Basic
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar
import Mathlib.Topology.Algebra.MvPolynomial
import Std.Internal.Order.Automation
import Std.Tactic.BVDecide.Normalize.Prop
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The evaluation topology on complex points of an algebra
-/

universe u v w

open Topology

namespace StableAdams.AlgebraicPermutativeCategories

/-- The complex points `P_A = Hom_{ℂ-alg}(A, ℂ)` of a complex algebra. -/
abbrev AffPt (A : Type u) [CommRing A] [Algebra ℂ A] : Type u := A →ₐ[ℂ] ℂ

namespace AffPt

variable {A : Type u} {B : Type v} {C : Type w} [CommRing A] [Algebra ℂ A] [CommRing B]
  [Algebra ℂ B] [CommRing C] [Algebra ℂ C]

/-- The evaluation map into `ℂ^A`. -/
def eval (x : AffPt A) : A → ℂ := fun a => x a

lemma eval_injective : Function.Injective (eval : AffPt A → A → ℂ) :=
  fun x y h => AlgHom.ext (congrFun h)

/-- The topology induced by `x ↦ (a ↦ x a)` into `ℂ^A`. -/
noncomputable instance : TopologicalSpace (AffPt A) := TopologicalSpace.induced eval inferInstance

lemma isEmbedding_eval : IsEmbedding (eval : AffPt A → A → ℂ) :=
  ⟨⟨rfl⟩, eval_injective⟩

/-- A map into `P_A` is continuous exactly when each evaluation is continuous. -/
theorem continuous_iff {T : Type*} [TopologicalSpace T] (h : T → AffPt A) :
    Continuous h ↔ ∀ a : A, Continuous fun t => h t a := by
  rw [isEmbedding_eval.continuous_iff, continuous_pi_iff]
  rfl

lemma continuous_apply (a : A) : Continuous fun x : AffPt A => x a :=
  (continuous_iff (id : AffPt A → AffPt A)).mp continuous_id a

/-- Pullback of points along an algebra map. -/
def comap (φ : A →ₐ[ℂ] B) (x : AffPt B) : AffPt A := (x : B →ₐ[ℂ] ℂ).comp φ

@[simp] lemma comap_apply (φ : A →ₐ[ℂ] B) (x : AffPt B) (a : A) : comap φ x a = x (φ a) := rfl

lemma continuous_comap (φ : A →ₐ[ℂ] B) : Continuous (comap φ) :=
  (continuous_iff _).mpr fun a => continuous_apply (φ a)

@[simp] lemma comap_id : comap (AlgHom.id ℂ A) = id := rfl

lemma comap_comp (φ : A →ₐ[ℂ] B) (ψ : B →ₐ[ℂ] C) :
    comap (ψ.comp φ) = comap φ ∘ comap ψ := rfl

/-- An algebra isomorphism induces a homeomorphism of point spaces. -/
def homeomorphOfAlgEquiv (e : A ≃ₐ[ℂ] B) : AffPt B ≃ₜ AffPt A where
  toFun := comap e.toAlgHom
  invFun := comap e.symm.toAlgHom
  left_inv x := AlgHom.ext fun b => by
    change x (e (e.symm b)) = x b
    rw [e.apply_symm_apply]
  right_inv x := AlgHom.ext fun a => by
    change x (e.symm (e a)) = x a
    rw [e.symm_apply_apply]
  continuous_toFun := continuous_comap _
  continuous_invFun := continuous_comap _

end AffPt

end StableAdams.AlgebraicPermutativeCategories

namespace StableAdams.AlgebraicPermutativeCategories

namespace AffPt

open MvPolynomial

variable {A : Type u} [CommRing A] [Algebra ℂ A]

/-- The coordinate map of a polynomial presentation. -/
noncomputable def coordMap {n : ℕ} (q : MvPolynomial (Fin n) ℂ →ₐ[ℂ] A) (x : AffPt A) : Fin n → ℂ :=
  fun i => x (q (X i))

/-- The common zero locus of the kernel of a presentation. -/
def zeroLocus {n : ℕ} (q : MvPolynomial (Fin n) ℂ →ₐ[ℂ] A) : Set (Fin n → ℂ) :=
  {z | ∀ p ∈ RingHom.ker q, MvPolynomial.eval z p = 0}

lemma isClosed_zeroLocus {n : ℕ} (q : MvPolynomial (Fin n) ℂ →ₐ[ℂ] A) :
    IsClosed (zeroLocus q) := by
  have : zeroLocus q = ⋂ p ∈ RingHom.ker q, {z | MvPolynomial.eval z p = 0} := by
    ext z; simp [zeroLocus]
  rw [this]
  exact isClosed_biInter fun p _ => isClosed_eq (MvPolynomial.continuous_eval p) continuous_const

lemma comp_eq_aeval {n : ℕ} (q : MvPolynomial (Fin n) ℂ →ₐ[ℂ] A) (x : AffPt A) :
    (x : A →ₐ[ℂ] ℂ).comp q = aeval (coordMap q x) := by
  apply MvPolynomial.algHom_ext
  intro i
  simp [coordMap]

lemma apply_q_eq_eval {n : ℕ} (q : MvPolynomial (Fin n) ℂ →ₐ[ℂ] A) (x : AffPt A)
    (p : MvPolynomial (Fin n) ℂ) : x (q p) = MvPolynomial.eval (coordMap q x) p := by
  have := congrArg (fun φ : MvPolynomial (Fin n) ℂ →ₐ[ℂ] ℂ => φ p) (comp_eq_aeval q x)
  simpa [MvPolynomial.coe_aeval_eq_eval] using this

lemma coordMap_mem {n : ℕ} (q : MvPolynomial (Fin n) ℂ →ₐ[ℂ] A) (x : AffPt A) :
    coordMap q x ∈ zeroLocus q := by
  intro p hp
  rw [← apply_q_eq_eval, (RingHom.mem_ker).mp hp, map_zero]

lemma coordMap_injective {n : ℕ} (q : MvPolynomial (Fin n) ℂ →ₐ[ℂ] A)
    (hq : Function.Surjective q) : Function.Injective (coordMap q) := by
  intro x y h
  apply AlgHom.ext
  intro a
  obtain ⟨p, rfl⟩ := hq a
  rw [apply_q_eq_eval, apply_q_eq_eval, h]

/-- The point with prescribed coordinates on the zero locus. -/
noncomputable def ofCoord {n : ℕ} (q : MvPolynomial (Fin n) ℂ →ₐ[ℂ] A)
    (hq : Function.Surjective q) (z : zeroLocus q) : AffPt A :=
  AlgHom.liftOfSurjective q hq (aeval z.1) (fun p hp => by
    rw [RingHom.mem_ker]
    exact (MvPolynomial.coe_aeval_eq_eval z.1 ▸ z.2 p hp : _))

lemma ofCoord_q {n : ℕ} (q : MvPolynomial (Fin n) ℂ →ₐ[ℂ] A)
    (hq : Function.Surjective q) (z : zeroLocus q) (p : MvPolynomial (Fin n) ℂ) :
    ofCoord q hq z (q p) = MvPolynomial.eval z.1 p := by
  rw [ofCoord]
  change AlgHom.liftOfSurjective q hq _ _ (q p) = _
  rw [AlgHom.liftOfSurjective_apply]
  rfl


theorem finite_type_affine_point_closed_locus {n : ℕ}
    (q : MvPolynomial (Fin n) ℂ →ₐ[ℂ] A) (hq : Function.Surjective q) :
    IsClosedEmbedding (coordMap q) ∧ Set.range (coordMap q) = zeroLocus q ∧
    IsClosed (zeroLocus q) ∧ T2Space (AffPt A) ∧ LocallyCompactSpace (AffPt A) := by
  have hcont : Continuous (coordMap q) :=
    continuous_pi fun i => continuous_apply (q (X i))
  have hrange : Set.range (coordMap q) = zeroLocus q := by
    ext z
    refine ⟨fun ⟨x, hx⟩ => hx ▸ coordMap_mem q x, fun hz => ⟨ofCoord q hq ⟨z, hz⟩, ?_⟩⟩
    funext i
    simp only [coordMap]
    rw [ofCoord_q, eval_X]
  have hinv : Continuous (fun z : zeroLocus q => ofCoord q hq z) := by
    rw [continuous_iff]
    intro a
    obtain ⟨p, rfl⟩ := hq a
    simp only [ofCoord_q]
    exact (MvPolynomial.continuous_eval p).comp continuous_subtype_val
  have hemb : IsEmbedding (coordMap q) := by
    refine ⟨⟨?_⟩, coordMap_injective q hq⟩
    apply le_antisymm
    · exact hcont.le_induced
    · intro s hs
      rw [isOpen_induced_iff]
      -- `s` is the preimage of its image under the continuous inverse on the locus
      let r : AffPt A → zeroLocus q := fun x => ⟨coordMap q x, coordMap_mem q x⟩
      have hr : ∀ x, ofCoord q hq (r x) = x := fun x => coordMap_injective q hq (by
        funext i; simp only [coordMap, r]; rw [ofCoord_q, eval_X]; rfl)
      obtain ⟨t, ht, hts⟩ := isOpen_induced_iff.mp ((hinv.isOpen_preimage s hs))
      refine ⟨t, ht, ?_⟩
      ext x
      have := congrArg (fun S : Set (zeroLocus q) => r x ∈ S) hts
      simp only [Set.mem_preimage, eq_iff_iff] at this
      simp only [Set.mem_preimage]
      rw [show coordMap q x = (r x).1 from rfl, this, hr]
  have hce : IsClosedEmbedding (coordMap q) :=
    ⟨hemb, hrange ▸ isClosed_zeroLocus q⟩
  exact ⟨hce, hrange, isClosed_zeroLocus q, hemb.t2Space, hce.locallyCompactSpace⟩

end AffPt

end StableAdams.AlgebraicPermutativeCategories

namespace StableAdams.AlgebraicPermutativeCategories

namespace AffPt

variable {A : Type u} [CommRing A] [Algebra ℂ A] (f : A)

/-- Restriction of points of `A_f` to points of `A`. -/
noncomputable def restrictAway : AffPt (Localization.Away f) → AffPt A :=
  comap (IsScalarTower.toAlgHom ℂ A (Localization.Away f))

@[simp] lemma restrictAway_apply (y : AffPt (Localization.Away f)) (a : A) :
    restrictAway f y a = y (algebraMap A _ a) := rfl

lemma restrictAway_ne_zero (y : AffPt (Localization.Away f)) : restrictAway f y f ≠ 0 := by
  rw [restrictAway_apply]
  exact ((IsLocalization.Away.algebraMap_isUnit f).map y).ne_zero

lemma restrictAway_injective : Function.Injective (restrictAway f) := by
  intro y z h
  apply AlgHom.coe_ringHom_injective
  apply IsLocalization.ringHom_ext (Submonoid.powers f)
  ext a
  exact congrArg (fun x : AffPt A => x a) h

/-- Extension of a point with `x f ≠ 0` to `A_f`. -/
noncomputable def extendAway (x : AffPt A) (hx : x f ≠ 0) : AffPt (Localization.Away f) :=
  IsLocalization.liftAlgHom (M := Submonoid.powers f) (S := Localization.Away f) (f := x)
    (by
      rintro ⟨_, n, rfl⟩
      simp only [map_pow]
      exact (isUnit_iff_ne_zero.mpr hx).pow n)

lemma restrictAway_extendAway (x : AffPt A) (hx : x f ≠ 0) :
    restrictAway f (extendAway f x hx) = x := by
  ext a
  simp [extendAway]

lemma range_restrictAway : Set.range (restrictAway f) = {x | x f ≠ 0} := by
  ext x
  exact ⟨fun ⟨y, hy⟩ => hy ▸ restrictAway_ne_zero f y,
    fun hx => ⟨extendAway f x hx, restrictAway_extendAway f x hx⟩⟩

lemma isOpen_ne_zero : IsOpen {x : AffPt A | x f ≠ 0} :=
  isOpen_ne_fun (continuous_apply f) continuous_const

/-- Restriction is an
open embedding `P_{A_f} ⟶ P_A` with image the open locus `{x | x f ≠ 0}`. -/
theorem isOpenEmbedding_restrictAway :
    IsOpenEmbedding (restrictAway f) ∧ Set.range (restrictAway f) = {x | x f ≠ 0} := by
  refine ⟨?_, range_restrictAway f⟩
  let r : AffPt (Localization.Away f) → {x : AffPt A // x f ≠ 0} :=
    fun y => ⟨restrictAway f y, restrictAway_ne_zero f y⟩
  choose n a ha using fun b : Localization.Away f => IsLocalization.Away.surj f b
  let g : {x : AffPt A // x f ≠ 0} → (Localization.Away f → ℂ) :=
    fun x b => x.1 (a b) * ((x.1 f) ^ n b)⁻¹
  have hg : Continuous g := by
    refine continuous_pi fun b => ?_
    have h1 : Continuous fun x : {x : AffPt A // x f ≠ 0} => x.1 (a b) :=
      (continuous_apply (a b)).comp continuous_subtype_val
    have h2 : Continuous fun x : {x : AffPt A // x f ≠ 0} => x.1 f ^ n b :=
      ((continuous_apply f).comp continuous_subtype_val).pow _
    exact h1.mul (h2.inv₀ fun x => pow_ne_zero _ x.2)
  have hgr : g ∘ r = eval := by
    funext y b
    simp only [Function.comp, g, r, restrictAway_apply, eval]
    have := congrArg y (ha b)
    rw [map_mul, map_pow] at this
    have hne : y (algebraMap A _ f) ^ n b ≠ 0 :=
      pow_ne_zero _ ((IsLocalization.Away.algebraMap_isUnit f).map y).ne_zero
    rw [← this, mul_assoc, mul_inv_cancel₀ hne, mul_one]
  have hr : Continuous r :=
    (continuous_comap _).subtype_mk _
  have hind : IsInducing r := by
    refine IsInducing.of_comp hr hg ?_
    rw [hgr]; exact isEmbedding_eval.isInducing
  refine ⟨⟨IsEmbedding.subtypeVal.isInducing.comp hind, restrictAway_injective f⟩, ?_⟩
  rw [range_restrictAway]
  exact isOpen_ne_zero f

end AffPt

end StableAdams.AlgebraicPermutativeCategories
