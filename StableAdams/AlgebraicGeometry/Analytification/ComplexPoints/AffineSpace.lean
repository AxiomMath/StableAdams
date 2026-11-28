module

public import StableAdams.AlgebraicGeometry.Analytification.ComplexPoints.Coproducts
public import StableAdams.AlgebraicGeometry.AffineSpace.CoordinateProduct
public import StableAdams.AlgebraicGeometry.Analytification.ComplexPoints.AffineScheme
public import StableAdams.AlgebraicGeometry.Analytification.ComplexPoints.OpenSubscheme
import Mathlib.AlgebraicGeometry.Modules.Sheaf
import Mathlib.RingTheory.Coalgebra.IsFrobenius
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.HopfAlgebra.Basic
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.RingTheory.SimpleRing.Principal
import Mathlib.Tactic.Basify
import Mathlib.Tactic.ENatToNat
import Mathlib.Tactic.Lemma
import Mathlib.Topology.Algebra.MvPolynomial
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Analytic affine and punctured coordinate spaces
-/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Topology

namespace StableAdams.AlgebraicPermutativeCategories

variable (n : ℕ)

/-- The structure map of `𝔸^n_ℂ`. -/
noncomputable abbrev affStr : AffA SpecC n ⟶ SpecC := AffA SpecC n ↘ SpecC

/-- The coordinates of a complex point of `𝔸^n_ℂ`: the pulled-back coordinate functions,
read in `Γ(Spec ℂ) ≅ ℂ`. -/
noncomputable def ptCoord (x : Pt (affStr n)) (r : Fin n) : ℂ :=
  (Scheme.ΓSpecIso (.of ℂ)).hom (x.1.appTop (AffineSpace.coord SpecC r))

lemma specIso_over :
    (AffineSpace.SpecIso (Fin n) (.of ℂ)).inv ≫ affStr n = specStr (MvPolynomial (Fin n) ℂ) := by
  rw [AffineSpace.SpecIso_inv_over, specStr, MvPolynomial.algebraMap_eq]

lemma affPtHomeomorph_symm_eq (A : Type) [CommRing A] [Algebra ℂ A] (y : Pt (specStr A)) :
    (affPtHomeomorph A).symm y = (affPtEquiv A).symm y := by
  apply (affPtEquiv A).injective
  rw [Equiv.apply_symm_apply, ← affPtHomeomorph_apply, Homeomorph.apply_symm_apply]

/-- The forward coordinate map through `Spec ℂ[X]`. -/
noncomputable def affCoordFwd (x : Pt (affStr n)) : Fin n → ℂ :=
  AffPt.coordMap (AlgHom.id ℂ (MvPolynomial (Fin n) ℂ))
    ((affPtEquiv _).symm ((Pt.homeomorphOfIso (AffineSpace.SpecIso (Fin n) (.of ℂ)).symm (specIso_over n)).symm x))

/-- The inverse: the point with prescribed coordinates. -/
noncomputable def affCoordInv (z : Fin n → ℂ) : Pt (affStr n) :=
  Pt.homeomorphOfIso (AffineSpace.SpecIso (Fin n) (.of ℂ)).symm (specIso_over n) (affPtEquiv _ (MvPolynomial.aeval z))

/-- `P(𝔸^n_ℂ) ≃ₜ ℂ^n`. -/
noncomputable def affPtCoordHomeomorph : Pt (affStr n) ≃ₜ (Fin n → ℂ) where
  toFun := affCoordFwd n
  invFun := affCoordInv n
  left_inv x := by
    rw [affCoordInv, affCoordFwd]
    have : MvPolynomial.aeval (AffPt.coordMap (AlgHom.id ℂ _)
        ((affPtEquiv _).symm ((Pt.homeomorphOfIso (AffineSpace.SpecIso (Fin n) (.of ℂ)).symm (specIso_over n)).symm x))) =
        (affPtEquiv _).symm ((Pt.homeomorphOfIso (AffineSpace.SpecIso (Fin n) (.of ℂ)).symm (specIso_over n)).symm x) := by
      apply MvPolynomial.algHom_ext; intro r; simp [AffPt.coordMap]
    rw [this, Equiv.apply_symm_apply, Homeomorph.apply_symm_apply]
  right_inv z := by
    funext r
    simp [affCoordFwd, affCoordInv, AffPt.coordMap]
  continuous_toFun := by
    have : affCoordFwd n = AffPt.coordMap (AlgHom.id ℂ (MvPolynomial (Fin n) ℂ)) ∘
        (affPtHomeomorph _).symm ∘ (Pt.homeomorphOfIso (AffineSpace.SpecIso (Fin n) (.of ℂ)).symm (specIso_over n)).symm := by
      funext x; simp only [Function.comp, affPtHomeomorph_symm_eq]; rfl
    rw [this]
    exact (continuous_pi fun r => AffPt.continuous_apply _).comp
      ((affPtHomeomorph _).symm.continuous.comp (Pt.homeomorphOfIso (AffineSpace.SpecIso (Fin n) (.of ℂ)).symm (specIso_over n)).symm.continuous)
  continuous_invFun := by
    have : affCoordInv n = Pt.homeomorphOfIso (AffineSpace.SpecIso (Fin n) (.of ℂ)).symm (specIso_over n) ∘ affPtHomeomorph _ ∘
        fun z => MvPolynomial.aeval z := by
      funext z; simp only [Function.comp, affPtHomeomorph_apply]; rfl
    rw [this]
    refine (Pt.homeomorphOfIso (AffineSpace.SpecIso (Fin n) (.of ℂ)).symm (specIso_over n)).continuous.comp ((affPtHomeomorph _).continuous.comp ?_)
    rw [AffPt.continuous_iff]
    intro p
    simpa [MvPolynomial.coe_aeval_eq_eval] using MvPolynomial.continuous_eval p

/-- The homeomorphism preserves the original coordinate functions. -/
lemma affPtCoordHomeomorph_apply (x : Pt (affStr n)) :
    affPtCoordHomeomorph n x = ptCoord n x := by
  funext r
  change affCoordFwd n x r = _
  let y : SpecC ⟶ Spec (.of (MvPolynomial (Fin n) ℂ)) :=
    x.1 ≫ (AffineSpace.SpecIso (Fin n) (.of ℂ)).hom
  obtain ⟨ψ, hψ⟩ := Spec.map_surjective y
  have hx : x.1 = Spec.map ψ ≫ (AffineSpace.SpecIso (Fin n) (.of ℂ)).inv := by
    rw [hψ]; simp [y]
  change (Spec.preimage y).hom (MvPolynomial.X r) = ptCoord n x r
  rw [← hψ, Spec.preimage_map]
  rw [ptCoord, hx, Scheme.Hom.comp_appTop, CommRingCat.comp_apply,
    AffineSpace.SpecIso_inv_appTop_coord, ← CommRingCat.comp_apply, Scheme.ΓSpecIso_naturality]
  simp

/-- A complex point lies in `D(f)` exactly when `f` does not vanish at it. -/
lemma mem_basicOpen_iff {Y : Scheme.{0}} (x : SpecC ⟶ Y) (f : Γ(Y, ⊤)) :
    x default ∈ Y.basicOpen f ↔ (Scheme.ΓSpecIso (.of ℂ)).hom (x.appTop f) ≠ 0 := by
  have h1 : x default ∈ Y.basicOpen f ↔ default ∈ SpecC.basicOpen (x.appTop f) :=
    SetLike.ext_iff.mp (Scheme.preimage_basicOpen x f) default
  rw [h1]
  have h2 : x.appTop f = (Scheme.ΓSpecIso (.of ℂ)).inv ((Scheme.ΓSpecIso (.of ℂ)).hom (x.appTop f)) := by
    simp
  conv_lhs => rw [h2, basicOpen_eq_of_affine]
  refine (PrimeSpectrum.mem_basicOpen _ _).trans ?_
  have hb : ∀ p : PrimeSpectrum ℂ, p.asIdeal = ⊥ := fun p => by
    rw [Subsingleton.elim p ⊥]; rfl
  erw [hb]; simp

/-- Points of `𝔸^n_ℂ` landing in `U_n` are exactly those with some nonzero coordinate. -/
lemma mem_punctured_iff (x : Pt (affStr n)) :
    x.1 default ∈ puncturedOpens SpecC n ↔ ptCoord n x ≠ 0 := by
  rw [puncturedOpens, TopologicalSpace.Opens.mem_iSup]
  simp only [mem_basicOpen_iff, ne_eq, funext_iff, Pi.zero_apply, not_forall]
  rfl

/-- `P(𝔸^n) ≃ₜ ℂ^n` preserving the
coordinate functions, and for `U_n = ⋃ D(x_i)`, `P(U_n) ≃ₜ ℂ^n ∖ {0}` (the actual open
subspace); `P(Spec ℂ)` is one point. -/
theorem analytic_affine_puncture_coordinate_models :
    (∃ e : Pt (affStr n) ≃ₜ (Fin n → ℂ), ∀ x, e x = ptCoord n x) ∧
    (∃ e : Pt ((puncturedOpens SpecC n).ι ≫ affStr n) ≃ₜ ({0}ᶜ : Set (Fin n → ℂ)),
      ∀ y, (e y : Fin n → ℂ) = ptCoord n (Pt.incl (affStr n) _ y)) ∧
    Nonempty (Unique (Pt (𝟙 SpecC))) := by
  refine ⟨⟨affPtCoordHomeomorph n, affPtCoordHomeomorph_apply n⟩, ?_, ⟨inferInstance⟩⟩
  obtain ⟨hemb, hrange⟩ := isOpenEmbedding_incl (affStr n) (puncturedOpens SpecC n)
  have hset : affPtCoordHomeomorph n '' Set.range (Pt.incl (affStr n) (puncturedOpens SpecC n)) =
      ({0}ᶜ : Set (Fin n → ℂ)) := by
    rw [hrange]
    ext z
    constructor
    · rintro ⟨x, hx, rfl⟩
      simp only [Set.mem_compl_iff, Set.mem_singleton_iff, affPtCoordHomeomorph_apply]
      exact (mem_punctured_iff n x).mp hx
    · intro hz
      obtain ⟨x, rfl⟩ := (affPtCoordHomeomorph n).surjective z
      refine ⟨x, ?_, rfl⟩
      rw [Set.mem_ofPred_eq, mem_punctured_iff, ← affPtCoordHomeomorph_apply]
      exact hz
  refine ⟨(hemb.isEmbedding.toHomeomorph.trans ((affPtCoordHomeomorph n).image _)).trans
    (Homeomorph.setCongr hset), fun y => ?_⟩
  change affPtCoordHomeomorph n (Pt.incl _ _ y) = _
  exact affPtCoordHomeomorph_apply n _

end StableAdams.AlgebraicPermutativeCategories
