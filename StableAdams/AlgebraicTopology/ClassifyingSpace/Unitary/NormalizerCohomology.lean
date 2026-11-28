module

public import StableAdams.AlgebraicTopology.BarConstruction.Shapiro.KernelRestriction
public import StableAdams.AlgebraicTopology.ClassifyingSpace.Torus.MatrixTorusWeylInvariants
import Mathlib.Analysis.Normed.Algebra.GelfandRadius
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.Measurability.Init
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The rational cohomology ring of the compact monomial normalizer bar

For every finite index type `ι` (including the empty one), restriction along the inclusion
`T_ι^c → N_ι^c` of the compact torus into the compact monomial normalizer induces an injective ring
homomorphism `⨁ₖ H^{2k}(B_sing N_ι^c; ℚ) → ⨁ₖ H^{2k}(B_sing T_ι^c; ℚ)` whose image is the
Weyl-invariant classes. Under `H^*(B_sing T_ι^c; ℚ) ≅ ℚ[X_i]` these are the symmetric polynomials,
so `⨁ₖ H^{2k}(B_sing N_ι^c; ℚ) ≅ ℚ[X_i]^{Σ_ι} ≅ ℚ[e₁, …, e_n]`, and the odd rational cohomology of
`B_sing N_ι^c` vanishes.
-/

noncomputable section

open CategoryTheory MvPolynomial
open scoped Simplicial

namespace StableAdams.ConnectiveComplexKTheory

variable (ι : Type) [Fintype ι] [DecidableEq ι]

/-- The inclusion `T_ι^c → N_ι^c`. -/
def torusInclN : torusU ι →* (uLift ι).N :=
  (normPerm (ι := ι)).ker.subtype.comp (kerTorusEquiv ι).symm.toMonoidHom

theorem continuous_torusInclN : Continuous (torusInclN ι) :=
  continuous_subtype_val.comp (continuous_kerTorusEquiv_symm ι)

theorem torusInclN_apply (t : torusU ι) : ((torusInclN ι t : (uLift ι).N) : UG ι) = (t : UG ι) :=
  rfl

/-- The bar isomorphism `B(ker π) ≅ B T_ι^c`. -/
abbrev kerBarIso : singBar (normPerm (ι := ι)).ker ≅ singBar (torusU ι) :=
  singBarIsoOfMulEquiv (kerTorusEquiv ι) (continuous_kerTorusEquiv ι)
    (continuous_kerTorusEquiv_symm ι)

/-- The bar map of the inclusion `T_ι^c → N_ι^c`. -/
abbrev torusInclBar : singBar (torusU ι) ⟶ singBar (uLift ι).N :=
  singBarMap (torusInclN ι) (continuous_torusInclN ι)

theorem torusInclBar_eq : torusInclBar ι = (kerBarIso ι).inv ≫ resMap normPerm :=
  singBarMap_comp _ _ _ _

theorem kerTorusEquiv_kerConj (σ : WeylGrp ι) :
    (kerTorusEquiv ι).toMonoidHom.comp (kerConj normPerm normSection σ) =
      (weylConj ι σ).comp (kerTorusEquiv ι).toMonoidHom := by
  ext k
  rfl

theorem kerBarIso_weyl (σ : WeylGrp ι) :
    singBarMap (kerConj normPerm normSection σ) (continuous_kerConj _ _ σ) ≫ (kerBarIso ι).hom =
      (kerBarIso ι).hom ≫ singBarMap (weylConj ι σ) (continuous_weylConj ι σ) := by
  refine (singBarMap_comp _ _ _ _).symm.trans ((singBarMap_congr (kerTorusEquiv_kerConj ι σ) _
    ((continuous_weylConj ι σ).comp (continuous_kerTorusEquiv ι))).trans ?_)
  exact singBarMap_comp _ _ _ _

theorem weyl_kerBarIso_inv (σ : Equiv.Perm ι) :
    singBarMap (weylConj ι σ) (continuous_weylConj ι σ) ≫ (kerBarIso ι).inv =
      (kerBarIso ι).inv ≫ singBarMap (kerConj normPerm normSection (show WeylGrp ι from σ))
        (continuous_kerConj _ _ _) := by
  rw [Iso.eq_inv_comp, ← Category.assoc, ← kerBarIso_weyl ι σ, Category.assoc, Iso.hom_inv_id,
    Category.comp_id]

/-! ### Degreewise restriction -/

theorem HQmap_torusInclBar_injective (m : ℕ) : Function.Injective (HQmap (torusInclBar ι) m).hom := by
  rw [torusInclBar_eq, HQmap_comp]
  intro a b h
  apply HQmap_res_injective normPerm continuous_normPerm normSection normPerm_normSection m
  exact (HQmapLinearEquiv (kerBarIso ι).symm m).injective h

/-- **Image of restriction in each degree**: exactly the Weyl-invariant classes. -/
theorem range_HQmap_torusInclBar (m : ℕ) (y : HQ (singBar (torusU ι)) m) :
    (∃ x, HQmap (torusInclBar ι) m x = y) ↔
      ∀ σ, HQmap (singBarMap (weylConj ι σ) (continuous_weylConj ι σ)) m y = y := by
  constructor
  · rintro ⟨x, rfl⟩ σ
    rw [torusInclBar_eq, HQmap_comp, ConcreteCategory.comp_apply, ← ConcreteCategory.comp_apply,
      ← HQmap_comp, weyl_kerBarIso_inv, HQmap_comp, ConcreteCategory.comp_apply]
    exact congrArg _ (kerCoh_res normPerm continuous_normPerm normSection normPerm_normSection σ m x)
  · intro hy
    let β := HQmap (kerBarIso ι).hom m y
    have hβ : ∀ σ, kerCoh normPerm normSection σ m β = β := fun σ => by
      change HQmap _ m (HQmap _ m y) = HQmap _ m y
      rw [← ConcreteCategory.comp_apply, ← HQmap_comp, kerBarIso_weyl, HQmap_comp,
        ConcreteCategory.comp_apply, hy σ]
    obtain ⟨α, hα⟩ := exists_res_eq_of_invariant normPerm continuous_normPerm normSection
      normPerm_normSection m β hβ
    refine ⟨α, ?_⟩
    rw [torusInclBar_eq, HQmap_comp, ConcreteCategory.comp_apply, hα]
    change (HQmap (kerBarIso ι).hom m ≫ HQmap (kerBarIso ι).inv m) y = y
    rw [← HQmap_comp, (kerBarIso ι).inv_hom_id, HQmap_id]
    rfl

/-! ### The cohomology ring -/

/-- **Odd rational cohomology of the compact normalizer bar vanishes.** -/
theorem HQ_normalizerBar_odd_eq_zero (k : ℕ) (α : HQ (singBar (uLift ι).N) (2 * k + 1)) : α = 0 :=
  HQmap_torusInclBar_injective ι _ (by rw [map_zero]; exact HQ_torusU_odd_eq_zero ι k _)

lemma evMap_apply_component {K L : SSet.{0}} (f : K ⟶ L) (x : EvenCoh L) (k : ℕ) :
    evMap f x k = HQmap f (2 * k) (x k) := by
  induction x using DirectSum.induction_on with
  | zero => rw [map_zero, DirectSum.zero_apply, DirectSum.zero_apply, map_zero]
  | of j a =>
    erw [evMap_evOf]
    by_cases h : j = k
    · subst h
      erw [DirectSum.of_eq_same, DirectSum.of_eq_same]
    · change (DirectSum.of (EvC K) j _) k = HQmap f (2 * k) ((DirectSum.of (EvC L) j a) k)
      rw [DirectSum.of_eq_of_ne j k _ (Ne.symm h), DirectSum.of_eq_of_ne j k _ (Ne.symm h), map_zero]
  | add x y hx hy => rw [map_add, DirectSum.add_apply, DirectSum.add_apply, hx, hy, map_add]

/-- Restriction along `T_ι^c ⊂ N_ι^c` on even rational cohomology rings. -/
abbrev resEv : EvenCoh (singBar (uLift ι).N) →+* EvenCoh (singBar (torusU ι)) :=
  evMap (torusInclBar ι)

/-- **Restriction to the torus is injective on even cohomology.** -/
theorem resEv_injective : Function.Injective (resEv ι) := by
  intro x y h
  refine DFinsupp.ext fun k => HQmap_torusInclBar_injective ι (2 * k) ?_
  have := congrArg (fun z : EvenCoh (singBar (torusU ι)) => z k) h
  simp only [evMap_apply_component] at this
  exact this

/-- **The image of restriction is the Weyl-invariant classes.** -/
theorem mem_range_resEv (y : EvenCoh (singBar (torusU ι))) :
    (∃ x, resEv ι x = y) ↔ ∀ σ, weylEv ι σ y = y := by
  classical
  constructor
  · rintro ⟨x, rfl⟩ σ
    refine DFinsupp.ext fun k => ?_
    rw [weylEv, evMap_apply_component, evMap_apply_component]
    exact (range_HQmap_torusInclBar ι (2 * k) _).1 ⟨x k, rfl⟩ σ
  · intro hy
    have hk : ∀ k, ∃ x, HQmap (torusInclBar ι) (2 * k) x = y k := fun k =>
      (range_HQmap_torusInclBar ι (2 * k) (y k)).2 fun σ => by
        have := congrArg (fun z : EvenCoh (singBar (torusU ι)) => z k) (hy σ)
        simp only [weylEv, evMap_apply_component] at this
        exact this
    refine ⟨∑ k ∈ y.support, evOf _ k (hk k).choose, ?_⟩
    rw [map_sum]
    conv_rhs => rw [← DirectSum.sum_support_of y]
    refine Finset.sum_congr rfl fun k _ => ?_
    erw [evMap_evOf, (hk k).choose_spec]

theorem resEv_mem_symmetric (x : EvenCoh (singBar (uLift ι).N)) :
    (torusUCohomologyAlgEquiv ι).symm (resEv ι x) ∈ symmetricSubalgebra ι ℚ := by
  rw [← weylEv_invariant_iff_symmetric, AlgEquiv.apply_symm_apply]
  exact (mem_range_resEv ι _).1 ⟨x, rfl⟩

end StableAdams.ConnectiveComplexKTheory
