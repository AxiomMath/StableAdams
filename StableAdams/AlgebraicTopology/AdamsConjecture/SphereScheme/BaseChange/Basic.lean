module

public import StableAdams.AlgebraicTopology.AdamsConjecture.SphereScheme.BaseChange.IntervalCone
public import StableAdams.AlgebraicTopology.SimplicialObject.SplitPointed.BaseChange
public import StableAdams.AlgebraicTopology.AdamsConjecture.SphereScheme.ConeProduct.Basic
import Mathlib.Tactic.Lemma
import StableAdams.CategoryTheory.Extensive.CoproductOfPullbacks
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Base change of the affine and punctured spaces and of the cone models `D^n`, `S`
-/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite

namespace StableAdams.AlgebraicPermutativeCategories

variable {B B' : Scheme.{0}} (b : B' ⟶ B) (n : ℕ)

/-- The base-change map of affine spaces. -/
noncomputable abbrev bcA : AffA B' n ⟶ AffA B n := AffineSpace.map (Fin n) b

lemma bcA_isPullback : IsPullback (bcA b n) (pA B' n) (pA B n) b := AffineSpace.isPullback_map b

lemma bcA_over : bcA b n ≫ pA B n = pA B' n ≫ b := AffineSpace.map_over b

/-- The punctured affine space pulls back to the punctured affine space. -/
lemma preimage_puncturedOpens : bcA b n ⁻¹ᵁ puncturedOpens B n = puncturedOpens B' n := by
  rw [puncturedOpens, puncturedOpens, Scheme.Hom.preimage_iSup]
  congr 1
  funext r
  rw [Scheme.preimage_basicOpen]
  exact congrArg _ (AffineSpace.map_appTop_coord b r)

/-- The base-change map of punctured affine spaces. -/
noncomputable def bcU : AffU B' n ⟶ AffU B n :=
  IsOpenImmersion.lift (puncturedOpens B n).ι ((puncturedOpens B' n).ι ≫ bcA b n) (by
    rw [Scheme.Hom.comp_base, TopCat.coe_comp, Set.range_comp, Scheme.Opens.range_ι,
      Scheme.Opens.range_ι]
    rintro _ ⟨x, hx, rfl⟩
    rw [← preimage_puncturedOpens b n] at hx
    exact hx)

@[reassoc] lemma bcU_ι : bcU b n ≫ (puncturedOpens B n).ι = (puncturedOpens B' n).ι ≫ bcA b n :=
  IsOpenImmersion.lift_fac _ _ _

lemma bcU_over : bcU b n ≫ pU B n = pU B' n ≫ b := by
  rw [pU, pU, ← Category.assoc, bcU_ι, Category.assoc, bcA_over, Category.assoc]

/-- The punctured affine space over `B'` is the base change of that over `B`. -/
lemma bcU_isPullback : IsPullback (bcU b n) (pU B' n) (pU B n) b := by
  have h₁ : IsPullback (bcU b n) (puncturedOpens B' n).ι (puncturedOpens B n).ι (bcA b n) :=
    IsOpenImmersion.isPullback _ _ _ _ (bcU_ι b n).symm (by
      rw [Scheme.Opens.opensRange_ι, Scheme.Opens.opensRange_ι, preimage_puncturedOpens])
  exact h₁.paste_vert (bcA_isPullback b n)

/-- Base change of `D^n` in degree `s`. -/
noncomputable def bcD (s : SimplexCategory) :
    B' ⨿ (sphereSplitD B' n).obj' s ⟶ B ⨿ (sphereSplitD B n).obj' s :=
  coneBcApp b (bcU b n) (bcA b n) s

/-- In every degree, `D^n` over `B'` is the base
change of `D^n` over `B`. -/
theorem bcD_isPullback (s : SimplexCategory) :
    IsPullback (bcD b n s) (splitStr ((sphereSplitD B' n).p s)) (splitStr ((sphereSplitD B n).p s)) b :=
  coneBcApp_isPullback (bcU_isPullback b n) (bcA_isPullback b n) s

/-- The base-change maps of `D^n` commute with every
face and degeneracy operator. -/
theorem bcD_natural {r s : SimplexCategory} (α : r ⟶ s) :
    ((sphereSplitD B' n).map α).hom ≫ bcD b n r = bcD b n s ≫ ((sphereSplitD B n).map α).hom :=
  coneMap_coneBcApp (bcU_over b n) (bcU_ι b n).symm α

/-- Base change of `S` in degree `s`. -/
noncomputable def bcS (s : SimplexCategory) :
    B' ⨿ (sphereSplitS B').obj' s ⟶ B ⨿ (sphereSplitS B).obj' s :=
  coneBcApp b (bcU b 1) b s

/-- The base-change maps of `S` commute with every
face and degeneracy operator. -/
theorem bcS_natural {r s : SimplexCategory} (α : r ⟶ s) :
    ((sphereSplitS B').map α).hom ≫ bcS b r = bcS b s ≫ ((sphereSplitS B).map α).hom :=
  coneMap_coneBcApp (bcU_over b 1) (bcU_over b 1).symm α

/-- `D^n` over `B'` is the base change of `D^n` over
`B`, as split pointed simplicial schemes. -/
noncomputable def bcDsplit : SplitSimplicial.BC (sphereSplitD B' n) (sphereSplitD B n) b where
  φ _ := coprod.map (bcA b n) (Limits.Sigma.map fun _ => bcU b n)
  pb _ := isPullback_coprod (bcA_isPullback b n) (isPullback_sigma fun _ => bcU_isPullback b n)
  natural α := bcD_natural b n α

/-- `S` over `B'` is the base change of `S` over `B`,
as split pointed simplicial schemes. -/
noncomputable def bcSsplit : SplitSimplicial.BC (sphereSplitS B') (sphereSplitS B) b where
  φ _ := coprod.map b (Limits.Sigma.map fun _ => bcU b 1)
  pb _ := isPullback_coprod (IsPullback.of_vert_isIso ⟨by rw [Category.id_comp, Category.comp_id]⟩)
    (isPullback_sigma fun _ => bcU_isPullback b 1)
  natural α := bcS_natural b α

/-- The positive smash powers `E^{m+1}` over `B'` are
the base changes of those over `B`, compatibly with all simplicial operators. -/
noncomputable abbrev bcE (m : ℕ) :
    SplitSimplicial.BC ((sphereSplitD B' 1).smashPow m) ((sphereSplitD B 1).smashPow m) b :=
  (bcDsplit b 1).pow m

/-- The positive smash powers `S^{m+1}` over `B'` are
the base changes of those over `B`, compatibly with all simplicial operators. -/
noncomputable abbrev bcSn (m : ℕ) :
    SplitSimplicial.BC ((sphereSplitS B').smashPow m) ((sphereSplitS B).smashPow m) b :=
  (bcSsplit b).pow m

end StableAdams.AlgebraicPermutativeCategories
