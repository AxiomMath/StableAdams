module

public import StableAdams.AlgebraicGeometry.EtaleCohomology.ArtinComparison.Simplicial
public import StableAdams.AlgebraicGeometry.EtaleHomotopy.AnalyticComparison.SingularHypercover.AnalyticPoints
public import StableAdams.AlgebraicGeometry.EtaleHomotopy.RigidHypercover.HomotopyEqualization
public import StableAdams.AlgebraicGeometry.EtaleCohomology.ArtinComparison.ConstantSimplicialScheme
import Mathlib.Algebra.Homology.DerivedCategory.Ext.Basic
import Mathlib.RingTheory.WittVector.IsPoly
import Mathlib.Tactic.Basify
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.ReduceModChar
import Mathlib.Tactic.TypeStar
import StableAdams.AlgebraicTopology.ProHomotopy.RealizationLemma.CochainToProCohomology
import StableAdams.AlgebraicGeometry.EtaleHomotopy.CechComparison.IsHypercover
import StableAdams.AlgebraicGeometry.EtaleCohomology.Hypercover.RigidKilling
import StableAdams.AlgebraicGeometry.EtaleCohomology.Hypercover.Rigid
import Std.Internal.Order.Automation
import Std.Tactic.BVDecide.Normalize.Prop
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The prescribed component map of a constant simplicial scheme, column by column

Let `Y` be a locally noetherian scheme over `Spec ℂ` whose residue fields embed into `ℂ`, and `k` a
field. On `HRRₚ(Y)` the restricted component map `ρ_R : S_h(R) ⟶ π₀(R)` of the constant simplicial
scheme `cY` is, at each `R`, the diagonal of the map of bisimplicial sets

`(p, k) ↦ (Sing_k (R_p^{an}) ⟶ π₀(R_p))`,

whose column `p` is the component map `Sing(R_p^{an}) ⟶ const π₀(R_p)` of the single scheme `R_p`.

* `rigid_refine_through`: an étale surjection onto `R_k` is factored through by a refinement of
  `R` in `HRRₚ(Y)`;
* `constH_succ_eq_zero`: positive-degree cohomology of a constant simplicial set vanishes;
* `compT κ : An ⋙ Sing ⟶ (π₀ ∘ forget) ⋙ const`, the component map of a single object;
* `cBisF`, `cBisF_diag`: the map of bisimplicial sets, whose diagonal is `compNT κ`;
* `proCohIso_col_zero`: a column is a pro-cohomology isomorphism in degree `0` when the component
  map is objectwise bijective on `H⁰`;
* `AnalyticPi0Coh k Z`: the component map `Sing(Z^{an}) ⟶ const π₀(Z)` is bijective on `H⁰`.
-/

noncomputable section

open CategoryTheory Limits Opposite AlgebraicGeometry Simplicial StableAdams.AlgebraicPermutativeCategories

namespace StableAdams.EtaleHomotopyType

namespace Artin

open AnalyticMiddle LiftOver Diag Diag.Assembly SheafCech ConstCoh PathPullback

/-! ### Refinement through an étale surjection -/

section refine

variable {X : Scheme.{0}} [IsLocallyNoetherian X] {Ω : Type} [Field Ω] [IsSepClosed Ω]
  (hΩ₀ : ∀ z : X, Nonempty (X.residueField z ⟶ CommRingCat.of Ω))

include hΩ₀ in
/-- **Refinement through an étale surjection**: if `g : U ⟶ R_k` is étale and surjective, some
`R' ⟶ R` in `HRRₚ(X)` has its degree-`k` component factoring through `g`. -/
theorem rigid_refine_through (R : PointedRigidHypercover Ω X) (k : ℕ) {U : Over X}
    (g : U ⟶ R.obj.W.obj (op ⦋k⦌)) (hg : etSurj X g) :
    ∃ (R' : PointedRigidHypercover Ω X) (f : R' ⟶ R) (h : R'.obj.W.obj (op ⦋k⦌) ⟶ U),
      h ≫ g = f.hom.f.app (op ⦋k⦌) := by
  have hw := isRelPHyper_vRef R.obj.W k g hg
  have hW := isPHyper_of_isRelPHyper (vRefπ R.obj.W k g) (etSurj X) hw
    (RigidHypercover.isPHyper hΩ₀ R.obj)
  obtain ⟨R', φ, κ, hR', hκ⟩ := RigidHypercover.exists_pointed_over_rel R.property
    (vRefπ R.obj.W k g) hw hW
  refine ⟨⟨R', hR'⟩, ObjectProperty.homMk φ, κ.app (op ⦋k⦌) ≫ vRefCol R.obj.W k g, ?_⟩
  refine ((Category.assoc _ _ _).trans
    (congrArg (κ.app (op ⦋k⦌) ≫ ·) (vRefCol_comp R.obj.W k g))).trans ?_
  exact congr_app hκ (op ⦋k⦌)

end refine

/-! ### Constant simplicial sets -/

section const

variable (k : Type) [Field k]

lemma alt_sum_fin (n : ℕ) :
    ∑ i : Fin n, ((-1 : ℤ) ^ (i : ℕ)) = if Even n then 0 else 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last, ih]
    rcases Nat.even_or_odd n with h | h
    · have h' : ¬ Even (n + 1) := Nat.not_even_iff_odd.2 (Even.add_one h)
      simp [h, h', h.neg_one_pow]
    · have h' : Even (n + 1) := Odd.add_one h
      simp [Nat.not_even_iff_odd.2 h, h', h.neg_one_pow]

lemma simpD_const (T : Type) (j : ℕ) (ψ : T → k) :
    simpD k ((Functor.const SimplexCategoryᵒᵖ).obj T) j ψ =
      (∑ i : Fin (j + 2), ((-1 : ℤ) ^ (i : ℕ))) • ψ := by
  funext s
  rw [simpD_apply', Finset.sum_smul, Finset.sum_apply]
  rfl

/-- **Positive-degree cohomology of a constant simplicial set vanishes.** -/
theorem constH_succ_eq_zero (T : Type) (m : ℕ)
    (c : H k ((Functor.const SimplexCategoryᵒᵖ).obj T) (m + 1)) : c = 0 := by
  obtain ⟨φ, rfl⟩ := cls_surj c
  rw [cls_eq_zero_iff]
  have hφ : simpD k ((Functor.const SimplexCategoryᵒᵖ).obj T) (m + 1) φ.1 = 0 := φ.2
  rw [simpD_const, alt_sum_fin] at hφ
  rcases Nat.even_or_odd m with h | h
  · have h3 : ¬ Even (m + 1 + 2) := by
      rw [show m + 1 + 2 = m + 2 + 1 by omega]
      exact Nat.not_even_iff_odd.2 (Even.add_one (by simpa [Nat.even_add] using h))
    simp only [h3, ite_false, one_smul] at hφ
    exact ⟨0, by rw [map_zero]; exact hφ⟩
  · refine ⟨φ.1, ?_⟩
    rw [simpD_const, alt_sum_fin]
    have h2 : ¬ Even (m + 2) := by
      rw [Nat.even_add]; simp only [even_two, iff_true]; exact Nat.not_even_iff_odd.2 h
    simp only [h2, ite_false, one_smul]

end const

/-! ### The component map of a single object -/

section single

variable {B : Scheme.{0}} {An : Over B ⥤ TopCat.{0}} (κ : An ⟶ Over.forget B ⋙ Scheme.forgetToTop)

/-- **The component map** `Sing(An Y) ⟶ const π₀(Y)`, natural in `Y`. -/
def compT : An ⋙ TopCat.toSSet ⟶ (Over.forget B ⋙ pi0) ⋙ Functor.const SimplexCategoryᵒᵖ where
  app Y :=
    { app k := TypeCat.ofHom (simplexComp (κc κ Y) k)
      naturality {k k'} θ := by
        ext σ
        change simplexComp (κc κ Y) k' ((TopCat.toSSet.obj (An.obj Y)).map θ σ) =
          simplexComp (κc κ Y) k σ
        rw [simplexComp_eq (κc κ Y) k σ
          (Convexity.StdSimplex.map θ.unop (Convexity.StdSimplex.single 0))]
        rfl }
  naturality {Y Y'} φ := by
    ext k σ
    change compOf (κc κ Y' (An.map φ _)) = _
    rw [κc_natural]
    rfl

variable {J : Type*} [Category J] (F : J ⥤ (SimplexCategoryᵒᵖ ⥤ Over B))

variable (An) in
/-- `(p, k) ↦ Sing_k (An (F j)_p)`. -/
abbrev sBisF : J ⥤ Bis := F ⋙ (Functor.whiskeringRight _ _ _).obj (An ⋙ TopCat.toSSet)

variable (B) in
/-- `(p, k) ↦ π₀((F j)_p)`. -/
abbrev pBisF : J ⥤ Bis :=
  F ⋙ (Functor.whiskeringRight _ _ _).obj ((Over.forget B ⋙ pi0) ⋙ Functor.const SimplexCategoryᵒᵖ)

/-- **The bisimplicial component map.** -/
def cBisF : sBisF An F ⟶ pBisF B F :=
  Functor.whiskerLeft F ((Functor.whiskeringRight _ _ _).map (compT κ))

/-- The diagonal of `pBisF` is `π₀` of the diagonal objects. -/
def diagPIso : pBisF B F ⋙ Diag.diagF ≅ F ⋙ piDiag B :=
  NatIso.ofComponents (fun j => NatIso.ofComponents (fun _ => Iso.refl _) (fun {k k'} θ => by
    refine (Category.comp_id _).trans ((?_ : _ = _).trans (Category.id_comp _).symm)
    exact Category.comp_id _)) (fun f => by
      ext k : 2
      rfl)

lemma cBisF_diag : Functor.whiskerRight (cBisF κ F) Diag.diagF ≫ (diagPIso F).hom =
    (Iso.refl (sBisF An F ⋙ Diag.diagF)).hom ≫ Functor.whiskerLeft F (compNT κ) := by
  ext j k : 3
  exact (Category.comp_id _).trans (Category.id_comp _).symm

variable {F} {k : Type} [Field k] (G : J ⥤ Over B)

/-- **A column in degree `0`** from objectwise bijectivity. -/
theorem proCohIso_col_zero (h0 : ∀ j, Function.Bijective (Hmap k ((compT κ).app (G.obj j)) 0)) :
    ProCohIso k (Functor.whiskerLeft G (compT κ)) 0 :=
  proCohIso_of_bijective _ 0 h0

end single

/-! ### Local hypotheses on single complex schemes -/

variable (k : Type) [Field k]

/-- **The `H⁰` component comparison** of a single complex scheme: the component map
`Sing(Z^{an}) ⟶ const π₀(Z)` is bijective on `H⁰(-; k)`. -/
def AnalyticPi0Coh (Z : Over SpecC) : Prop :=
  Function.Bijective (Hmap k ((compT ptκ).app Z) 0)

section artin

variable (Y : Over SpecC) [IsLocallyNoetherian Y.left]
  (hres : ∀ z : Y.left, Nonempty (Y.left.residueField z ⟶ CommRingCat.of ℂ))

/-- The lifted terms of the constant hypercoverings: `R ↦ (p ↦ R_p ⟶ Y ⟶ Spec ℂ)`. -/
abbrev FY : PointedRigidHypercover ℂ Y.left ⥤ (SimplexCategoryᵒᵖ ⥤ Over SpecC) :=
  cE Y ⋙ hypOverF ⋙ bisimplicialDiag

/-- The degree-`p` term of `FY R` is étale over `Y`. -/
lemma FY_obj_hom (R : PointedRigidHypercover ℂ Y.left) (p : ℕ) :
    ((FY Y).obj R).obj (op ⦋p⦌) = Over.mk ((R.obj.W.obj (op ⦋p⦌)).hom ≫ Y.hom) := rfl

/-- The terms of a rigid hypercovering of a scheme locally of finite type over `ℂ` are locally of
finite type over `ℂ`. -/
lemma FY_lft [LocallyOfFiniteType Y.hom] (R : PointedRigidHypercover ℂ Y.left) (p : ℕ) :
    LocallyOfFiniteType (((FY Y).obj R).obj (op ⦋p⦌)).hom := by
  have := rigidEtaleAll R.obj (op ⦋p⦌)
  change LocallyOfFiniteType ((R.obj.W.obj (op ⦋p⦌)).hom ≫ Y.hom)
  infer_instance

attribute [local instance] CategoryTheory.HasExt.standard

end artin

end Artin

end StableAdams.EtaleHomotopyType
