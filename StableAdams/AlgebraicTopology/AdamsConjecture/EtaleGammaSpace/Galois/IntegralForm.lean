module

public import StableAdams.AlgebraicTopology.AdamsConjecture.GradedPermutative.BaseChange.IntegralComparison
public import StableAdams.AlgebraicTopology.AdamsConjecture.EtaleGammaSpace.LocallyFiniteTypeDomain
public import StableAdams.AlgebraicGeometry.EtaleHomotopy.GaloisAction.EtaleType
import Mathlib.Tactic.Lemma
import StableAdams.AlgebraicTopology.AdamsConjecture.EtaleGammaSpace.UnnormalizedDiagram
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The Galois-symmetry comparison through the integral forms

* `mapEt f = Map(K, ét_C(f))`, `K = ét_C(Spec ℂ)`, for a map `f` out of a degreewise locally
  noetherian simplicial scheme; it is functorial (`mapEt_comp`, `mapEt_id`, `mapEtIso`);
* **the intertwining square** `conj_intertwine`: if `g : X ⟶ X` corresponds under
  `e : X ⟶ X_ℤ × Spec ℂ` to the Galois symmetry `galAct ρ`, then
  `(pre(specH ρ⁻¹) ≫ mapEt g) ≫ mapEt e = mapEt e ≫ conjH ρ`, where
  `conjH = pre(specH ρ⁻¹) ≫ (galH ρ)_*` is the conjugation action on the base change of the
  integral object.

For each actual system `XX ∈ {DGL, EN, SN}`, grading `J` and rigid subset `S`, with
`XZ := rigN (sphereXX Spec ℤ) J S ⋙ forget` and the integral identification `e := intIso_XX J S`:

* the locally-noetherian instances on the actual nerves and on `XZ × Spec ℂ` are **derived** (from
  the paper factors, `GoodFactors`, and from `e`), not assumed (`noeth_*`, `noethBC_*`);
* `eEt_XX J S := Map(K, ét_C(e))`, with inverse `Map(K, ét_C(e⁻¹))` (`eEt_DGL_iso`, `eEt_EN_iso`,
  `eEt_SN_iso`).
-/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite Simplicial MonoidalCategory MonoidalClosed

set_option maxHeartbeats 4000000

namespace StableAdams.AlgebraicPermutativeCategories

namespace EtGamma

open GradedPermCat

variable (Ω : Type) [Field Ω] (C : SSet.{0} ⥤ SSet.{0})

/-! ### Generic comparison -/

section generic

variable {X X' XZ XZ' : SimplicialObject Scheme.{0}}
  [∀ n : SimplexCategoryᵒᵖ, IsLocallyNoetherian (X.obj n)] [∀ n : SimplexCategoryᵒᵖ, IsLocallyNoetherian (X'.obj n)]
  [∀ n : SimplexCategoryᵒᵖ, IsLocallyNoetherian ((baseChange ℂ XZ).obj n)]
  [∀ n : SimplexCategoryᵒᵖ, IsLocallyNoetherian ((baseChange ℂ XZ').obj n)]

/-- `Map(K, ét_C(f))`. -/
noncomputable abbrev mapEt {Y Y' : SimplicialObject Scheme.{0}} [∀ n : SimplexCategoryᵒᵖ, IsLocallyNoetherian (Y.obj n)]
    (f : Y ⟶ Y') : (ihom (Kt Ω C)).obj (StableAdams.EtaleHomotopyType.etC Ω C Y) ⟶ (ihom (Kt Ω C)).obj (StableAdams.EtaleHomotopyType.etC Ω C Y') :=
  (ihom (Kt Ω C)).map (StableAdams.EtaleHomotopyType.etMap C f)

lemma mapEt_comp {Y Y' Y'' : SimplicialObject Scheme.{0}} [∀ n : SimplexCategoryᵒᵖ, IsLocallyNoetherian (Y.obj n)]
    [∀ n : SimplexCategoryᵒᵖ, IsLocallyNoetherian (Y'.obj n)] (f : Y ⟶ Y') (g : Y' ⟶ Y'') :
    mapEt Ω C f ≫ mapEt Ω C g = mapEt Ω C (f ≫ g) := by
  rw [mapEt, mapEt, mapEt, ← Functor.map_comp, StableAdams.EtaleHomotopyType.etMap_comp]

lemma mapEt_id {Y : SimplicialObject Scheme.{0}} [∀ n : SimplexCategoryᵒᵖ, IsLocallyNoetherian (Y.obj n)] :
    mapEt Ω C (𝟙 Y) = 𝟙 _ := by
  rw [mapEt, StableAdams.EtaleHomotopyType.etMap_id, CategoryTheory.Functor.map_id]

/-- `Map(K, ét_C(-))` of an isomorphism. -/
noncomputable def mapEtIso {Y Y' : SimplicialObject Scheme.{0}} [∀ n : SimplexCategoryᵒᵖ, IsLocallyNoetherian (Y.obj n)]
    [∀ n : SimplexCategoryᵒᵖ, IsLocallyNoetherian (Y'.obj n)] (e : Y ≅ Y') :
    (ihom (Kt Ω C)).obj (StableAdams.EtaleHomotopyType.etC Ω C Y) ≅ (ihom (Kt Ω C)).obj (StableAdams.EtaleHomotopyType.etC Ω C Y') where
  hom := mapEt Ω C e.hom
  inv := mapEt Ω C e.inv
  hom_inv_id := by rw [mapEt_comp, e.hom_inv_id, mapEt_id]
  inv_hom_id := by rw [mapEt_comp, e.inv_hom_id, mapEt_id]

/-- **The generic intertwining square.** If `g : X ⟶ X` corresponds under `e : X ⟶ X_ℤ × Spec ℂ` to the
Galois symmetry `galAct ρ`, then the conjugation by `g` corresponds to `conjH ρ`. -/
theorem conj_intertwine (e : X ⟶ baseChange ℂ XZ) (g : X ⟶ X) (ρ : Gal ℂ) (hg : g ≫ e = e ≫ galAct XZ ρ) :
    ((pre (StableAdams.EtaleHomotopyType.specH Ω C ρ⁻¹)).app (StableAdams.EtaleHomotopyType.etC Ω C X) ≫ mapEt Ω C g) ≫ mapEt Ω C e =
      mapEt Ω C e ≫ StableAdams.EtaleHomotopyType.conjH Ω C XZ ρ := by
  simp only [mapEt, StableAdams.EtaleHomotopyType.conjH, StableAdams.EtaleHomotopyType.galH, Category.assoc]
  rw [← CategoryTheory.Functor.map_comp, StableAdams.EtaleHomotopyType.etMap_comp, hg, ← StableAdams.EtaleHomotopyType.etMap_comp,
    CategoryTheory.Functor.map_comp, ← Category.assoc ((ihom _).map (StableAdams.EtaleHomotopyType.etMap C e)),
    (pre (StableAdams.EtaleHomotopyType.specH Ω C ρ⁻¹)).naturality, Category.assoc]

end generic

/-! ### The actual systems -/

variable {n : ℕ} (J : Fin n → ℕ) (S : Finset (Fin n))

/-- The integral nerve `rigN (sphereDGL Spec ℤ) J S ⋙ forget`. -/
noncomputable abbrev XZ_DGL : SimplicialObject Scheme.{0} := rigN (sphereDGL specZ).toGradedPermCat J S ⋙ Over.forget specZ
/-- The integral nerve `rigN (sphereEN Spec ℤ) J S ⋙ forget`. -/
noncomputable abbrev XZ_EN : SimplicialObject Scheme.{0} := rigN (sphereEN specZ).toGradedPermCat J S ⋙ Over.forget specZ
/-- The integral nerve `rigN (sphereSN Spec ℤ) J S ⋙ forget`. -/
noncomputable abbrev XZ_SN : SimplicialObject Scheme.{0} := rigN (sphereSN specZ).toGradedPermCat J S ⋙ Over.forget specZ

instance noeth_DGL (s : SimplexCategoryᵒᵖ) : IsLocallyNoetherian ((rigN fixedDGL J S ⋙ Over.forget specC).obj s) :=
  EtDom.isLocallyNoetherian (toDom.obj (rigL fixedDGL goodFactors_DGL J S)) s
instance noeth_EN (s : SimplexCategoryᵒᵖ) : IsLocallyNoetherian ((rigN fixedEN J S ⋙ Over.forget specC).obj s) :=
  EtDom.isLocallyNoetherian (toDom.obj (rigL fixedEN goodFactors_EN J S)) s
instance noeth_SN (s : SimplexCategoryᵒᵖ) : IsLocallyNoetherian ((rigN fixedSN J S ⋙ Over.forget specC).obj s) :=
  EtDom.isLocallyNoetherian (toDom.obj (rigL fixedSN goodFactors_SN J S)) s

instance noethBC_DGL (s : SimplexCategoryᵒᵖ) : IsLocallyNoetherian ((baseChange ℂ (XZ_DGL J S)).obj s) :=
  isLocallyNoetherian_of_isOpenImmersion ((intIso_DGL J S).inv.app s)
instance noethBC_EN (s : SimplexCategoryᵒᵖ) : IsLocallyNoetherian ((baseChange ℂ (XZ_EN J S)).obj s) :=
  isLocallyNoetherian_of_isOpenImmersion ((intIso_EN J S).inv.app s)
instance noethBC_SN (s : SimplexCategoryᵒᵖ) : IsLocallyNoetherian ((baseChange ℂ (XZ_SN J S)).obj s) :=
  isLocallyNoetherian_of_isOpenImmersion ((intIso_SN J S).inv.app s)

/-- The actual comparison `Map(K, ét_C(intIso_DGL))`. -/
noncomputable abbrev eEt_DGL := mapEt Ω C (intIso_DGL J S).hom
/-- The actual comparison `Map(K, ét_C(intIso_EN))`. -/
noncomputable abbrev eEt_EN := mapEt Ω C (intIso_EN J S).hom
/-- The actual comparison `Map(K, ét_C(intIso_SN))`. -/
noncomputable abbrev eEt_SN := mapEt Ω C (intIso_SN J S).hom

/-- The comparisons are isomorphisms. -/
noncomputable abbrev eEt_DGL_iso := mapEtIso Ω C (intIso_DGL J S)
noncomputable abbrev eEt_EN_iso := mapEtIso Ω C (intIso_EN J S)
noncomputable abbrev eEt_SN_iso := mapEtIso Ω C (intIso_SN J S)

end EtGamma

end StableAdams.AlgebraicPermutativeCategories
