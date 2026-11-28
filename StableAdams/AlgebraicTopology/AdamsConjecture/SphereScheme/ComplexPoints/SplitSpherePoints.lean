module

public import StableAdams.AlgebraicTopology.SimplicialObject.SplitPointed.Basic
public import StableAdams.AlgebraicGeometry.Analytification.ComplexPoints.AffineSpace
public import StableAdams.AlgebraicGeometry.Analytification.ComplexPoints.Products
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.Linter.Style
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Analytic points of the split sphere schemes

* binary coproducts of complex schemes have the disjoint union of the point spaces as their point
  space, so a split pointed scheme `ℂ ⨿ Z` has point space `* ⊔ P(Z)` with a clopen basepoint;
* the point map of the represented smash quotient `X ×_ℂ Y ⟶ ℂ ⨿ (X' ×_ℂ Y')` is, under these
  identifications, exactly the wedge collapse `(* ⊔ P X') × (* ⊔ P Y') ⟶ * ⊔ (P X' × P Y')`, hence a
  quotient map identifying exactly the wedge: the represented smash is the ordinary pointed smash;
* in every degree the point spaces of `D^n`, `S` and of the smash powers `E^{m+1}`, `S^{m+1}` are
  the displayed finite coproducts of products of `ℂ^k`, `ℂ^k ∖ {0}` and points, Hausdorff and
  locally compact (hence compactly generated);
* all structure maps over `ℂ` induce continuous point maps, jointly continuous on products.
-/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Topology

namespace StableAdams.AlgebraicPermutativeCategories

/-! ### Binary coproducts -/

section coprod

variable {X Y : Scheme.{0}} (p : X ⟶ SpecC) (q : Y ⟶ SpecC)

/-- The comparison `P X ⊔ P Y ⟶ P(X ⨿ Y)`. -/
noncomputable def coprodPt : Pt p ⊕ Pt q → Pt (coprod.desc p q) :=
  Sum.elim (Pt.map p coprod.inl (coprod.inl_desc _ _)) (Pt.map q coprod.inr (coprod.inr_desc _ _))

lemma coprodPt_injective : Function.Injective (coprodPt p q) := by
  have hd := (AlgebraicGeometry.isCompl_range_inl_inr X Y).disjoint
  rintro (x | x) (y | y) h
  · exact congrArg Sum.inl (Subtype.ext ((cancel_mono _).mp (congrArg Subtype.val h)))
  · have := congrArg (fun z : Pt (coprod.desc p q) => z.1 default) h
    exact absurd this (Set.disjoint_iff_forall_ne.mp hd ⟨x.1 default, rfl⟩ ⟨y.1 default, rfl⟩)
  · have := congrArg (fun z : Pt (coprod.desc p q) => z.1 default) h
    exact absurd this.symm (Set.disjoint_iff_forall_ne.mp hd ⟨y.1 default, rfl⟩ ⟨x.1 default, rfl⟩)
  · exact congrArg Sum.inr (Subtype.ext ((cancel_mono _).mp (congrArg Subtype.val h)))

lemma coprodPt_surjective : Function.Surjective (coprodPt p q) := by
  intro x
  have hc := (AlgebraicGeometry.isCompl_range_inl_inr X Y).codisjoint.eq_top
  have hx : x.1 default ∈ Set.range (coprod.inl : X ⟶ X ⨿ Y) ∪ Set.range (coprod.inr : Y ⟶ X ⨿ Y) := by
    have : x.1 default ∈ (⊤ : Set (X ⨿ Y : Scheme.{0})) := trivial
    rw [← hc] at this; exact this
  rcases hx with hx | hx
  · have hr := (isOpenEmbedding_Pt_map_of_isOpenImmersion (coprod.desc p q) p coprod.inl (coprod.inl_desc _ _)).2
    obtain ⟨y, hy⟩ : x ∈ Set.range (Pt.map p coprod.inl (coprod.inl_desc _ _)) := by rw [hr]; exact hx
    exact ⟨Sum.inl y, hy⟩
  · have hr := (isOpenEmbedding_Pt_map_of_isOpenImmersion (coprod.desc p q) q coprod.inr (coprod.inr_desc _ _)).2
    obtain ⟨y, hy⟩ : x ∈ Set.range (Pt.map q coprod.inr (coprod.inr_desc _ _)) := by rw [hr]; exact hx
    exact ⟨Sum.inr y, hy⟩

/-- Binary coproducts: `P X ⊔ P Y ≃ₜ P(X ⨿ Y)`
via the coproduct inclusions. -/
noncomputable def coprodPtHomeomorph : Pt p ⊕ Pt q ≃ₜ Pt (coprod.desc p q) :=
  (Equiv.ofBijective _ ⟨coprodPt_injective p q, coprodPt_surjective p q⟩).toHomeomorphOfContinuousOpen
    ((continuous_Pt_map _ _ _ _).sumElim (continuous_Pt_map _ _ _ _))
    (isOpenMap_sum.mpr ⟨(isOpenEmbedding_Pt_map_of_isOpenImmersion (coprod.desc p q) p coprod.inl
      (coprod.inl_desc _ _)).1.isOpenMap, (isOpenEmbedding_Pt_map_of_isOpenImmersion (coprod.desc p q) q
      coprod.inr (coprod.inr_desc _ _)).1.isOpenMap⟩)

lemma coprodPtHomeomorph_inl (x : Pt p) :
    (coprodPtHomeomorph p q (Sum.inl x)).1 = x.1 ≫ coprod.inl := rfl

lemma coprodPtHomeomorph_inr (x : Pt q) :
    (coprodPtHomeomorph p q (Sum.inr x)).1 = x.1 ≫ coprod.inr := rfl

end coprod

/-! ### Split pointed schemes and the represented smash -/

section split

variable {X' Y' : Scheme.{0}} (pX : X' ⟶ SpecC) (pY : Y' ⟶ SpecC)

/-- The unique point of `ℂ`. -/
noncomputable def unitPt : Unit ≃ₜ Pt (𝟙 SpecC) where
  toFun _ := default
  invFun _ := ()
  left_inv _ := rfl
  right_inv _ := Subsingleton.elim _ _
  continuous_toFun := continuous_const
  continuous_invFun := continuous_const

/-- `P(ℂ ⨿ X') ≃ₜ * ⊔ P(X')`, the basepoint being a clopen point. -/
noncomputable def splitPtHomeomorph : Unit ⊕ Pt pX ≃ₜ Pt (splitStr pX) :=
  (Homeomorph.sumCongr (unitPt) (Homeomorph.refl _)).trans (coprodPtHomeomorph (𝟙 SpecC) pX)

lemma splitPtHomeomorph_inl : (splitPtHomeomorph pX (Sum.inl ())).1 = coprod.inl := by
  show (𝟙 SpecC) ≫ coprod.inl = _
  exact Category.id_comp _

lemma splitPtHomeomorph_inr (x : Pt pX) : (splitPtHomeomorph pX (Sum.inr x)).1 = x.1 ≫ coprod.inr := rfl

end split

/-! ### Explicit models in each degree -/

section models

instance locallyCompact_puncture (n : ℕ) : LocallyCompactSpace ({0}ᶜ : Set (Fin n → ℂ)) :=
  isOpen_compl_singleton.locallyCompactSpace

variable (s : SimplexCategory)

/-- Points of `𝔸^n`. -/
noncomputable def affHomeo (n : ℕ) : Pt (affStr n) ≃ₜ (Fin n → ℂ) := affPtCoordHomeomorph n

/-- Points of `U_n = 𝔸^n ∖ 0`. -/
noncomputable def punctHomeo (n : ℕ) :
    Pt ((puncturedOpens SpecC n).ι ≫ affStr n) ≃ₜ ({0}ᶜ : Set (Fin n → ℂ)) :=
  ((analytic_affine_puncture_coordinate_models n).2.1).choose

/-- Smash powers: the complement of the basepoint of `K^{∧(m+2)}_s` has point space
`P(K^{∧(m+1)}{}'_s) × P(K'_s)`. -/
noncomputable def powComplHomeo (K : SplitSimplicial SpecC) (m : ℕ) :
    Pt ((K.smashPow (m + 1)).p s) ≃ₜ Pt ((K.smashPow m).p s) × Pt (K.p s) :=
  prodPtHomeomorph ((K.smashPow m).p s) (K.p s)

end models

/-! ### Main statement -/

end StableAdams.AlgebraicPermutativeCategories
