module

public import Mathlib.Algebra.Group.End
public import Mathlib.CategoryTheory.MorphismProperty.LiftingProperty
public import Mathlib.Combinatorics.Quiver.ReflQuiver
public import StableAdams.AlgebraicTopology.SimplicialNerve.Thickening.HomCube
import Mathlib.Tactic.Lemma
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Relative homotopies over maps lifting against monomorphisms

For `p : E ⟶ B` lifting against every monomorphism and `g₁, g₂ : Z ⟶ E` which agree (elementwise)
on a subcomplex `A ⊆ Z`:

* `relCyl A`: the subcomplex `A ⊗ Δ[1] ∪ Z ⊗ ∂Δ[1]` of `Z ⊗ Δ[1]`, and `relDesc` the map from it to
  `E` given by `g₂` over the vertex `1` and by `g₁` elsewhere;
* `lift_htpy_rel`: every homotopy `F : Z ⊗ Δ[1] ⟶ B` from `g₁ ≫ p` to `g₂ ≫ p` which is constant
  (equal to `g₁ ≫ p`) on `A ⊗ Δ[1]` lifts to a homotopy `L : Z ⊗ Δ[1] ⟶ E` from `g₁` to `g₂` with
  `L ≫ p = F`, constant (equal to `g₁`) on `A ⊗ Δ[1]`.
-/

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory Simplicial Opposite
  MorphismProperty

universe w

noncomputable section

namespace StableAdams.GammaSpaceHomotopyTheory.PathObjectSimplicialCategory

open SSet StableAdams.SectionedFibrationClassification

/-! ### Constant simplices of `Δ[1]` -/

/-- `t` is the constant simplex at `1`. -/
def IsOne {U : SimplexCategoryᵒᵖ} (t : (Δ[1] : SSet.{w}).obj U) : Prop :=
  ∀ j, (stdSimplex.objEquiv t).toOrderHom j = 1

/-- `t` is the constant simplex at `0`. -/
def IsZero' {U : SimplexCategoryᵒᵖ} (t : (Δ[1] : SSet.{w}).obj U) : Prop :=
  ∀ j, (stdSimplex.objEquiv t).toOrderHom j = 0

lemma objEquiv_map_apply {U V : SimplexCategoryᵒᵖ} (θ : U ⟶ V) (t : (Δ[1] : SSet.{w}).obj U)
    (j : Fin (V.unop.len + 1)) :
    (stdSimplex.objEquiv ((Δ[1] : SSet.{w}).map θ t)).toOrderHom j =
      (stdSimplex.objEquiv t).toOrderHom (θ.unop.toOrderHom j) := rfl

lemma IsOne.map {U V : SimplexCategoryᵒᵖ} (θ : U ⟶ V) {t : (Δ[1] : SSet.{w}).obj U} (h : IsOne t) :
    IsOne ((Δ[1] : SSet.{w}).map θ t) := fun j => (objEquiv_map_apply θ t j).trans (h _)

lemma IsZero'.map {U V : SimplexCategoryᵒᵖ} (θ : U ⟶ V) {t : (Δ[1] : SSet.{w}).obj U}
    (h : IsZero' t) : IsZero' ((Δ[1] : SSet.{w}).map θ t) :=
  fun j => (objEquiv_map_apply θ t j).trans (h _)

lemma not_isOne_of_isZero' {U : SimplexCategoryᵒᵖ} {t : (Δ[1] : SSet.{w}).obj U} (h : IsZero' t) :
    ¬ IsOne t := fun h' => absurd ((h 0).symm.trans (h' 0)) (by decide)

lemma isOne_cst (U : SimplexCategoryᵒᵖ) : IsOne (CubeNerve.cst.{w} 1 U) := fun _ => rfl

lemma isZero'_cst (U : SimplexCategoryᵒᵖ) : IsZero' (CubeNerve.cst.{w} 0 U) := fun _ => rfl

lemma eq_cst_of_isOne {U : SimplexCategoryᵒᵖ} {t : (Δ[1] : SSet.{w}).obj U} (h : IsOne t) :
    t = CubeNerve.cst 1 U := by
  apply stdSimplex.objEquiv.injective
  ext j : 3
  exact h j

lemma eq_cst_of_isZero' {U : SimplexCategoryᵒᵖ} {t : (Δ[1] : SSet.{w}).obj U} (h : IsZero' t) :
    t = CubeNerve.cst 0 U := by
  apply stdSimplex.objEquiv.injective
  ext j : 3
  exact h j

/-! ### The relative cylinder -/

section Rel

variable {Z : SSet.{w}} (A : Z.Subcomplex)

/-- `A ⊗ Δ[1] ∪ Z ⊗ ∂Δ[1] ⊆ Z ⊗ Δ[1]`. -/
def relCyl : (Z ⊗ Δ[1] : SSet.{w}).Subcomplex where
  obj U := {zt | zt.1 ∈ A.obj U ∨ IsZero' zt.2 ∨ IsOne zt.2}
  map θ zt h := by
    rcases h with h | h | h
    · exact Or.inl (A.map θ h)
    · exact Or.inr (Or.inl (IsZero'.map θ h))
    · exact Or.inr (Or.inr (IsOne.map θ h))

variable {E : SSet.{w}} (g₁ g₂ : Z ⟶ E)
  (hA : ∀ (U : SimplexCategoryᵒᵖ) (z : Z.obj U), z ∈ A.obj U → g₁.app U z = g₂.app U z)

open Classical in
/-- The map on the relative cylinder: `g₂` over `1`, `g₁` elsewhere. -/
def relDescFun (U : SimplexCategoryᵒᵖ) (zt : (relCyl A : SSet.{w}).obj U) : E.obj U :=
  if IsOne zt.1.2 then g₂.app U zt.1.1 else g₁.app U zt.1.1

include hA in
lemma relDescFun_nat {U V : SimplexCategoryᵒᵖ} (θ : U ⟶ V) (zt : (relCyl A : SSet.{w}).obj U) :
    relDescFun A g₁ g₂ V ((relCyl A : SSet.{w}).map θ zt) = E.map θ (relDescFun A g₁ g₂ U zt) := by
  classical
  obtain ⟨⟨z, t⟩, hz⟩ := zt
  change (if IsOne ((Δ[1] : SSet.{w}).map θ t) then g₂.app V (Z.map θ z) else g₁.app V (Z.map θ z)) =
    E.map θ (if IsOne t then g₂.app U z else g₁.app U z)
  by_cases h1 : IsOne t
  · rw [ite_eq_left (IsOne.map θ h1), ite_eq_left h1]
    exact NatTrans.naturality_apply g₂ θ z
  · rw [ite_eq_right h1]
    by_cases h1' : IsOne ((Δ[1] : SSet.{w}).map θ t)
    · rw [ite_eq_left h1', ← NatTrans.naturality_apply g₁ θ z]
      rcases hz with hz | hz | hz
      · exact (hA V _ (A.map θ hz)).symm
      · exact absurd h1' (not_isOne_of_isZero' (IsZero'.map θ hz))
      · exact absurd hz h1
    · rw [ite_eq_right h1']
      exact NatTrans.naturality_apply g₁ θ z

/-- The map `A ⊗ Δ[1] ∪ Z ⊗ ∂Δ[1] ⟶ E`. -/
def relDesc : (relCyl A : SSet.{w}) ⟶ E where
  app U := ↾fun zt => relDescFun A g₁ g₂ U zt
  naturality _ _ θ := ConcreteCategory.hom_ext _ _ fun zt => relDescFun_nat A g₁ g₂ hA θ zt

include hA in
/-- Lift a specified homotopy of the projections, fixing the prescribed
common value of the endpoints on `A`. -/
theorem lift_htpy_rel {B : SSet.{w}} (p : E ⟶ B) (hp : (monomorphisms SSet.{w}).rlp p)
    (F : Z ⊗ Δ[1] ⟶ B) (h0 : ι₀ ≫ F = g₁ ≫ p) (h1 : ι₁ ≫ F = g₂ ≫ p)
    (hF : ∀ (U : SimplexCategoryᵒᵖ) (z : Z.obj U) (t : (Δ[1] : SSet.{w}).obj U),
      z ∈ A.obj U → F.app U (z, t) = p.app U (g₁.app U z)) :
    ∃ L : Z ⊗ Δ[1] ⟶ E, ι₀ ≫ L = g₁ ∧ ι₁ ≫ L = g₂ ∧ L ≫ p = F ∧
      ∀ (U : SimplexCategoryᵒᵖ) (z : Z.obj U) (t : (Δ[1] : SSet.{w}).obj U), z ∈ A.obj U →
        L.app U (z, t) = g₁.app U z := by
  classical
  have : HasLiftingProperty (relCyl A).ι p := hp _ (monomorphisms.infer_property _)
  have sq : CommSq (relDesc A g₁ g₂ hA) (relCyl A).ι p F := ⟨by
    ext U ⟨⟨z, t⟩, hz⟩
    change p.app U (if IsOne t then g₂.app U z else g₁.app U z) = F.app U (z, t)
    rcases hz with inA | atZero | atOne
    · rw [hF U z t inA]
      split_ifs
      · rw [hA U z inA]
      · rfl
    · change IsZero' t at atZero
      rw [ite_eq_right (not_isOne_of_isZero' atZero), eq_cst_of_isZero' atZero]
      exact (ConcreteCategory.congr_hom (NatTrans.congr_app h0 U) z).symm
    · change IsOne t at atOne
      rw [ite_eq_left atOne, eq_cst_of_isOne atOne]
      exact (ConcreteCategory.congr_hom (NatTrans.congr_app h1 U) z).symm⟩
  have key : ∀ (U : SimplexCategoryᵒᵖ) (zt : (Z ⊗ Δ[1] : SSet.{w}).obj U) (h : zt ∈ (relCyl A).obj U),
      sq.lift.app U zt = if IsOne zt.2 then g₂.app U zt.1 else g₁.app U zt.1 := fun U zt h =>
    ConcreteCategory.congr_hom (NatTrans.congr_app sq.fac_left U) ⟨zt, h⟩
  refine ⟨sq.lift, ?_, ?_, sq.fac_right, ?_⟩
  · ext U z
    have h := key U ((ι₀ : Z ⟶ Z ⊗ Δ[1]).app U z) (Or.inr (Or.inl fun _ => rfl))
    refine h.trans ?_
    exact ite_eq_right (not_isOne_of_isZero' fun _ => rfl)
  · ext U z
    have h := key U ((ι₁ : Z ⟶ Z ⊗ Δ[1]).app U z) (Or.inr (Or.inr fun _ => rfl))
    exact h.trans (ite_eq_left fun _ => rfl)
  · intro U z t hz
    refine (key U (z, t) (Or.inl hz)).trans ?_
    split_ifs
    · exact (hA U z hz).symm
    · rfl

end Rel

/-! ### Homotopies of mapping-space families -/

section Adj

variable {K E B N' : SSet.{w}}

/-- The reordering `(K × Δ[1]_h) × Δ[1] ⟶ (K × Δ[1]) × Δ[1]_h`. -/
abbrev swapH (K : SSet.{w}) : (K ⊗ Δ[1]) ⊗ Δ[1] ⟶ (K ⊗ Δ[1]) ⊗ Δ[1] :=
  lift (lift (fst _ _ ≫ fst _ _) (snd _ _)) (fst _ _ ≫ snd _ _)

end Adj

end StableAdams.GammaSpaceHomotopyTheory.PathObjectSimplicialCategory
