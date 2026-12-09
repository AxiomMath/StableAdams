module

public import StableAdams.AlgebraicTopology.Quasicategory.MappingSpace.LoopEdge.FamilyConjugation
import Mathlib.Tactic.Lemma
import StableAdams.AlgebraicTopology.Quasicategory.Cocartesian.HomotopyCategoryFactorization
import StableAdams.AlgebraicTopology.Quasicategory.Equivalence.HomotopyCategory
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# `Δ[1]`-families on `h₂`

* **`family_square`**: for `G : K ⊗ Δ[1] ⟶ L` (`L` a quasicategory) with ends `a = vI 0 ≫ G` and
  `b = vI 1 ≫ G`, every edge `φ : w → w'` of `K` gives the commuting square
  `cls (a φ) ≫ cls (e_{w'}) = cls (e_w) ≫ cls (b φ)` in `h₂L`, where `e_w = G(s₀ w, ι)` is the
  vertical edge (`vEdgeE`). The two triangles are `G(s₁ φ, s₀ ι)` and `G(s₀ φ, s₁ ι)`.
-/

open CategoryTheory Limits MonoidalCategory Simplicial Opposite

universe u

noncomputable section

namespace StableAdams.PicardFundamentalGroup

open SSet StableAdams.SectionedFibrationClassification StableAdams.SectionedFibrationClassification.QCat StableAdams.SectionedFibrationClassification.PrefixSlice

section Family

variable {K L : SSet.{u}} [L.Quasicategory] (G : K ⊗ Δ[1] ⟶ L)

lemma c01δ1 : SimplexCategory.const ⦋0⦌ ⦋1⦌ 0 = SimplexCategory.δ (1 : Fin 2) := by
  ext j : 3; fin_cases j; rfl

lemma c01δ0 : SimplexCategory.const ⦋0⦌ ⦋1⦌ 1 = SimplexCategory.δ (0 : Fin 2) := by
  ext j : 3; fin_cases j; rfl

lemma vEdge_src (a : K ⟶ L) (ha : CoCart.vI K 0 ≫ G = a) (x : K _⦋0⦌) :
    L.δ 1 (vEdge G x) = a.app _ x := by
  rw [← ha, ← vEdge_vtx G x 0, c01δ1]; rfl

lemma vEdge_tgt (b : K ⟶ L) (hb : CoCart.vI K 1 ≫ G = b) (x : K _⦋0⦌) :
    L.δ 0 (vEdge G x) = b.app _ x := by
  rw [← hb, ← vEdge_vtx G x 1, c01δ0]; rfl

/-- The vertical edge `G(s₀ x, ι) : a x → b x`. -/
def vEdgeE (a b : K ⟶ L) (ha : CoCart.vI K 0 ≫ G = a) (hb : CoCart.vI K 1 ≫ G = b) (x : K _⦋0⦌) :
    L.Edge (a.app _ x) (b.app _ x) :=
  SSet.Edge.mk (vEdge G x) (vEdge_src G a ha x) (vEdge_tgt G b hb x)

/-- **The family square.** -/
theorem family_square (a b : K ⟶ L) (ha : CoCart.vI K 0 ≫ G = a) (hb : CoCart.vI K 1 ≫ G = b)
    {w w' : K _⦋0⦌} (φ : K.Edge w w') :
    cls (φ.map a) ≫ cls (vEdgeE G a b ha hb w') = cls (vEdgeE G a b ha hb w) ≫ cls (φ.map b) := by
  -- Δ[1] faces
  have d12 : (Δ[1] : SSet.{u}).δ 2 ((Δ[1] : SSet.{u}).σ 0 ι₁) =
      stdSimplex.objEquiv.symm (SimplexCategory.const ⦋1⦌ ⦋1⦌ 0) := by
    apply stdSimplex.objEquiv.injective; ext j : 3; fin_cases j <;> rfl
  have d10 : (Δ[1] : SSet.{u}).δ 0 ((Δ[1] : SSet.{u}).σ 0 ι₁) = ι₁ := by
    apply stdSimplex.objEquiv.injective; ext j : 3; fin_cases j <;> rfl
  have d11 : (Δ[1] : SSet.{u}).δ 1 ((Δ[1] : SSet.{u}).σ 0 ι₁) = ι₁ := by
    apply stdSimplex.objEquiv.injective; ext j : 3; fin_cases j <;> rfl
  have d22 : (Δ[1] : SSet.{u}).δ 2 ((Δ[1] : SSet.{u}).σ 1 ι₁) = ι₁ := by
    apply stdSimplex.objEquiv.injective; ext j : 3; fin_cases j <;> rfl
  have d20 : (Δ[1] : SSet.{u}).δ 0 ((Δ[1] : SSet.{u}).σ 1 ι₁) =
      stdSimplex.objEquiv.symm (SimplexCategory.const ⦋1⦌ ⦋1⦌ 1) := by
    apply stdSimplex.objEquiv.injective; ext j : 3; fin_cases j <;> rfl
  have d21 : (Δ[1] : SSet.{u}).δ 1 ((Δ[1] : SSet.{u}).σ 1 ι₁) = ι₁ := by
    apply stdSimplex.objEquiv.injective; ext j : 3; fin_cases j <;> rfl
  have e1 : (Δ[1] : SSet.{u}).δ 1 ι₁ = stdSimplex.objEquiv.symm (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0) := by
    apply stdSimplex.objEquiv.injective; ext j : 3; fin_cases j; rfl
  have e0 : (Δ[1] : SSet.{u}).δ 0 ι₁ = stdSimplex.objEquiv.symm (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1) := by
    apply stdSimplex.objEquiv.injective; ext j : 3; fin_cases j; rfl
  -- the diagonal edge `G(φ, ι)`
  have s1 : L.δ 1 (G.app _ (pr φ.edge ι₁)) = a.app _ w := by
    rw [G_face, face_pr, φ.src_eq, e1, ← ha, NatTrans.comp_app, ConcreteCategory.comp_apply, vI_app]
  have s0 : L.δ 0 (G.app _ (pr φ.edge ι₁)) = b.app _ w' := by
    rw [G_face, face_pr, φ.tgt_eq, e0, ← hb, NatTrans.comp_app, ConcreteCategory.comp_apply, vI_app]
  let d : L.Edge (a.app _ w) (b.app _ w') := SSet.Edge.mk _ s1 s0
  -- the two triangles
  let τ₁ : L _⦋2⦌ := G.app _ (pr (K.σ 1 φ.edge) ((Δ[1] : SSet.{u}).σ 0 ι₁))
  let τ₂ : L _⦋2⦌ := G.app _ (pr (K.σ 0 φ.edge) ((Δ[1] : SSet.{u}).σ 1 ι₁))
  have t₁ : cls (φ.map a) ≫ cls (vEdgeE G a b ha hb w') = cls d := by
    refine (tri_iff _ _ _).1 ⟨SSet.Edge.CompStruct.mk τ₁ ?_ ?_ ?_⟩
    · change L.δ 2 τ₁ = a.app _ φ.edge
      rw [G_face, face_pr, face_σ1_two, d12, ← ha, NatTrans.comp_app, ConcreteCategory.comp_apply,
        vI_app]
    · change L.δ 0 τ₁ = G.app _ (pr (K.σ 0 w') ι₁)
      rw [G_face, face_pr, face_σ1_zero, φ.tgt_eq, d10]
    · change L.δ 1 τ₁ = G.app _ (pr φ.edge ι₁)
      rw [G_face, face_pr, face_σ1_one, d11]
  have t₂ : cls (vEdgeE G a b ha hb w) ≫ cls (φ.map b) = cls d := by
    refine (tri_iff _ _ _).1 ⟨SSet.Edge.CompStruct.mk τ₂ ?_ ?_ ?_⟩
    · change L.δ 2 τ₂ = G.app _ (pr (K.σ 0 w) ι₁)
      rw [G_face, face_pr, face_σ0_two, φ.src_eq, d22]
    · change L.δ 0 τ₂ = b.app _ φ.edge
      rw [G_face, face_pr, face_σ0_zero, d20, ← hb, NatTrans.comp_app, ConcreteCategory.comp_apply,
        vI_app]
    · change L.δ 1 τ₂ = G.app _ (pr φ.edge ι₁)
      rw [G_face, face_pr, face_σ0_one, d21]
  exact t₁.trans t₂.symm

end Family

end StableAdams.PicardFundamentalGroup
