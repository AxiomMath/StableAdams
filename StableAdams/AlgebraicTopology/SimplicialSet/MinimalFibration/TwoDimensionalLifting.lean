module

public import Mathlib.AlgebraicTopology.SimplicialSet.AnodyneExtensions.Basic
public import Mathlib.CategoryTheory.Monoidal.Mon
public import Mathlib.Combinatorics.Quiver.ReflQuiver
import Mathlib.AlgebraicTopology.SimplicialSet.AnodyneExtensions.PushoutProduct
import Mathlib.Tactic.Lemma
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Two-dimensional lifting against Kan fibrations

Lifting along a Kan fibration against the pushout-product inclusions
`S × Δ[2] ∪ X × Λ[2, k] ⟶ X × Δ[2]`, with the map on `X × Λ[2, k]` given by its two edges
(`lift_horn₂₀`, `lift_horn₂₁`, `lift_horn₂₂`). These are the inputs for the theory of minimal
fibrations.
-/

open CategoryTheory Limits MonoidalCategory Simplicial HomotopicalAlgebra Opposite
open CartesianMonoidalCategory

universe u

namespace StableAdams.GammaSpaceHomotopyTheory

namespace KanQuillen

open SSet SSet.modelCategoryQuillen

variable {E B : SSet.{u}} (p : E ⟶ B)

/-- Lifting against `S × Y ∪ X × T ⟶ X × Y` for anodyne `T ⟶ Y`. -/
lemma lift_unionProd [Fibration p] {X Y : SSet.{u}} (S : X.Subcomplex) (T : Y.Subcomplex)
    (hT : anodyneExtensions T.ι) (f : X ⊗ (T : SSet.{u}) ⟶ E) (g : (S : SSet.{u}) ⊗ Y ⟶ E)
    (w : S.ι ▷ _ ≫ f = _ ◁ T.ι ≫ g) (b : X ⊗ Y ⟶ B)
    (hf : X ◁ T.ι ≫ b = f ≫ p) (hg : S.ι ▷ Y ≫ b = g ≫ p) :
    ∃ l : X ⊗ Y ⟶ E, X ◁ T.ι ≫ l = f ∧ S.ι ▷ Y ≫ l = g ∧ l ≫ p = b := by
  have hU := anodyneExtensions_unionProd_ι S T hT
  have := hU _ (mem_fibrations p)
  have sq : CommSq ((Subcomplex.unionProd.isPushout S T).desc f g w) (S.unionProd T).ι p b := ⟨by
    apply (Subcomplex.unionProd.isPushout S T).hom_ext
    · rw [IsPushout.inl_desc_assoc, Subcomplex.unionProd.ι₁_ι_assoc, hf]
    · rw [IsPushout.inr_desc_assoc, Subcomplex.unionProd.ι₂_ι_assoc, hg]⟩
  refine ⟨sq.lift, ?_, ?_, sq.fac_right⟩
  · rw [← Subcomplex.unionProd.ι₁_ι, Category.assoc, sq.fac_left, IsPushout.inl_desc]
  · rw [← Subcomplex.unionProd.ι₂_ι, Category.assoc, sq.fac_left, IsPushout.inr_desc]

/-- Lifting against `S × Δ[2] ∪ X × Λ[2, k] ⟶ X × Δ[2]`, the horn presented as a pushout of two
edges. -/
lemma lift_horn₂ [Fibration p] {X : SSet.{u}} (S : X.Subcomplex) (k : Fin 3)
    {e₁ e₂ : Δ[1] ⟶ (Λ[2, k] : SSet.{u})} {j₁ j₂ : Δ[0] ⟶ Δ[1]}
    (hsq : IsPushout j₁ j₂ e₁ e₂) (a b : X ⊗ Δ[1] ⟶ E) (hab : X ◁ j₁ ≫ a = X ◁ j₂ ≫ b)
    (g : (S : SSet.{u}) ⊗ Δ[2] ⟶ E)
    (ha : S.ι ▷ _ ≫ a = _ ◁ (e₁ ≫ Λ[2, k].ι) ≫ g) (hb : S.ι ▷ _ ≫ b = _ ◁ (e₂ ≫ Λ[2, k].ι) ≫ g)
    (β : X ⊗ Δ[2] ⟶ B) (hβa : X ◁ (e₁ ≫ Λ[2, k].ι) ≫ β = a ≫ p)
    (hβb : X ◁ (e₂ ≫ Λ[2, k].ι) ≫ β = b ≫ p) (hβg : S.ι ▷ _ ≫ β = g ≫ p) :
    ∃ Φ : X ⊗ Δ[2] ⟶ E, X ◁ (e₁ ≫ Λ[2, k].ι) ≫ Φ = a ∧ X ◁ (e₂ ≫ Λ[2, k].ι) ≫ Φ = b ∧
      S.ι ▷ _ ≫ Φ = g ∧ Φ ≫ p = β := by
  have hX : IsPushout (X ◁ j₁) (X ◁ j₂) (X ◁ e₁) (X ◁ e₂) := hsq.map (tensorLeft X)
  have hS : IsPushout ((S : SSet.{u}) ◁ j₁) ((S : SSet.{u}) ◁ j₂) ((S : SSet.{u}) ◁ e₁)
      ((S : SSet.{u}) ◁ e₂) := hsq.map (tensorLeft (S : SSet.{u}))
  obtain ⟨l, hl₁, hl₂, hl₃⟩ := lift_unionProd p S Λ[2, k] (anodyneExtensions.horn_ι k)
    (hX.desc a b hab) g (by
      apply hS.hom_ext
      · rw [whisker_exchange_assoc, IsPushout.inl_desc, ha, whiskerLeft_comp_assoc]
      · rw [whisker_exchange_assoc, IsPushout.inr_desc, hb, whiskerLeft_comp_assoc]) β (by
      apply hX.hom_ext
      · rw [IsPushout.inl_desc_assoc, ← hβa, whiskerLeft_comp_assoc]
      · rw [IsPushout.inr_desc_assoc, ← hβb, whiskerLeft_comp_assoc]) hβg
  refine ⟨l, ?_, ?_, hl₂, hl₃⟩
  · rw [whiskerLeft_comp_assoc, hl₁, IsPushout.inl_desc]
  · rw [whiskerLeft_comp_assoc, hl₁, IsPushout.inr_desc]

/-! ### Vertices and constant maps -/

/-- The vertex `i` of `Δ[m]`, as the section `X ⟶ X × Δ[m]`. -/
noncomputable abbrev vtx {X : SSet.{u}} {m : ℕ} (i : Fin (m + 1)) : X ⟶ X ⊗ Δ[m] :=
  lift (𝟙 X) (SSet.const (stdSimplex.obj₀Equiv.symm i))

lemma whiskerLeft_const {X Y : SSet.{u}} {m : ℕ} (i : Fin (m + 1)) :
    X ◁ (SSet.const (stdSimplex.obj₀Equiv.symm i) : Y ⟶ Δ[m]) = fst X Y ≫ vtx i := by
  apply CartesianMonoidalCategory.hom_ext <;> simp

lemma vtx_whiskerLeft {X : SSet.{u}} {m k : ℕ} (i : Fin (m + 1)) (f : Δ[m] ⟶ Δ[k]) :
    vtx i ≫ X ◁ f = vtx (stdSimplex.obj₀Equiv (f.app _ (stdSimplex.obj₀Equiv.symm i))) := by
  apply CartesianMonoidalCategory.hom_ext
  · simp
  · simp only [Category.assoc, whiskerLeft_snd, lift_snd_assoc, const_comp, lift_snd]
    congr 1
    exact (stdSimplex.obj₀Equiv.symm_apply_apply _).symm

lemma ι₀_eq_vtx {X : SSet.{u}} : (ι₀ : X ⟶ X ⊗ Δ[1]) = vtx 0 := rfl

lemma ι₁_eq_vtx {X : SSet.{u}} : (ι₁ : X ⟶ X ⊗ Δ[1]) = vtx 1 := rfl

lemma whiskerLeft_δ_one {X : SSet.{u}} :
    X ◁ (stdSimplex.δ (1 : Fin 2) : Δ[0] ⟶ Δ[1]) = fst X _ ≫ ι₀ := by
  rw [stdSimplex.δ_one_eq_const, whiskerLeft_const]
  rfl

lemma whiskerLeft_δ_zero {X : SSet.{u}} :
    X ◁ (stdSimplex.δ (0 : Fin 2) : Δ[0] ⟶ Δ[1]) = fst X _ ≫ ι₁ := by
  rw [stdSimplex.δ_zero_eq_const, whiskerLeft_const]
  rfl

/-! ### Edges of `Δ[2]` -/

section Edges

variable {X : SSet.{u}}

@[reassoc]
lemma ι₀_δ₂ : ι₀ ≫ X ◁ stdSimplex.δ (2 : Fin 3) = vtx 0 := by rw [ι₀_eq_vtx, vtx_whiskerLeft]; rfl

@[reassoc]
lemma ι₁_δ₂ : ι₁ ≫ X ◁ stdSimplex.δ (2 : Fin 3) = vtx 1 := by rw [ι₁_eq_vtx, vtx_whiskerLeft]; rfl

@[reassoc]
lemma ι₀_δ₁ : ι₀ ≫ X ◁ stdSimplex.δ (1 : Fin 3) = vtx 0 := by rw [ι₀_eq_vtx, vtx_whiskerLeft]; rfl

@[reassoc]
lemma ι₁_δ₁ : ι₁ ≫ X ◁ stdSimplex.δ (1 : Fin 3) = vtx 2 := by rw [ι₁_eq_vtx, vtx_whiskerLeft]; rfl

@[reassoc]
lemma ι₀_δ₀ : ι₀ ≫ X ◁ stdSimplex.δ (0 : Fin 3) = vtx 1 := by rw [ι₀_eq_vtx, vtx_whiskerLeft]; rfl

@[reassoc]
lemma ι₁_δ₀ : ι₁ ≫ X ◁ stdSimplex.δ (0 : Fin 3) = vtx 2 := by rw [ι₁_eq_vtx, vtx_whiskerLeft]; rfl

lemma δ₂_σ₁ : (stdSimplex.δ (2 : Fin 3) ≫ stdSimplex.σ (1 : Fin 2) : Δ[1] ⟶ Δ[1]) = 𝟙 _ := by
  decide

lemma δ₁_σ₁ : (stdSimplex.δ (1 : Fin 3) ≫ stdSimplex.σ (1 : Fin 2) : Δ[1] ⟶ Δ[1]) = 𝟙 _ := by
  decide

lemma δ₀_σ₁ : (stdSimplex.δ (0 : Fin 3) ≫ stdSimplex.σ (1 : Fin 2) : Δ[1] ⟶ Δ[1]) =
    SSet.const (stdSimplex.obj₀Equiv.symm 1) := by
  decide

lemma δ₁_σ₀ : (stdSimplex.δ (1 : Fin 3) ≫ stdSimplex.σ (0 : Fin 2) : Δ[1] ⟶ Δ[1]) = 𝟙 _ := by
  decide

lemma δ₀_σ₀ : (stdSimplex.δ (0 : Fin 3) ≫ stdSimplex.σ (0 : Fin 2) : Δ[1] ⟶ Δ[1]) = 𝟙 _ := by
  decide

lemma δ₂_σ₀ : (stdSimplex.δ (2 : Fin 3) ≫ stdSimplex.σ (0 : Fin 2) : Δ[1] ⟶ Δ[1]) =
    SSet.const (stdSimplex.obj₀Equiv.symm 0) := by
  decide

/-- `X × (v ⟶ Δ[1])` for a constant map at a vertex is the projection followed by that vertex. -/
lemma whiskerLeft_const_comp {Y Z : SSet.{u}} (i : Fin 2) (h : Y ⊗ Δ[1] ⟶ Z) :
    Y ◁ (SSet.const (stdSimplex.obj₀Equiv.symm i) : Δ[1] ⟶ Δ[1]) ≫ h = fst _ _ ≫ vtx i ≫ h := by
  rw [whiskerLeft_const, Category.assoc]

end Edges

variable [Fibration p] {X : SSet.{u}} (S : X.Subcomplex)

/-- Filling `Λ[2, 0]`: edges `01 = a`, `02 = b` agreeing at `0`. -/
lemma lift_horn₂₀ (a b : X ⊗ Δ[1] ⟶ E) (hab : ι₀ ≫ a = ι₀ ≫ b) (g : (S : SSet.{u}) ⊗ Δ[2] ⟶ E)
    (ha : S.ι ▷ _ ≫ a = _ ◁ stdSimplex.δ (2 : Fin 3) ≫ g)
    (hb : S.ι ▷ _ ≫ b = _ ◁ stdSimplex.δ (1 : Fin 3) ≫ g) (β : X ⊗ Δ[2] ⟶ B)
    (hβa : X ◁ stdSimplex.δ (2 : Fin 3) ≫ β = a ≫ p)
    (hβb : X ◁ stdSimplex.δ (1 : Fin 3) ≫ β = b ≫ p) (hβg : S.ι ▷ _ ≫ β = g ≫ p) :
    ∃ Φ : X ⊗ Δ[2] ⟶ E, X ◁ stdSimplex.δ (2 : Fin 3) ≫ Φ = a ∧
      X ◁ stdSimplex.δ (1 : Fin 3) ≫ Φ = b ∧ S.ι ▷ _ ≫ Φ = g ∧ Φ ≫ p = β := by
  have := lift_horn₂ p S 0 horn₂₀.isPushout a b
    (by rw [whiskerLeft_δ_one, Category.assoc, Category.assoc, hab]) g
    (by rwa [horn.ι_ι]) (by rwa [horn.ι_ι]) β (by rwa [horn.ι_ι]) (by rwa [horn.ι_ι]) hβg
  simpa only [horn.ι_ι] using this

/-- Filling `Λ[2, 1]`: edges `01 = a`, `12 = b` with `a` ending where `b` starts. -/
lemma lift_horn₂₁ (a b : X ⊗ Δ[1] ⟶ E) (hab : ι₁ ≫ a = ι₀ ≫ b) (g : (S : SSet.{u}) ⊗ Δ[2] ⟶ E)
    (ha : S.ι ▷ _ ≫ a = _ ◁ stdSimplex.δ (2 : Fin 3) ≫ g)
    (hb : S.ι ▷ _ ≫ b = _ ◁ stdSimplex.δ (0 : Fin 3) ≫ g) (β : X ⊗ Δ[2] ⟶ B)
    (hβa : X ◁ stdSimplex.δ (2 : Fin 3) ≫ β = a ≫ p)
    (hβb : X ◁ stdSimplex.δ (0 : Fin 3) ≫ β = b ≫ p) (hβg : S.ι ▷ _ ≫ β = g ≫ p) :
    ∃ Φ : X ⊗ Δ[2] ⟶ E, X ◁ stdSimplex.δ (2 : Fin 3) ≫ Φ = a ∧
      X ◁ stdSimplex.δ (0 : Fin 3) ≫ Φ = b ∧ S.ι ▷ _ ≫ Φ = g ∧ Φ ≫ p = β := by
  have := lift_horn₂ p S 1 horn₂₁.isPushout a b
    (by rw [whiskerLeft_δ_one, whiskerLeft_δ_zero, Category.assoc, Category.assoc, hab]) g
    (by rwa [horn.ι_ι]) (by rwa [horn.ι_ι]) β (by rwa [horn.ι_ι]) (by rwa [horn.ι_ι]) hβg
  simpa only [horn.ι_ι] using this

/-- Filling `Λ[2, 2]`: edges `02 = a`, `12 = b` agreeing at `2`. -/
lemma lift_horn₂₂ (a b : X ⊗ Δ[1] ⟶ E) (hab : ι₁ ≫ a = ι₁ ≫ b) (g : (S : SSet.{u}) ⊗ Δ[2] ⟶ E)
    (ha : S.ι ▷ _ ≫ a = _ ◁ stdSimplex.δ (1 : Fin 3) ≫ g)
    (hb : S.ι ▷ _ ≫ b = _ ◁ stdSimplex.δ (0 : Fin 3) ≫ g) (β : X ⊗ Δ[2] ⟶ B)
    (hβa : X ◁ stdSimplex.δ (1 : Fin 3) ≫ β = a ≫ p)
    (hβb : X ◁ stdSimplex.δ (0 : Fin 3) ≫ β = b ≫ p) (hβg : S.ι ▷ _ ≫ β = g ≫ p) :
    ∃ Φ : X ⊗ Δ[2] ⟶ E, X ◁ stdSimplex.δ (1 : Fin 3) ≫ Φ = a ∧
      X ◁ stdSimplex.δ (0 : Fin 3) ≫ Φ = b ∧ S.ι ▷ _ ≫ Φ = g ∧ Φ ≫ p = β := by
  have := lift_horn₂ p S 2 horn₂₂.isPushout a b
    (by rw [whiskerLeft_δ_zero, Category.assoc, Category.assoc, hab]) g
    (by rwa [horn.ι_ι]) (by rwa [horn.ι_ι]) β (by rwa [horn.ι_ι]) (by rwa [horn.ι_ι]) hβg
  simpa only [horn.ι_ι] using this

end KanQuillen

end StableAdams.GammaSpaceHomotopyTheory
