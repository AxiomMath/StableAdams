module

public import StableAdams.AlgebraicTopology.Quasicategory.MappingSpace.LoopEdge.PrismConjugation
public import StableAdams.AlgebraicTopology.Quasicategory.MappingSpace.LoopEdge.Naturality
public import StableAdams.AlgebraicTopology.Quasicategory.Cocartesian.Fibration
import Mathlib.Tactic.Lemma
import StableAdams.AlgebraicTopology.SimplicialSet.Realization.SerreFibration.Preimage
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Positive edge loops under a `Δ[1]`-family

For a map `G : K ⊗ Δ[1] ⟶ L` with endpoint maps `f i = vI K i ≫ G`, a loop vertex `s` of
`LMap x x` and the vertical edge `G(s₀ x, ι)` (`ι` the nondegenerate `1`-simplex of `Δ[1]`), the
two `2`-simplices `G(σ₁ s, σ₀ ι)` and `G(σ₀ s, σ₁ ι)` form a prism. Hence
(`edgeLoop_family_conj`) the positive edge loop of `f₁(s)` is the positive edge loop of `f₀(s)`
conjugated by the positive path of the vertical edge.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite
open scoped unitInterval Topology.Homotopy

universe u

noncomputable section

namespace StableAdams.PicardFundamentalGroup

open SSet StableAdams.SectionedFibrationClassification StableAdams.GammaSpaceHomotopyTheory RealizationPiZero StableAdams.GammaSpaceHomotopyTheory.SingularCube
  StableAdams.GammaSpaceHomotopyTheory.ComponentMonoidGroupCompletion.EdgePath

/-- The nondegenerate `1`-simplex of `Δ[1]`. -/
abbrev ι₁ : (Δ[1] : SSet.{u}) _⦋1⦌ := stdSimplex.objEquiv.symm (𝟙 ⦋1⦌)

variable {K L : SSet.{u}} (G : K ⊗ Δ[1] ⟶ L) (x : K _⦋0⦌)

/-- A simplex of `K ⊗ Δ[1]`. -/
abbrev pr {n : ℕ} (a : K _⦋n⦌) (b : (Δ[1] : SSet.{u}) _⦋n⦌) : (K ⊗ Δ[1]) _⦋n⦌ := (a, b)

lemma face_pr {n : ℕ} (a : K _⦋n + 1⦌) (b : (Δ[1] : SSet.{u}) _⦋n + 1⦌) (j : Fin (n + 2)) :
    (K ⊗ Δ[1]).δ j (pr a b) = pr (K.δ j a) ((Δ[1] : SSet.{u}).δ j b) := rfl

lemma G_face {n : ℕ} (w : (K ⊗ Δ[1]) _⦋n + 1⦌) (j : Fin (n + 2)) :
    L.δ j (G.app _ w) = G.app _ ((K ⊗ Δ[1]).δ j w) :=
  (NatTrans.naturality_apply G (SimplexCategory.δ j).op w).symm

/-- The vertical edge `G(s₀ x, ι)`. -/
def vEdge : L _⦋1⦌ := G.app _ (pr (K.σ 0 x) ι₁)

lemma vI_app {n : ℕ} (i : Fin 2) (a : K _⦋n⦌) :
    (CoCart.vI K i).app _ a =
      pr a (stdSimplex.objEquiv.symm (SimplexCategory.const ⦋n⦌ ⦋1⦌ i)) := by
  refine Prod.ext rfl ?_
  apply stdSimplex.objEquiv.injective
  ext j : 3
  rfl

lemma vEdge_vtx (i : Fin 2) :
    L.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ i).op (vEdge G x) = (CoCart.vI K i ≫ G).app _ x := by
  unfold vEdge
  rw [← NatTrans.naturality_apply, NatTrans.comp_app, ConcreteCategory.comp_apply, vI_app]
  congr 1
  refine Prod.ext ?_ ?_
  · change K.map _ (K.map (SimplexCategory.σ 0).op x) = x
    rw [← Functor.map_comp_apply, ← op_comp]
    have : SimplexCategory.const ⦋0⦌ ⦋1⦌ i ≫ SimplexCategory.σ 0 = 𝟙 _ := by
      ext j : 3; exact Subsingleton.elim (α := Fin 1) _ _
    rw [this, op_id, Functor.map_id_apply]
  · apply stdSimplex.objEquiv.injective
    ext j : 3
    fin_cases j
    rfl

lemma simplex_vtx_eq' {Y : SSet.{u}} {n : ℕ} (a : Y _⦋n⦌) (i : Fin (n + 1)) :
    simplex a (vtx i) = vertex (Y.map (SimplexCategory.const ⦋0⦌ ⦋n⦌ i).op a) := by
  rw [vertex_map, show (default : stdSimplex ℝ (Fin 1)) = vtx 0 from Subsingleton.elim _ _,
    stdSimplex.map_vertex]
  rfl

lemma vEdge_simplex_vtx (i : Fin 2) :
    simplex (vEdge G x) (vtx i) = vertex ((CoCart.vI K i ≫ G).app _ x) := by
  rw [simplex_vtx_eq', vEdge_vtx]

/-- **Family conjugation.** -/
theorem edgeLoop_family_conj (s : (Core.LMap x x) _⦋0⦌) :
    edgeLoop _ (pushLoop (CoCart.vI K 1 ≫ G) x s) =
      FundamentalGroup.fundamentalGroupMulEquivOfPath
        (edgePath (vEdge G x) (vEdge_simplex_vtx G x 0) (vEdge_simplex_vtx G x 1))
        (edgeLoop _ (pushLoop (CoCart.vI K 0 ≫ G) x s)) := by
  -- the two prism triangles
  let τ₁ : L _⦋2⦌ := G.app _ (pr (K.σ 1 s.1) ((Δ[1] : SSet.{u}).σ 0 ι₁))
  let τ₂ : L _⦋2⦌ := G.app _ (pr (K.σ 0 s.1) ((Δ[1] : SSet.{u}).σ 1 ι₁))
  have hK : ∀ {m : ℕ} (a : K _⦋m⦌) (f g : ⦋1⦌ ⟶ ⦋m⦌), f = g → K.map f.op a = K.map g.op a :=
    fun a f g h => by rw [h]
  -- faces of the K-components
  have k12 : K.δ 2 (K.σ 1 s.1) = s.1 := by
    change K.map _ (K.map _ s.1) = s.1
    rw [← Functor.map_comp_apply, ← op_comp]
    rw [show SimplexCategory.δ (2 : Fin 3) ≫ SimplexCategory.σ (1 : Fin 2) = 𝟙 _ by
      ext j : 3; fin_cases j <;> rfl, op_id, Functor.map_id_apply]
  have k10 : K.δ 0 (K.σ 1 s.1) = K.σ 0 x := by
    change K.map _ (K.map _ s.1) = K.map _ x
    rw [← Functor.map_comp_apply, ← op_comp]
    have hx : x = K.map (SimplexCategory.δ (0 : Fin 2)).op s.1 := (s.2.2.trans (const_zero_zero x)).symm
    refine Eq.trans ?_ (congrArg (K.map (SimplexCategory.σ (0 : Fin 1)).op) hx.symm)
    rw [← Functor.map_comp_apply, ← op_comp]
    exact hK s.1 _ _ (by ext j : 3; fin_cases j <;> rfl)
  have k22 : K.δ 2 (K.σ 0 s.1) = K.σ 0 x := by
    change K.map _ (K.map _ s.1) = K.map _ x
    rw [← Functor.map_comp_apply, ← op_comp]
    have hx : x = K.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op s.1 := s.2.1.symm
    refine Eq.trans ?_ (congrArg (K.map (SimplexCategory.σ (0 : Fin 1)).op) hx.symm)
    rw [← Functor.map_comp_apply, ← op_comp]
    exact hK s.1 _ _ (by ext j : 3; fin_cases j <;> rfl)
  have k20 : K.δ 0 (K.σ 0 s.1) = s.1 := by
    change K.map _ (K.map _ s.1) = s.1
    rw [← Functor.map_comp_apply, ← op_comp]
    rw [show SimplexCategory.δ (0 : Fin 3) ≫ SimplexCategory.σ (0 : Fin 2) = 𝟙 _ by
      ext j : 3; fin_cases j <;> rfl, op_id, Functor.map_id_apply]
  have k11 : K.δ 1 (K.σ 1 s.1) = s.1 := by
    change K.map _ (K.map _ s.1) = s.1
    rw [← Functor.map_comp_apply, ← op_comp]
    rw [show SimplexCategory.δ (1 : Fin 3) ≫ SimplexCategory.σ (1 : Fin 2) = 𝟙 _ by
      ext j : 3; fin_cases j <;> rfl, op_id, Functor.map_id_apply]
  have k21 : K.δ 1 (K.σ 0 s.1) = s.1 := by
    change K.map _ (K.map _ s.1) = s.1
    rw [← Functor.map_comp_apply, ← op_comp]
    rw [show SimplexCategory.δ (1 : Fin 3) ≫ SimplexCategory.σ (0 : Fin 2) = 𝟙 _ by
      ext j : 3; fin_cases j <;> rfl, op_id, Functor.map_id_apply]
  -- faces of the Δ[1]-components
  have d12 : (Δ[1] : SSet.{u}).δ 2 ((Δ[1] : SSet.{u}).σ 0 ι₁) =
      stdSimplex.objEquiv.symm (SimplexCategory.const ⦋1⦌ ⦋1⦌ 0) := by
    apply stdSimplex.objEquiv.injective; ext j : 3; fin_cases j <;> rfl
  have d10 : (Δ[1] : SSet.{u}).δ 0 ((Δ[1] : SSet.{u}).σ 0 ι₁) = ι₁ := by
    apply stdSimplex.objEquiv.injective; ext j : 3; fin_cases j <;> rfl
  have d22 : (Δ[1] : SSet.{u}).δ 2 ((Δ[1] : SSet.{u}).σ 1 ι₁) = ι₁ := by
    apply stdSimplex.objEquiv.injective; ext j : 3; fin_cases j <;> rfl
  have d20 : (Δ[1] : SSet.{u}).δ 0 ((Δ[1] : SSet.{u}).σ 1 ι₁) =
      stdSimplex.objEquiv.symm (SimplexCategory.const ⦋1⦌ ⦋1⦌ 1) := by
    apply stdSimplex.objEquiv.injective; ext j : 3; fin_cases j <;> rfl
  have d11 : (Δ[1] : SSet.{u}).δ 1 ((Δ[1] : SSet.{u}).σ 0 ι₁) = ι₁ := by
    apply stdSimplex.objEquiv.injective; ext j : 3; fin_cases j <;> rfl
  have d21 : (Δ[1] : SSet.{u}).δ 1 ((Δ[1] : SSet.{u}).σ 1 ι₁) = ι₁ := by
    apply stdSimplex.objEquiv.injective; ext j : 3; fin_cases j <;> rfl
  refine edgeLoop_conj_of_prism _ _ (vEdge G x) _ _ τ₁ τ₂ ?_ ?_ ?_ ?_ ?_
  · change L.δ 2 τ₁ = (CoCart.vI K 0 ≫ G).app _ s.1
    rw [G_face, face_pr, k12, d12, NatTrans.comp_app, ConcreteCategory.comp_apply, vI_app]
  · change L.δ 0 τ₁ = G.app _ (pr (K.σ 0 x) ι₁)
    rw [G_face, face_pr, k10, d10]
  · change L.δ 2 τ₂ = G.app _ (pr (K.σ 0 x) ι₁)
    rw [G_face, face_pr, k22, d22]
  · change L.δ 0 τ₂ = (CoCart.vI K 1 ≫ G).app _ s.1
    rw [G_face, face_pr, k20, d20, NatTrans.comp_app, ConcreteCategory.comp_apply, vI_app]
  · rw [G_face, G_face, face_pr, face_pr, k11, k21, d11, d21]

/-- Family conjugation with prescribed endpoint maps `f i = vI K i ≫ G`. -/
theorem edgeLoop_family_conj' (f₀ f₁ : K ⟶ L) (hf₀ : CoCart.vI K 0 ≫ G = f₀)
    (hf₁ : CoCart.vI K 1 ≫ G = f₁) (h₀ : simplex (vEdge G x) (vtx 0) = vertex (f₀.app _ x))
    (h₁ : simplex (vEdge G x) (vtx 1) = vertex (f₁.app _ x)) (s : (Core.LMap x x) _⦋0⦌) :
    edgeLoop _ (pushLoop f₁ x s) =
      FundamentalGroup.fundamentalGroupMulEquivOfPath (edgePath (vEdge G x) h₀ h₁)
        (edgeLoop _ (pushLoop f₀ x s)) := by
  subst hf₀ hf₁
  exact edgeLoop_family_conj G x s

end StableAdams.PicardFundamentalGroup
