module

public import StableAdams.AlgebraicTopology.Picard.FundamentalGroup.ComponentTranslation
public import StableAdams.AlgebraicTopology.Quasicategory.MappingSpace.LoopEdge.PrismConjugation
import Mathlib.Tactic.Lemma
import StableAdams.AlgebraicTopology.Quasicategory.MappingSpace.LoopEdge.FamilyConjugation
import StableAdams.AlgebraicTopology.Quasicategory.MappingSpace.LeftKanComplex
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Prism conjugation and edge transport of the Picard dictionary

* `edgeLoop_conj_of_prism_map`: a prism (two `2`-simplices `τ₁, τ₂` with `d₂τ₁ = l₀`,
  `d₀τ₁ = e = d₂τ₂`, `d₀τ₂ = l₁`, `d₁τ₁ = d₁τ₂`) is carried by any simplicial map, and positive edge
  loops of the image loops are conjugated by the positive path of the image edge;
* `exists_prism`: in a Kan complex, every loop `l₀` at `y₀` and edge `e : y₀ → y₁` extend to a
  prism with a loop `l₁` at `y₁` (a `Λ[2,1]`- then a `Λ[2,0]`-filler): transport of a loop along
  the **exact** edge `e`;
* **`picardLoopEdge_conj_of_prism`**: for a prism in the original core `K` (e.g. along the supplied
  evaluation edge `m → 1` of an inverse pair), the Picard dictionary transports by conjugation with
  the positive path of `u₀ e`;
* `fZ = Ψ 𝟏 ≫ zIso.hom : D(𝟏) ⟶ Z`, and `coreVertex z`, the original-core vertex of a unit-fibre
  vertex `z`, whose image under `jK` is computed by `jK_coreVertex`.
-/

open CategoryTheory Simplicial Opposite

universe u

noncomputable section

namespace StableAdams.PicardFundamentalGroup

open SSet StableAdams.SectionedFibrationClassification StableAdams.GammaSpaceHomotopyTheory RealizationPiZero StableAdams.PicardGammaSpace StableAdams.GammaSpaceHomotopyTheory.ComponentMonoidGroupCompletion.EdgePath

/-! ### Prisms and maps -/

theorem edgeLoop_conj_of_prism_map {Y L : SSet.{u}} (f : Y ⟶ L) {z₀ z₁ : L _⦋0⦌}
    (l₀ : (Core.LMap z₀ z₀) _⦋0⦌) (l₁ : (Core.LMap z₁ z₁) _⦋0⦌) (e : Y _⦋1⦌)
    (h₀ : simplex (f.app _ e) (vtx 0) = vertex z₀) (h₁ : simplex (f.app _ e) (vtx 1) = vertex z₁)
    (τ₁ τ₂ : Y _⦋2⦌) (e₁₂ : f.app _ (Y.δ 2 τ₁) = l₀.1) (e₁₀ : Y.δ 0 τ₁ = e) (e₂₂ : Y.δ 2 τ₂ = e)
    (e₂₀ : f.app _ (Y.δ 0 τ₂) = l₁.1) (ed : Y.δ 1 τ₁ = Y.δ 1 τ₂) :
    edgeLoop z₁ l₁ =
      FundamentalGroup.fundamentalGroupMulEquivOfPath (edgePath (f.app _ e) h₀ h₁) (edgeLoop z₀ l₀) := by
  have nat : ∀ (k : Fin 3) (τ : Y _⦋2⦌), L.δ k (f.app _ τ) = f.app _ (Y.δ k τ) := fun k τ =>
    (NatTrans.naturality_apply f (SimplexCategory.δ k).op τ).symm
  refine edgeLoop_conj_of_prism l₀ l₁ (f.app _ e) h₀ h₁ (f.app _ τ₁) (f.app _ τ₂) ?_ ?_ ?_ ?_ ?_
  · rw [nat, e₁₂]
  · rw [nat, e₁₀]
  · rw [nat, e₂₂]
  · rw [nat, e₂₀]
  · rw [nat, nat, ed]

lemma map_map_congr {Y : SSet.{u}} {m n n' k : ℕ} (a : Y _⦋k⦌) (f : ⦋m⦌ ⟶ ⦋n⦌) (g : ⦋n⦌ ⟶ ⦋k⦌)
    (f' : ⦋m⦌ ⟶ ⦋n'⦌) (g' : ⦋n'⦌ ⟶ ⦋k⦌) (h : f ≫ g = f' ≫ g') :
    Y.map f.op (Y.map g.op a) = Y.map f'.op (Y.map g'.op a) := by
  rw [← Functor.map_comp_apply, ← Functor.map_comp_apply, ← op_comp, ← op_comp, h]

/-- **Transport of a loop along an exact edge** in a Kan complex. -/
theorem exists_prism {Y : SSet.{u}} [KanComplex Y] {y₀ y₁ : Y _⦋0⦌} (l₀ : (Core.LMap y₀ y₀) _⦋0⦌)
    (e : Y _⦋1⦌) (he₀ : Y.δ 1 e = y₀) (he₁ : Y.δ 0 e = y₁) :
    ∃ (l₁ : (Core.LMap y₁ y₁) _⦋0⦌) (τ₁ τ₂ : Y _⦋2⦌),
      Y.δ 2 τ₁ = l₀.1 ∧ Y.δ 0 τ₁ = e ∧ Y.δ 2 τ₂ = e ∧ Y.δ 0 τ₂ = l₁.1 ∧ Y.δ 1 τ₁ = Y.δ 1 τ₂ := by
  have hl₀₁ : Y.δ 0 l₀.1 = y₀ := l₀.2.2.trans (const_zero_zero y₀)
  -- the Λ[2,1] filler with d₂ = l₀, d₀ = e
  obtain ⟨σ₁, h₁₂, h₁₀⟩ := KanCx.exists_fill₂₁ (SSet.yonedaEquiv.symm l₀.1) (SSet.yonedaEquiv.symm e)
    (by
      apply SSet.yonedaEquiv.injective
      rw [← Core.face_of_map, ← Core.face_of_map, Equiv.apply_symm_apply, Equiv.apply_symm_apply,
        hl₀₁, he₀])
  -- the Λ[2,0] filler with d₂ = e, d₁ = d₁σ₁
  obtain ⟨σ₂, h₂₂, h₂₁⟩ := KanCx.exists_fill₂₀ (SSet.yonedaEquiv.symm e)
    (stdSimplex.δ 1 ≫ σ₁) (by
      apply SSet.yonedaEquiv.injective
      rw [← Core.face_of_map, ← Core.face_of_map, ← Core.face_of_map, Equiv.apply_symm_apply, he₀]
      have h := congrArg SSet.yonedaEquiv h₁₂
      rw [← Core.face_of_map, Equiv.apply_symm_apply] at h
      have hv : Y.δ 1 (Y.δ 1 (SSet.yonedaEquiv σ₁)) = Y.δ 1 (Y.δ 2 (SSet.yonedaEquiv σ₁)) := by
        exact map_map_congr _ _ _ _ _ (by ext j : 3; fin_cases j <;> rfl)
      rw [hv, h]
      symm
      change Y.map (SimplexCategory.δ (1 : Fin 2)).op l₀.1 = y₀
      rw [δ_one_eq_const]
      exact l₀.2.1)
  let τ₁ := SSet.yonedaEquiv σ₁
  let τ₂ := SSet.yonedaEquiv σ₂
  have f₁₂ : Y.δ 2 τ₁ = l₀.1 := by
    rw [Core.face_of_map, h₁₂, Equiv.apply_symm_apply]
  have f₁₀ : Y.δ 0 τ₁ = e := by
    rw [Core.face_of_map, h₁₀, Equiv.apply_symm_apply]
  have f₂₂ : Y.δ 2 τ₂ = e := by
    rw [Core.face_of_map, h₂₂, Equiv.apply_symm_apply]
  have f₂₁ : Y.δ 1 τ₂ = Y.δ 1 τ₁ := by
    rw [Core.face_of_map, h₂₁, ← Core.face_of_map]
  -- the new loop
  let l₁ : (Core.LMap y₁ y₁) _⦋0⦌ := ⟨Y.δ 0 τ₂, by
    refine ⟨?_, ?_⟩
    · change Y.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op (Y.δ 0 τ₂) = y₁
      have hc : Y.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op (Y.δ 0 τ₂) = Y.δ 0 (Y.δ 2 τ₂) := by
        exact map_map_congr _ _ _ _ _ (by ext j : 3; fin_cases j <;> rfl)
      rw [hc, f₂₂, he₁]
    · have hc : Y.δ 0 (Y.δ 0 τ₂) = Y.δ 0 (Y.δ 1 τ₂) := by
        exact map_map_congr _ _ _ _ _ (by ext j : 3; fin_cases j <;> rfl)
      have hc' : Y.δ 0 (Y.δ 1 τ₁) = Y.δ 0 (Y.δ 0 τ₁) := by
        exact map_map_congr _ _ _ _ _ (by ext j : 3; fin_cases j <;> rfl)
      change Y.δ 0 (Y.δ 0 τ₂) = _
      rw [hc, f₂₁, hc', f₁₀, he₁, const_zero_zero]⟩
  exact ⟨l₁, τ₁, τ₂, f₁₂, f₁₀, f₂₂, rfl, f₂₁.symm⟩

/-! ### Endpoint identifications -/

lemma edge_vtx₀ {Y : SSet.{u}} (e : Y _⦋1⦌) {y : Y _⦋0⦌} (h : Y.δ 1 e = y) :
    simplex e (vtx 0) = vertex y := by
  rw [simplex_vtx_eq', ← h]
  congr 1
  change Y.map _ e = Y.map _ e
  rw [δ_one_eq_const]

lemma edge_vtx₁ {Y : SSet.{u}} (e : Y _⦋1⦌) {y : Y _⦋0⦌} (h : Y.δ 0 e = y) :
    simplex e (vtx 1) = vertex y := by
  have e' : SimplexCategory.const ⦋0⦌ ⦋1⦌ 1 = SimplexCategory.δ (0 : Fin 2) := by
    ext j : 3; fin_cases j; rfl
  rw [simplex_vtx_eq', ← h]
  exact congrArg (fun φ => vertex (Y.map (Quiver.Hom.op φ) e)) e'

lemma map_δ {Y L : SSet.{u}} (f : Y ⟶ L) {n : ℕ} (a : Y _⦋n + 1⦌) (k : Fin (n + 2)) :
    L.δ k (f.app _ a) = f.app _ (Y.δ k a) :=
  (NatTrans.naturality_apply f (SimplexCategory.δ k).op a).symm

/-! ### Transport of the Picard dictionary along an exact edge of the original core -/

section Picard

variable {E : SSet.{u}} (p : E ⟶ CoCart.NFin.{u}) (hm : CoCart.IsSymMonPresentation p)

/-- **Edge transport of the dictionary.** For a prism in the original core along an exact edge
`e : x → y` (e.g. the supplied evaluation edge `m → 1` of an inverse pair), the Picard dictionary
at `y` is the conjugate, by the positive path of `u₀ e`, of the dictionary at `x`. -/
theorem picardLoopEdge_conj_of_prism {x y : (K p hm) _⦋0⦌} (l₀ : (Core.LMap x x) _⦋0⦌)
    (l₁ : (Core.LMap y y) _⦋0⦌) (e : (K p hm) _⦋1⦌) (he₀ : (K p hm).δ 1 e = x)
    (he₁ : (K p hm).δ 0 e = y) (τ₁ τ₂ : (K p hm) _⦋2⦌)
    (e₁₂ : (K p hm).δ 2 τ₁ = l₀.1) (e₁₀ : (K p hm).δ 0 τ₁ = e) (e₂₂ : (K p hm).δ 2 τ₂ = e)
    (e₂₀ : (K p hm).δ 0 τ₂ = l₁.1) (ed : (K p hm).δ 1 τ₁ = (K p hm).δ 1 τ₂) :
    picardLoopEdgeEquiv p hm y (π₀.mk l₁) =
      FundamentalGroup.fundamentalGroupMulEquivOfPath
        (edgePath ((u₀ p hm).app _ e)
          (edge_vtx₀ _ ((map_δ _ _ _).trans (congrArg _ he₀)))
          (edge_vtx₁ _ ((map_δ _ _ _).trans (congrArg _ he₁))))
        (picardLoopEdgeEquiv p hm x (π₀.mk l₀)) := by
  rw [picardLoopEdgeEquiv_mk, picardLoopEdgeEquiv_mk]
  exact edgeLoop_conj_of_prism_map (u₀ p hm) _ _ e _ _ τ₁ τ₂ (congrArg _ e₁₂) e₁₀ e₂₂
    (congrArg _ e₂₀) ed

/-- The comparison `D(𝟏) ⟶ Z`, `Ψ 𝟏 ≫ zeroIso`. -/
abbrev fZ : (Dg p hm).obj (StableAdams.GammaSpaceHomotopyTheory.FinPt.of 1) ⟶ Z p hm := Ψ p hm _ ≫ (zIso p hm).hom

/-! ### Original-core vertices of unit-fibre vertices -/

/-- The core projection `q` presenting `D`. -/
abbrev qP := PicardSpectrum.coreProjection p hm

/-- The original-core vertex of a unit-fibre vertex. -/
def coreVertex (z : InvertibleComponents.vertex (qP p hm) 1) : (K p hm) _⦋0⦌ :=
  (InvertibleFiberCore.unitFibreIso p hm).hom.app _
    ((ComponentSegal.fibreIso (qP p hm) 1).inv.app _ z)

lemma jK_coreVertex (z : InvertibleComponents.vertex (qP p hm) 1) :
    (jK p hm).app _ (coreVertex p hm z) = (CommaRect.incl (qP p hm) (CoCart.pt 1)).app _ z := by
  unfold jK coreVertex PicardSpecial.fibreIncl
  simp only [NatTrans.comp_app, ConcreteCategory.comp_apply, Iso.hom_inv_id_app_apply]
  exact congrArg ((CommaRect.incl (qP p hm) (CoCart.pt 1)).app _)
    ((ComponentSegal.fibreIso (qP p hm) 1).inv_hom_id_app_apply _ z)

end Picard

end StableAdams.PicardFundamentalGroup
