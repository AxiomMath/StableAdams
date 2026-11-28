module

public import StableAdams.AlgebraicTopology.Quasicategory.Equivalence.Defs
import Mathlib.Tactic.Lemma
import StableAdams.AlgebraicTopology.Quasicategory.OuterHorn.ProductHornExtension
import StableAdams.AlgebraicTopology.Quasicategory.Equivalence.HomotopyCategory

@[expose] public section

/-!
# Marked rectangle extension in a quasicategory

Let `X` be a quasicategory, `a, b ≥ 1` and `0 ≤ k ≤ b`. Every map
`(∂Δ[a] × Δ[b]) ∪ (Δ[a] × Λ^k[b]) → X` whose vertical edges `{t} × e` over every horizontal vertex
`t` are equivalence edges extends to `Δ[a] × Δ[b]`, fixing the union; the same vertical edges remain
equivalences. Proof: transpose the two domain coordinates and use the regular pairing of the product
horn (`ExtremeEdge`): inner cells are inner horns, and an outer cell (`k = 0` or `k = b`) has as its
extreme edge the vertical edge `(0, 0) → (1, 0)` resp. `(b - 1, a) → (b, a)`, filled by its inverse
triangles.
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite Limits

namespace StableAdams.SectionedFibrationClassification

namespace MarkedRect

universe u

open SSet QCat

/-- The swap `X × Y → Y × X`. -/
def swapM (X Y : SSet.{u}) : X ⊗ Y ⟶ Y ⊗ X := lift (snd _ _) (fst _ _)

lemma swapM_swapM (X Y : SSet.{u}) : swapM X Y ≫ swapM Y X = 𝟙 _ := by
  apply CartesianMonoidalCategory.hom_ext <;> simp [swapM]

/-- The swap restricted to the unions: `(S × Y) ∪ (X × T) → (T × X) ∪ (Y × S)`. -/
noncomputable def swapU {X Y : SSet.{u}} (S : X.Subcomplex) (T : Y.Subcomplex) :
    (Subcomplex.unionProd S T : SSet.{u}) ⟶ (Subcomplex.unionProd T S : SSet.{u}) :=
  Subcomplex.lift ((Subcomplex.unionProd S T).ι ≫ swapM X Y) (by
    rintro U _ ⟨z, rfl⟩
    exact (Subcomplex.mem_unionProd_iff _ _ _).2 ((Subcomplex.mem_unionProd_iff _ _ z.1).1 z.2).symm)

lemma swapU_ι {X Y : SSet.{u}} (S : X.Subcomplex) (T : Y.Subcomplex) :
    swapU S T ≫ (Subcomplex.unionProd T S).ι = (Subcomplex.unionProd S T).ι ≫ swapM X Y := rfl

lemma swapU_swapU {X Y : SSet.{u}} (S : X.Subcomplex) (T : Y.Subcomplex) : swapU S T ≫ swapU T S = 𝟙 _ := by
  rw [← cancel_mono (Subcomplex.unionProd S T).ι, Category.assoc, swapU_ι, ← Category.assoc, swapU_ι,
    Category.assoc, swapM_swapM, Category.comp_id, Category.id_comp]

/-- **Inverse data of an equivalence edge** as maps: an inverse `g` and the two inverse triangles
`α = (e, g, 1)` and `β = (g, e, 1)`. -/
lemma inverse_data {X : SSet.{u}} [X.Quasicategory] (e : (Δ[1] : SSet.{u}) ⟶ X)
    (he : IsEquivEdge (SSet.Edge.mk' (SSet.yonedaEquiv e))) :
    ∃ (g : (Δ[1] : SSet.{u}) ⟶ X) (α β : (Δ[2] : SSet.{u}) ⟶ X),
      stdSimplex.δ 2 ≫ α = e ∧ stdSimplex.δ 0 ≫ α = g ∧
      stdSimplex.δ 1 ≫ α = stdSimplex.σ 0 ≫ stdSimplex.δ 1 ≫ e ∧
      stdSimplex.δ 2 ≫ β = g ∧ stdSimplex.δ 0 ≫ β = e ∧
      stdSimplex.δ 1 ≫ β = stdSimplex.σ 0 ≫ stdSimplex.δ 0 ≫ e := by
  obtain ⟨g, ⟨t₁⟩, ⟨t₂⟩⟩ := (isEquivEdge_iff _).1 he
  have hd : ∀ {k : ℕ} (i : Fin (k + 2)) (g : (Δ[k + 1] : SSet.{u}) ⟶ X),
      SSet.yonedaEquiv (stdSimplex.δ i ≫ g) = X.δ i (SSet.yonedaEquiv g) := fun i g =>
    (SSet.yonedaEquiv_naturality (SimplexCategory.δ i) g).symm
  have hs : ∀ {k : ℕ} (i : Fin (k + 1)) (g : (Δ[k] : SSet.{u}) ⟶ X),
      SSet.yonedaEquiv (stdSimplex.σ i ≫ g) = X.σ i (SSet.yonedaEquiv g) := fun i g =>
    (SSet.yonedaEquiv_naturality (SimplexCategory.σ i) g).symm
  refine ⟨SSet.yonedaEquiv.symm g.edge, SSet.yonedaEquiv.symm t₁.simplex, SSet.yonedaEquiv.symm t₂.simplex,
    ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals apply SSet.yonedaEquiv.injective
  all_goals simp only [hd, hs, Equiv.apply_symm_apply]
  · exact t₁.d₂
  · exact t₁.d₀
  · rw [t₁.d₁]; rfl
  · exact t₂.d₂
  · exact t₂.d₀
  · rw [t₂.d₁]; rfl

/-- The vertical `1`-simplex `{v} × e` of `Δ[a] × Δ[b]`. -/
def vert {a b : ℕ} (v : Fin (a + 1)) (e : (Δ[b] : SSet.{u}) _⦋1⦌) : (Δ[a] ⊗ Δ[b] : SSet.{u}) _⦋1⦌ :=
  (stdSimplex.objEquiv.symm (SimplexCategory.const ⦋1⦌ ⦋a⦌ v), e)

lemma isEquivEdge_of_eq {X : SSet.{u}} [X.Quasicategory] {x y : X _⦋1⦌} (h : x = y)
    (hx : IsEquivEdge (SSet.Edge.mk' x)) : IsEquivEdge (SSet.Edge.mk' y) := by
  subst h; exact hx

/-- **Marked rectangle extension.** -/
theorem extend {X : SSet.{u}} [X.Quasicategory] {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) (k : Fin (b + 1))
    (φ : (Subcomplex.unionProd.{u} ∂Δ[a] Λ[b, k] : SSet.{u}) ⟶ X)
    (hφ : ∀ (v : Fin (a + 1)) (e : (Δ[b] : SSet.{u}) _⦋1⦌)
      (h : vert v e ∈ (Subcomplex.unionProd.{u} ∂Δ[a] Λ[b, k]).obj _),
      IsEquivEdge (SSet.Edge.mk' (φ.app _ ⟨vert v e, h⟩))) :
    ∃ L : (Δ[a] ⊗ Δ[b] : SSet.{u}) ⟶ X, (Subcomplex.unionProd.{u} ∂Δ[a] Λ[b, k]).ι ≫ L = φ ∧
      ∀ (v : Fin (a + 1)) (e : (Δ[b] : SSet.{u}) _⦋1⦌), vert v e ∈ (Subcomplex.unionProd.{u} ∂Δ[a] Λ[b, k]).obj _ →
        IsEquivEdge (SSet.Edge.mk' (L.app _ (vert v e))) := by
  obtain ⟨m, rfl⟩ : ∃ m, b = m + 1 := ⟨b - 1, by omega⟩
  have : InnerFibration (terminal.from X) := (quasicategory_iff_innerFibration X).1 inferInstance
  let ψ : (Subcomplex.unionProd.{u} Λ[m + 1, k] ∂Δ[a] : SSet.{u}) ⟶ X := swapU _ _ ≫ φ
  have hψ : ψ ≫ terminal.from X = (Subcomplex.unionProd.{u} Λ[m + 1, k] ∂Δ[a]).ι ≫
      terminal.from (Δ[m + 1] ⊗ Δ[a] : SSet.{u}) := terminal.hom_ext _ _
  suffices hL : ∃ L' : (Δ[m + 1] ⊗ Δ[a] : SSet.{u}) ⟶ X, (Subcomplex.unionProd.{u} Λ[m + 1, k] ∂Δ[a]).ι ≫ L' = ψ by
    obtain ⟨L', hL'⟩ := hL
    have hres : (Subcomplex.unionProd.{u} ∂Δ[a] Λ[m + 1, k]).ι ≫ swapM _ _ ≫ L' = φ := by
      rw [← Category.assoc, ← swapU_ι, Category.assoc, hL', ← Category.assoc, swapU_swapU, Category.id_comp]
    refine ⟨swapM _ _ ≫ L', hres, fun v e h => ?_⟩
    refine isEquivEdge_of_eq ?_ (hφ v e h)
    rw [← hres]
    rfl
  -- the edge `(0,0) → (1,0)` (resp. `(m, a) → (m + 1, a)`) after transposition is vertical
  have hedge : ∀ (s : (Δ[m + 1] ⊗ Δ[a] : SSet.{u}) _⦋1⦌) (hs : s ∈ (Subcomplex.unionProd.{u} Λ[m + 1, k] ∂Δ[a]).obj _)
      (f : (Δ[1] : SSet.{u}) ⟶ (Subcomplex.unionProd.{u} Λ[m + 1, k] ∂Δ[a] : SSet.{u}))
      (hf : f ≫ (Subcomplex.unionProd.{u} Λ[m + 1, k] ∂Δ[a]).ι = SSet.yonedaEquiv.symm s)
      (v : Fin (a + 1)) (hv : s.2 = stdSimplex.objEquiv.symm (SimplexCategory.const ⦋1⦌ ⦋a⦌ v)),
      IsEquivEdge (SSet.Edge.mk' (SSet.yonedaEquiv (f ≫ ψ))) := by
    intro s hs f hf v hv
    have hs' : vert v s.1 ∈ (Subcomplex.unionProd.{u} ∂Δ[a] Λ[m + 1, k]).obj _ := by
      rw [vert, ← hv]
      exact (Subcomplex.mem_unionProd_iff _ _ _).2 ((Subcomplex.mem_unionProd_iff _ _ s).1 hs).symm
    refine isEquivEdge_of_eq ?_ (hφ v s.1 hs')
    have hf' : SSet.yonedaEquiv f = ⟨s, hs⟩ := Subtype.ext (by
      change SSet.yonedaEquiv (f ≫ (Subcomplex.unionProd.{u} Λ[m + 1, k] ∂Δ[a]).ι) = s
      rw [hf, Equiv.apply_symm_apply])
    rw [SSet.yonedaEquiv_comp, hf']
    change φ.app _ ⟨vert v s.1, hs'⟩ = φ.app _ ⟨(s.2, s.1), _⟩
    exact congrArg (φ.app _) (Subtype.ext (Prod.ext hv.symm rfl))
  by_cases h0 : k = 0
  · subst h0
    obtain ⟨g, α, β, h1, h2, h3, h4, h5, h6⟩ := inverse_data (ExtremeEdge.edgeA ha 0 ≫ ψ)
      (hedge _ (ExtremeEdge.ex_mem ha 0) _ (ExtremeEdge.edgeA_ι ha 0) 0 rfl)
    obtain ⟨L, hL, -⟩ := ExtremeEdge.lift_zero (terminal.from X) ha ψ (terminal.from _) hψ g α β h1 h2 h3 h4 h5 h6
    exact ⟨L, hL⟩
  by_cases hl : k = Fin.last _
  · subst hl
    obtain ⟨g, α, β, h1, h2, h3, h4, h5, h6⟩ := inverse_data (ExtremeEdge.edgeL ha _ ≫ ψ)
      (hedge _ (ExtremeEdge.exL_mem ha _) _ (ExtremeEdge.edgeL_ι ha _) (Fin.last a) rfl)
    obtain ⟨L, hL, -⟩ := ExtremeEdge.lift_last (terminal.from X) ha ψ (terminal.from _) hψ g α β h1 h2 h3 h4 h5 h6
    exact ⟨L, hL⟩
  · obtain ⟨i', rfl⟩ := Fin.eq_castSucc_of_ne_last hl
    have hi' : i' ≠ 0 := by rintro rfl; exact h0 rfl
    obtain ⟨j, rfl⟩ := Fin.eq_succ_of_ne_zero hi'
    obtain ⟨L, hL, -⟩ := ExtremeEdge.lift_inner (terminal.from X) j ψ (terminal.from _) hψ
    exact ⟨L, hL⟩

end MarkedRect

end StableAdams.SectionedFibrationClassification
