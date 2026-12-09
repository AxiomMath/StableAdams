module

public import StableAdams.AlgebraicTopology.Quasicategory.CategoricalEquivalence.JHomotopyOfEdge
import StableAdams.AlgebraicTopology.Quasicategory.Equivalence.PathFactorizationProperties
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# `J`-homotopies with prescribed restriction

**`jHomotopy_of_edge_restr`**: `jHomotopy_of_edge` keeps the edge: every equivalence edge `e` of
`Y^K` from `a` to `b` is the restriction along `Δ[1] → J` of a `J`-homotopy `H : a ≃ b`
(`(K ◁ ΔJ) ≫ H = e`). For a map `E : K × Δ[1] → Y`, `compAt k E : Δ[1] → Y` is its component at a
vertex `k`.
-/

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory Simplicial Opposite

universe v u w

noncomputable section

namespace StableAdams.GammaSpaceHomotopyTheory.JHomotopyOfEquivalenceEdge

open StableAdams.SectionedFibrationClassification StableAdams.SectionedFibrationClassification.QCat StableAdams.SectionedFibrationClassification.CTest StableAdams.SectionedFibrationClassification.MarkedFun SSet FunComplex PW Core

section Generic

variable {K Y : SSet.{w}} [Y.Quasicategory]

/-- **An equivalence edge is the restriction of a `J`-homotopy.** -/
theorem jHomotopy_of_edge_restr (a b : K ⟶ Y) (e : (Fun K Y).Edge (toV a) (toV b))
    (he : IsEquivEdge e) : ∃ H : JHomotopy a b, (K ◁ ΔJ) ≫ H.H = e.edge := by
  let e' : (Δ[1] : SSet.{w}) ⟶ Fun K Y := SSet.yonedaEquiv.symm e.edge
  have he' : EqE e' := by
    refine (isEquivEdge_congr e _ ?_).1 he
    exact (Equiv.apply_symm_apply _ _).symm
  obtain ⟨E, hE⟩ := extend_to_J e' he'
  let ee : K ⊗ Δ[1] ⟶ Y := e.edge
  have hU : (K ◁ ΔJ) ≫ uncurryM E = ee := by
    rw [← uncurry_comp, hE]; exact uncurry_yoneda ee
  have hv : ∀ i : Fin 2, lift (𝟙 K) (SSet.const (jVertex i)) ≫ uncurryM E =
      lift (𝟙 K) (RelNerve.toPt K) ≫ (K ◁ SSet.stdSimplex.δ (1 - i)) ≫ ee := by
    intro i
    rw [← hU, ← PfProps.ΔJ_vertex K i, const_eq_toPt]
    simp only [← Category.assoc]
    congr 1
  refine ⟨⟨uncurryM E, ?_, ?_⟩, hU⟩
  · rw [hv]
    have hs := e.src_eq
    change (K ◁ SSet.stdSimplex.map (SimplexCategory.δ 1)) ≫ ee = fst K Δ[0] ≫ a at hs
    change lift (𝟙 K) (RelNerve.toPt K) ≫ (K ◁ SSet.stdSimplex.map (SimplexCategory.δ 1)) ≫
      ee = a
    rw [hs, lift_fst_assoc, Category.id_comp]
  · rw [hv]
    have hs := e.tgt_eq
    change (K ◁ SSet.stdSimplex.map (SimplexCategory.δ 0)) ≫ ee = fst K Δ[0] ≫ b at hs
    change lift (𝟙 K) (RelNerve.toPt K) ≫ (K ◁ SSet.stdSimplex.map (SimplexCategory.δ 0)) ≫
      ee = b
    rw [hs, lift_fst_assoc, Category.id_comp]

/-- The component `Δ[1] → Y` at a vertex `k` of a map `K × Δ[1] → Y`. -/
abbrev compAt (k : K _⦋0⦌) (E : K ⊗ Δ[1] ⟶ Y) : (Δ[1] : SSet.{w}) ⟶ Y :=
  lift (SSet.const k) (𝟙 _) ≫ E

end Generic

end StableAdams.GammaSpaceHomotopyTheory.JHomotopyOfEquivalenceEdge
