module

public import StableAdams.AlgebraicTopology.Quasicategory.CatInfty.Pullback.TowerHomotopyInverse
public import StableAdams.AlgebraicTopology.SimplicialSet.MappingComplex.ExchangeIso
import Mathlib.Tactic.Lemma
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# MappingSpaceParameterFamily (2a): parameter families of full mapping spaces (generic support)

For a simplicial set `N` with vertices `x, y`, `Map_N(x, y) = MappingSpace.FMap x y` has as `n`-simplices the maps
`Δ[n] ⊗ Δ[1] → N` constant at `x` over `0` and at `y` over `1`.

* `fmOf G h₀ h₁ : K → Map_N(x, y)` for a family `G : K ⊗ Δ[1] → N` with `ιv K 0 ≫ G = const x`,
  `ιv K 1 ≫ G = const y`;
* `fmUncurry σ` and `fmOf_fmUncurry`: every family `σ : K → Map_N(x, y)` is `fmOf` of an actual
  family;
* `fmOf_comp`: precomposing `fmOf G` with `u : K' → K` gives `fmOf` of the reparametrised family
  `(u ▷ Δ[1]) ≫ G`.
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite Limits

namespace StableAdams.SectionedFibrationClassification

namespace MappingSpaceParameterFamily

universe w

open SSet CylinderEndpointInclusion MapInv MappingSpace MapPathT

/-- The degenerate simplex of a vertex is the constant map. -/
lemma map_const_eq (n : SimplexCategory) (a : Fin 2) :
    (SSet.stdSimplex.map (SimplexCategory.const n ⦋1⦌ a) : (stdSimplex.obj n : SSet.{w}) ⟶ Δ[1]) =
      SSet.const (vtx a) := by
  ext U t
  apply stdSimplex.objEquiv.injective
  ext i : 3
  rfl

lemma endIncl_eq (n : SimplexCategory) (a : Fin 2) :
    (endIncl n a : (stdSimplex.obj n : SSet.{w}) ⟶ _) = ιv _ a := by
  rw [endIncl, map_const_eq]

lemma endIncl_whisker {K : SSet.{w}} (n : SimplexCategory) (f : (stdSimplex.obj n : SSet.{w}) ⟶ K) (a : Fin 2) :
    endIncl n a ≫ (f ▷ Δ[1]) = f ≫ ιv K a := by
  rw [endIncl_eq]
  apply CartesianMonoidalCategory.hom_ext <;> simp

section Fam

variable {N : SSet.{w}} {x y : N _⦋0⦌}

/-- **The family of mapping-space simplices of a family `K ⊗ Δ[1] → N` with constant ends.** -/
def fmOf {K : SSet.{w}} (G : K ⊗ Δ[1] ⟶ N) (h₀ : ιv K 0 ≫ G = SSet.const x) (h₁ : ιv K 1 ≫ G = SSet.const y) :
    K ⟶ FMap x y where
  app U := ↾fun z => ⟨(SSet.yonedaEquiv.symm z ▷ Δ[1]) ≫ G, by
    refine ⟨?_, ?_⟩
    · rw [← Category.assoc, endIncl_whisker, Category.assoc, h₀, SSet.comp_const]
    · rw [← Category.assoc, endIncl_whisker, Category.assoc, h₁, SSet.comp_const]⟩
  naturality U V θ := ConcreteCategory.hom_ext _ _ fun z => Subtype.ext (by
    change (SSet.yonedaEquiv.symm (K.map θ z) ▷ Δ[1]) ≫ G =
      (SSet.stdSimplex.map θ.unop ▷ Δ[1]) ≫ (SSet.yonedaEquiv.symm z ▷ Δ[1]) ≫ G
    rw [show θ = θ.unop.op from rfl, ← yonedaEquiv_symm_naturality_left, comp_whiskerRight, Category.assoc]
    rfl)

lemma fmOf_app_val {K : SSet.{w}} (G : K ⊗ Δ[1] ⟶ N) (h₀ : ιv K 0 ≫ G = SSet.const x)
    (h₁ : ιv K 1 ≫ G = SSet.const y) {U : SimplexCategoryᵒᵖ} (z : K.obj U) :
    ((fmOf G h₀ h₁).app U z).1 = (SSet.yonedaEquiv.symm z ▷ Δ[1]) ≫ G := rfl

lemma ends_comp {K K' : SSet.{w}} (u : K' ⟶ K) (G : K ⊗ Δ[1] ⟶ N) {v : N _⦋0⦌} (a : Fin 2)
    (h : ιv K a ≫ G = SSet.const v) : ιv K' a ≫ (u ▷ Δ[1]) ≫ G = SSet.const v := by
  have e : ιv K' a ≫ (u ▷ Δ[1]) = u ≫ ιv K a := by
    apply CartesianMonoidalCategory.hom_ext <;> simp
  rw [← Category.assoc, e, Category.assoc, h, SSet.comp_const]

/-- **Reparametrisation**: `u ≫ fmOf G = fmOf ((u ▷ Δ[1]) ≫ G)`. -/
lemma fmOf_comp {K K' : SSet.{w}} (u : K' ⟶ K) (G : K ⊗ Δ[1] ⟶ N) (h₀ : ιv K 0 ≫ G = SSet.const x)
    (h₁ : ιv K 1 ≫ G = SSet.const y) :
    u ≫ fmOf G h₀ h₁ = fmOf ((u ▷ Δ[1]) ≫ G) (ends_comp u G 0 h₀) (ends_comp u G 1 h₁) := by
  refine NatTrans.ext (funext fun U => ConcreteCategory.hom_ext _ _ fun z => Subtype.ext ?_)
  change (SSet.yonedaEquiv.symm (u.app U z) ▷ Δ[1]) ≫ G = (SSet.yonedaEquiv.symm z ▷ Δ[1]) ≫ (u ▷ Δ[1]) ≫ G
  rw [← Category.assoc, ← comp_whiskerRight, SSet.yonedaEquiv_symm_comp]

/-- **The uncurried family of a family of mapping-space simplices.** -/
noncomputable def fmUncurry {K : SSet.{w}} (σ : K ⟶ FMap x y) : K ⊗ Δ[1] ⟶ N :=
  (β_ K Δ[1]).hom ≫ PW.uncurryM (σ ≫ FMapIncl x y)

lemma fmOf_incl {K : SSet.{w}} (G : K ⊗ Δ[1] ⟶ N) (h₀ : ιv K 0 ≫ G = SSet.const x)
    (h₁ : ιv K 1 ≫ G = SSet.const y) : fmOf G h₀ h₁ ≫ FMapIncl x y = PW.curryM ((β_ Δ[1] K).hom ≫ G) := by
  refine NatTrans.ext (funext fun U => ConcreteCategory.hom_ext _ _ fun z => ?_)
  change (β_ Δ[1] (stdSimplex.obj U.unop)).hom ≫ (SSet.yonedaEquiv.symm z ▷ Δ[1]) ≫ G =
    (Δ[1] ◁ SSet.yonedaEquiv.symm z) ≫ (β_ Δ[1] K).hom ≫ G
  rw [← Category.assoc, ← Category.assoc, BraidedCategory.braiding_naturality_right]

lemma lift_const_uncurry {K : SSet.{w}} (g : K ⟶ FunComplex.pathObj N) (i : Fin 2) :
    lift (SSet.const (vtx i)) (𝟙 K) ≫ PW.uncurryM g = g ≫ FunComplex.eval N i := by
  ext U z
  change (g.app U z : Δ[1] ⊗ SSet.stdSimplex.obj U.unop ⟶ N).app U ((SSet.const (vtx i) : K ⟶ Δ[1]).app U z,
      PW.idS U) = SSet.yonedaEquiv (FunComplex.vertexSection i U.unop ≫ g.app U z)
  change _ = (FunComplex.vertexSection i U.unop ≫ g.app U z).app U (PW.idS U)
  change _ = (g.app U z : Δ[1] ⊗ SSet.stdSimplex.obj U.unop ⟶ N).app U
    ((SSet.stdSimplex.map (SimplexCategory.const _ _ i)).app U (PW.idS U), PW.idS U)
  congr 2

lemma fmUncurry_end {K : SSet.{w}} (σ : K ⟶ FMap x y) (i : Fin 2) :
    ιv K i ≫ fmUncurry σ = σ ≫ FMapIncl x y ≫ FunComplex.eval N i := by
  rw [fmUncurry, ← Category.assoc, show ιv K i ≫ (β_ K Δ[1]).hom = lift (SSet.const (vtx i)) (𝟙 K) by
    apply CartesianMonoidalCategory.hom_ext <;> simp, lift_const_uncurry, Category.assoc]

lemma fmUncurry_end0 {K : SSet.{w}} (σ : K ⟶ FMap x y) : ιv K 0 ≫ fmUncurry σ = SSet.const x := by
  rw [fmUncurry_end]
  have h := congrArg (fun φ => σ ≫ φ ≫ CartesianMonoidalCategory.fst N N) (FMap_w x y)
  simp only [Category.assoc, ends, ptPair, lift_fst] at h
  rw [h, SSet.comp_const, SSet.comp_const]

lemma fmUncurry_end1 {K : SSet.{w}} (σ : K ⟶ FMap x y) : ιv K 1 ≫ fmUncurry σ = SSet.const y := by
  rw [fmUncurry_end]
  have h := congrArg (fun φ => σ ≫ φ ≫ CartesianMonoidalCategory.snd N N) (FMap_w x y)
  simp only [Category.assoc, ends, ptPair, lift_snd] at h
  rw [h, SSet.comp_const, SSet.comp_const]

/-- **Every family of mapping-space simplices is `fmOf` of an actual family.** -/
theorem fmOf_fmUncurry {K : SSet.{w}} (σ : K ⟶ FMap x y) :
    fmOf (fmUncurry σ) (fmUncurry_end0 σ) (fmUncurry_end1 σ) = σ := by
  apply (FMap_isPullback x y).hom_ext
  · rw [fmOf_incl, fmUncurry, ← Category.assoc, SymmetricCategory.symmetry, Category.id_comp, PW.curry_uncurry]
  · exact ProductCone.toPt_ext _ _

end Fam

end MappingSpaceParameterFamily

end StableAdams.SectionedFibrationClassification
