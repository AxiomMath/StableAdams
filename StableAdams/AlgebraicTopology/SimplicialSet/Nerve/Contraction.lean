module

public import Mathlib.AlgebraicTopology.SimplicialSet.Monoidal
public import Mathlib.Combinatorics.Quiver.ReflQuiver
public import StableAdams.Topology.Homotopy.WeakHomotopyEquivalence.Basic
import Mathlib.Tactic.Lemma
import StableAdams.AlgebraicTopology.ModelCategory.KanQuillen.TrivialFibration
import StableAdams.Topology.Homotopy.WeakHomotopyEquivalence.TwoOutOfThree
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Simplicial contractions and weak equivalences

* `isWeakEquivalence_of_deformation`: a map `f : X ⟶ Y` with a section `s` such that `f ≫ s` is
  simplicially homotopic to the identity is a Kan–Quillen weak equivalence, without a Kan
  hypothesis; hence a contraction onto a vertex makes `X ⟶ Δ[0]` a weak equivalence
  (`isWeakEquivalence_toPoint_of_contraction`);
* a category with a terminal object `T` has a simplicial contraction of its nerve onto the vertex
  `T` (`nerveContraction`), built from the functor `C × [1] ⥤ C` which is the identity on `0`, the
  constant `T` on `1` and the unique arrows to `T` on mixed arrows;
* `Δ[n]` contracts onto its last vertex (`stdContraction`).
-/

open CategoryTheory Limits Opposite Simplicial MonoidalCategory CartesianMonoidalCategory

namespace StableAdams.GammaSpaceHomotopyTheory.RelativeCategoryHammocks.DeltaComma

universe u

/-! ### Contractions give weak equivalences -/

section Generic

variable {X Y : SSet.{u}}

/-- A map with a section `s` such that `f ≫ s` is homotopic to the identity is weak. -/
theorem isWeakEquivalence_of_deformation (f : X ⟶ Y) (s : Y ⟶ X) (hs : s ≫ f = 𝟙 Y)
    (H : X ⊗ Δ[1] ⟶ X) (h₀ : SSet.ι₀ ≫ H = 𝟙 X) (h₁ : SSet.ι₁ ≫ H = f ≫ s) :
    SSetW.IsWeakEquivalence f := by
  have hom := KanQuillen.homotopic_of_homotopy H h₀ h₁
  unfold SSetW.IsWeakEquivalence
  refine IsWeakHomotopyEquivalence.of_comp_of_comp (g := (SSet.toTop.map s).hom) ?_ ?_
  · rw [← TopCat.hom_comp, ← Functor.map_comp]
    rw [CategoryTheory.Functor.map_id, TopCat.hom_id] at hom
    exact IsWeakHomotopyEquivalence.of_homotopic hom IsWeakHomotopyEquivalence.id
  · rw [← TopCat.hom_comp, ← Functor.map_comp, hs, CategoryTheory.Functor.map_id, TopCat.hom_id]
    exact IsWeakHomotopyEquivalence.id

variable (x₀ : X _⦋0⦌) (H : X ⊗ Δ[1] ⟶ X) (h₀ : SSet.ι₀ ≫ H = 𝟙 X)
  (h₁ : SSet.ι₁ ≫ H = SSet.const x₀)

include h₀ h₁ in
/-- **A simplicial set contracting onto a vertex is weakly contractible.** -/
theorem isWeakEquivalence_toPoint_of_contraction :
    SSetW.IsWeakEquivalence (SSet.stdSimplex.isTerminalObj₀.from X) :=
  isWeakEquivalence_of_deformation _ (SSet.const x₀)
    (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _) H h₀ (by rw [h₁]; rfl)

end Generic

/-! ### The nerve of a category with a terminal object -/

section Nerve

variable {C : Type u} [SmallCategory C] {T : C} (hT : IsTerminal T)

/-- `c ↦ (c ⟶ T)`. -/
def toTerm : C ⥤ ComposableArrows C 1 where
  obj c := ComposableArrows.mk₁ (hT.from c)
  map f := ComposableArrows.homMk₁ f (𝟙 T) (hT.hom_ext _ _)
  map_id _ := ComposableArrows.hom_ext₁ rfl rfl
  map_comp _ _ := ComposableArrows.hom_ext₁ rfl (Category.id_comp _).symm

/-- The functor `C × [1] ⥤ C`: identity on `0`, constant `T` on `1`. -/
def cylFun : C × Fin 2 ⥤ C := Functor.uncurry.obj (toTerm hT)

/-- **The contraction of `N C` onto the vertex `T`.** -/
def nerveContraction : nerve C ⊗ Δ[1] ⟶ nerve C where
  app _ := TypeCat.ofHom fun z =>
    Functor.prod' z.1 (SSet.stdSimplex.objEquiv z.2).toOrderHom.monotone.functor ⋙ cylFun hT
  naturality _ _ _ := rfl

/-- The vertex `T` of `N C`. -/
def termVertex (T : C) : (nerve C) _⦋0⦌ := ComposableArrows.mk₀ T

lemma ι₀_nerveContraction : SSet.ι₀ ≫ nerveContraction hT = 𝟙 (nerve C) := by
  ext q F
  refine CategoryTheory.Functor.ext (fun j => rfl) (fun j j' h => ?_)
  repeat erw [eqToHom_refl]
  erw [Category.id_comp, Category.comp_id]
  change ((toTerm hT).map (F.map h)).app 0 ≫ ((toTerm hT).obj (F.obj j')).map (𝟙 _) = _
  rw [CategoryTheory.Functor.map_id, Category.comp_id]
  rfl

lemma ι₁_nerveContraction :
    SSet.ι₁ ≫ nerveContraction hT = SSet.const (termVertex T) := by
  ext q F
  refine CategoryTheory.Functor.ext (fun j => rfl) (fun j j' h => ?_)
  repeat erw [eqToHom_refl]
  erw [Category.id_comp, Category.comp_id]
  change ((toTerm hT).map (F.map h)).app 1 ≫ ((toTerm hT).obj (F.obj j')).map (𝟙 _) = _
  rw [CategoryTheory.Functor.map_id, Category.comp_id]
  rfl

end Nerve

/-! ### The standard simplex contracts onto its last vertex -/

section Std

variable (n : ℕ)

/-- The value of the contraction of `Δ[n]`: `j ↦ x j` where `s j = 0`, and `n` where `s j = 1`. -/
def stdContractionFun {q : ℕ} (x : Fin (q + 1) →o Fin (n + 1)) (s : Fin (q + 1) →o Fin 2) :
    Fin (q + 1) →o Fin (n + 1) where
  toFun j := if s j = 0 then x j else Fin.last n
  monotone' j j' h := by
    dsimp only
    split_ifs with h₁ h₂ h₂
    · exact x.monotone h
    · exact Fin.le_last _
    · exfalso
      have := s.monotone h
      rw [h₂] at this
      have : s j = 0 := Fin.le_zero_iff.1 this
      exact h₁ this
    · exact le_rfl

/-- **The contraction of `Δ[n]` onto its last vertex.** -/
def stdContraction : (Δ[n] : SSet.{u}) ⊗ Δ[1] ⟶ Δ[n] where
  app _ := TypeCat.ofHom fun z => SSet.stdSimplex.objEquiv.symm (SimplexCategory.Hom.mk
    (stdContractionFun n (SSet.stdSimplex.objEquiv z.1).toOrderHom
      (SSet.stdSimplex.objEquiv z.2).toOrderHom))
  naturality _ _ _ := rfl

/-- The last vertex of `Δ[n]`. -/
def lastVertex : (Δ[n] : SSet.{u}) _⦋0⦌ := SSet.stdSimplex.obj₀Equiv.symm (Fin.last n)

lemma ι₀_stdContraction : SSet.ι₀ ≫ stdContraction.{u} n = 𝟙 _ := by
  ext q x
  apply SSet.stdSimplex.objEquiv.injective
  ext j : 3
  rfl

lemma ι₁_stdContraction : SSet.ι₁ ≫ stdContraction.{u} n = SSet.const (lastVertex n) := by
  ext q x
  apply SSet.stdSimplex.objEquiv.injective
  ext j : 3
  rfl

end Std

end StableAdams.GammaSpaceHomotopyTheory.RelativeCategoryHammocks.DeltaComma
