module

public import Mathlib.AlgebraicTopology.SimplicialSet.Homotopy
public import StableAdams.AlgebraicTopology.Spectra.Symmetric.StableModelStructure.Generators.MappingCylinder
public import StableAdams.CategoryTheory.Monoidal.Closed.ParametrizedAdjunction
import Mathlib.Tactic.Linter.Style
import Mathlib.Tactic.TypeStar
import StableAdams.AlgebraicTopology.SimplicialSet.WeakHomotopyEquivalence.SimplicialHomotopy
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Tensor homotopies and mapping complexes

For a monoidal functor `L` and a parametrized adjunction `(Y, K) ↦ Y ⊗ L K ⊣₂ G`, a tensor homotopy
`H : Y ⊗ L I₊ ⟶ Y` between `g₀` and `g₁` induces an actual simplicial homotopy between the
underlying maps `G(g₀, X)` and `G(g₁, X)` of mapping complexes, for every `X`
(`homotopyG`). A tensor deformation retraction therefore makes `G(r, X)` a weak equivalence for
every `X`, without fibrancy (`mapR_weak_of_deformation`).
-/

open CategoryTheory Limits Opposite Simplicial MonoidalCategory MonoidalClosed

namespace StableAdams.ConnectiveComplexKTheory.SymStab

attribute [local instance high] CategoryTheory.CategoryStruct.toQuiver

open StableAdams.SectionedFibrationClassification.SymSp

section Generic

variable {C D : Type*} [Category C] [Category D] [MonoidalCategory C]
  [MonoidalCategory D] {L : D ⥤ C} [L.Monoidal] {G : Cᵒᵖ ⥤ C ⥤ D} (adj : ParamAdj.tensL L ⊣₂ G)

/-- The evaluation `Y ⊗ L G(Y, X) ⟶ X`. -/
noncomputable abbrev evG (Y X : C) :
    ((ParamAdj.tensL L).obj Y).obj ((G.obj (op Y)).obj X) ⟶ X :=
  adj.homEquiv.symm (𝟙 _)

/-- The homotopy `I ⊗ G(Y, X) ⟶ G(Y, X)` induced by `H : Y ⊗ L I ⟶ Y`. -/
noncomputable def mapHtpyG {Y : C} {I : D} (H : Y ⊗ L.obj I ⟶ Y) (X : C) :
    I ⊗ (G.obj (op Y)).obj X ⟶ (G.obj (op Y)).obj X :=
  adj.homEquiv
    (Y ◁ (Functor.Monoidal.μIso L I _).inv ≫ (α_ Y _ _).inv ≫ H ▷ _ ≫ evG adj Y X)

theorem homEquiv_symm_mapR {Y : C} (g : Y ⟶ Y) (X : C) :
    adj.homEquiv.symm ((G.map g.op).app X) =
      g ▷ _ ≫ evG adj Y X := by
  have h := adj.homEquiv_symm_naturality_one g
    (𝟙 ((G.obj (op Y)).obj X))
  rw [Category.id_comp] at h
  exact h

@[reassoc]
theorem endpt_coherence (Y : C) {I M : D} (e : 𝟙_ D ⟶ I) (H : Y ⊗ L.obj I ⟶ Y) :
    Y ◁ L.map ((λ_ M).inv ≫ e ▷ M) ≫ Y ◁ (Functor.Monoidal.μIso L I M).inv ≫ (α_ _ _ _).inv ≫
        H ▷ L.obj M =
      ((ρ_ Y).inv ≫ Y ◁ Functor.LaxMonoidal.ε L ≫ Y ◁ L.map e ≫ H) ▷ L.obj M := by
  rw [L.map_comp, Functor.Monoidal.map_leftUnitor_inv]
  simp only [Functor.Monoidal.μIso_inv, MonoidalCategory.whiskerLeft_comp, Category.assoc,
    comp_whiskerRight]
  rw [← MonoidalCategory.whiskerLeft_comp_assoc (f := Functor.LaxMonoidal.μ L (𝟙_ D) M),
    ← Functor.LaxMonoidal.μ_natural_left, MonoidalCategory.whiskerLeft_comp_assoc,
    ← MonoidalCategory.whiskerLeft_comp_assoc (f := Functor.LaxMonoidal.μ L I M),
    Functor.Monoidal.μ_δ, MonoidalCategory.whiskerLeft_id, Category.id_comp,
    associator_inv_naturality_middle_assoc, associator_inv_naturality_middle_assoc,
    ← triangle_assoc_comp_right_inv_assoc, Iso.hom_inv_id_assoc]

/-- **The endpoints of the induced homotopy.** -/
theorem mapHtpyG_endpt {Y : C} {I : D} (H : Y ⊗ L.obj I ⟶ Y) (X : C) (e : 𝟙_ D ⟶ I) (g : Y ⟶ Y)
    (hg : (ρ_ Y).inv ≫ Y ◁ Functor.LaxMonoidal.ε L ≫ Y ◁ L.map e ≫ H = g) :
    (λ_ _).inv ≫ e ▷ _ ≫ mapHtpyG adj H X = (G.map g.op).app X := by
  apply adj.homEquiv.symm.injective
  rw [homEquiv_symm_mapR, mapHtpyG, adj.homEquiv_symm_naturality_two,
    adj.homEquiv_symm_naturality_two, Equiv.symm_apply_apply]
  change Y ◁ L.map (λ_ _).inv ≫ Y ◁ L.map (e ▷ _) ≫ _ = _
  rw [← MonoidalCategory.whiskerLeft_comp_assoc, ← L.map_comp, endpt_coherence_assoc, hg]

end Generic

section Pointed

open StableAdams.AlgebraicPermutativeCategories.SimplicialSymmetricSpectra

/-- The simplicial homotopy underlying a pointed homotopy `I₊ ∧ M ⟶ M`. -/
noncomputable def ssetHtpy {M : PointedSSet.{0}} (G : Iplus ⊗ M ⟶ M) : M.right ⊗ Δ[1] ⟶ M.right :=
  CartesianMonoidalCategory.lift (CartesianMonoidalCategory.snd _ _ ≫ (coprod.inr : (Δ[1] : SSet.{0}) ⟶ Δ[0] ⨿ Δ[1])) (CartesianMonoidalCategory.fst _ _) ≫
    PointedSSet.smashProj Iplus M ≫ G.right

theorem endpt_app_unit (i : Fin 2) (n : SimplexCategoryᵒᵖ) :
    (endpt i).right.app n (PointedSSet.tensorUnitSimplex n) =
      (coprod.inr : (Δ[1] : SSet.{0}) ⟶ Δ[0] ⨿ Δ[1]).app n (SSet.stdSimplex.const 1 i n) := by
  change (Δ[0] ⨿ Δ[1] : SSet.{0}).map (toZero n)
    ((coprod.inr : (Δ[1] : SSet.{0}) ⟶ Δ[0] ⨿ Δ[1]).app _ (SSet.stdSimplex.const 1 i _)) = _
  rw [← NatTrans.naturality_apply]
  rfl

theorem ssetHtpy_endpt {M : PointedSSet.{0}} (G : Iplus ⊗ M ⟶ M) (i : Fin 2) :
    CartesianMonoidalCategory.lift (𝟙 M.right) (SSet.const (SSet.stdSimplex.obj₀Equiv.symm i)) ≫ ssetHtpy G =
      ((λ_ M).inv ≫ endpt i ▷ M ≫ G).right := by
  ext n x
  change G.right.app n (PointedSSet.smashMk _ x) =
    G.right.app n ((endpt i ▷ M).right.app n ((λ_ M).inv.right.app n x))
  rw [PointedSSet.leftUnitor_inv_app_apply, PointedSSet.whiskerRight_app_smashMk, endpt_app_unit]
  rfl

/-- The simplicial homotopy of mapping complexes induced by a tensor homotopy (generic). -/
noncomputable def homotopyG {C : Type*} [Category C] [MonoidalCategory C]
    {L : PointedSSet.{0} ⥤ C} [L.Monoidal] {G : Cᵒᵖ ⥤ C ⥤ PointedSSet.{0}}
    (adj : ParamAdj.tensL L ⊣₂ G) {Y : C}
    (H : Y ⊗ L.obj Iplus ⟶ Y) (X : C) (g₀ g₁ : Y ⟶ Y)
    (h₀ : (ρ_ Y).inv ≫ Y ◁ Functor.LaxMonoidal.ε L ≫ Y ◁ L.map (endpt 0) ≫ H = g₀)
    (h₁ : (ρ_ Y).inv ≫ Y ◁ Functor.LaxMonoidal.ε L ≫ Y ◁ L.map (endpt 1) ≫ H = g₁) :
    SSet.Homotopy ((G.map g₀.op).app X).right
      ((G.map g₁.op).app X).right where
  h := ssetHtpy (mapHtpyG adj H X)
  h₀ := by
    show SSet.ι₀ ≫ _ = ((G.map g₀.op).app X).right
    rw [SSet.ι₀, ssetHtpy_endpt, mapHtpyG_endpt adj H X (endpt 0) g₀ h₀]
  h₁ := by
    show SSet.ι₁ ≫ _ = ((G.map g₁.op).app X).right
    rw [SSet.ι₁, ssetHtpy_endpt, mapHtpyG_endpt adj H X (endpt 1) g₁ h₁]
  rel := by
    ext n x
    exact absurd x.1.2 (Set.notMem_empty _)

/-- **A tensor deformation retraction makes `Map(r, X)` weak for every `X`** (generic). If
`t ≫ r = 𝟙` and `H : Y ⊗ L I₊ ⟶ Y` deforms `𝟙` to `r ≫ t`, then `G(r, X)` is a simplicial
homotopy equivalence, hence a weak equivalence, for every `X`, with no fibrancy hypothesis. -/
theorem mapR_weak_of_deformation {C : Type*} [Category C] [MonoidalCategory C]
    {L : PointedSSet.{0} ⥤ C} [L.Monoidal] {G : Cᵒᵖ ⥤ C ⥤ PointedSSet.{0}}
    (adj : ParamAdj.tensL L ⊣₂ G) {Y B : C}
    (r : Y ⟶ B) (t : B ⟶ Y) (htr : t ≫ r = 𝟙 B) (H : Y ⊗ L.obj Iplus ⟶ Y)
    (h₀ : (ρ_ Y).inv ≫ Y ◁ Functor.LaxMonoidal.ε L ≫ Y ◁ L.map (endpt 0) ≫ H = 𝟙 Y)
    (h₁ : (ρ_ Y).inv ≫ Y ◁ Functor.LaxMonoidal.ε L ≫ Y ◁ L.map (endpt 1) ≫ H = r ≫ t) (X : C) :
    StableAdams.GammaSpaceHomotopyTheory.SSetW.IsWeakEquivalence ((G.map r.op).app X).right := by
  have hft : ((G.map r.op).app X).right ≫ ((G.map t.op).app X).right =
      𝟙 _ := by
    rw [← Under.comp_right, ← NatTrans.comp_app, ← Functor.map_comp, ← op_comp, htr, op_id,
      CategoryTheory.Functor.map_id, NatTrans.id_app, Under.id_right]
  have htf : ((G.map t.op).app X).right ≫ ((G.map r.op).app X).right =
      ((G.map (r ≫ t).op).app X).right := by
    rw [← Under.comp_right, ← NatTrans.comp_app, ← Functor.map_comp, ← op_comp]
  have hid : ((G.map (𝟙 Y).op).app X).right = 𝟙 _ := by
    rw [op_id, CategoryTheory.Functor.map_id, NatTrans.id_app, Under.id_right]
  refine (StableAdams.SectionedFibrationClassification.simplicial_homotopy_equivalence_weak _ (((G.map t.op).app X).right) ?_ ?_).1
  · rw [hft]; exact Relation.EqvGen.refl _
  · rw [htf, ← hid]
    exact Relation.EqvGen.symm _ _ (StableAdams.SectionedFibrationClassification.SimpWeak.SimpHomotopic.of_homotopy
      (homotopyG adj H X (𝟙 Y) (r ≫ t) h₀ h₁))

end Pointed

end StableAdams.ConnectiveComplexKTheory.SymStab
