module

public import StableAdams.AlgebraicTopology.Quasicategory.CatInfty.Composition
public import StableAdams.AlgebraicTopology.Quasicategory.Core.Basic
import Mathlib.Tactic.Lemma
import StableAdams.AlgebraicTopology.Quasicategory.Functor.PathEvaluation
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The core enrichment of quasicategories

`QCatObj.{u}` (quasicategories in `SSet.{u}`, a type in `Type (u+1)`) is enriched over `SSet.{u}` with
`𝒞(E, F) = 𝓕(E, F) = (F^E)^≃`, composition the core restriction of `(f, g) ↦ ((e, t) ↦ g(f(e, t), t))`
and identity the constant identity family. The enriched unit and associativity equations hold
literally (degreewise equalities of maps `E × Δ[n] → G`).
-/

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory Simplicial Opposite

namespace StableAdams.SectionedFibrationClassification

namespace QCatEnr

universe u

open SSet FunComplex QCat PW

/-- **Quasicategories** in `SSet.{u}` (the objects of the core enrichment). -/
structure QCatObj : Type (u + 1) where
  /-- the underlying simplicial set -/
  X : SSet.{u}
  [q : X.Quasicategory]

attribute [instance] QCatObj.q

/-- The hom object `𝒞(E, F) = 𝓕(E, F) = (F^E)^≃`. -/
abbrev HomC (E F : QCatObj.{u}) : SSet.{u} := Core.FCore E.X F.X

/-- The constant family `fst ≫ w` lies in the core in every degree. -/
lemma fst_mem {E F : SSet.{u}} [F.Quasicategory] (w : E ⟶ F) (U : SimplexCategoryᵒᵖ) :
    (fst E (SSet.stdSimplex.obj U.unop) ≫ w : (Fun E F).obj U) ∈ (Core.core (Fun E F)).obj U := by
  intro α
  have h : (Fun E F).map α.op (fst E (SSet.stdSimplex.obj U.unop) ≫ w : (Fun E F).obj U) =
      (fst E Δ[1] ≫ w : (Fun E F) _⦋1⦌) := by
    change (E ◁ SSet.stdSimplex.map α) ≫ fst _ _ ≫ w = _
    rw [whiskerLeft_fst_assoc]
  rw [h]
  exact degen_edge_fun w

/-- **The constant family** `{w} : 𝟙 ⟶ 𝓕(E, F)` at a map `w : E ⟶ F`. -/
def cstC {E F : SSet.{u}} [F.Quasicategory] (w : E ⟶ F) : 𝟙_ SSet.{u} ⟶ Core.FCore E F where
  app U := ↾fun _ => ⟨fst E (SSet.stdSimplex.obj U.unop) ≫ w, fst_mem w U⟩
  naturality U V θ := ConcreteCategory.hom_ext _ _ fun _ => Subtype.ext (by
    change fst E (SSet.stdSimplex.obj V.unop) ≫ w = (E ◁ SSet.stdSimplex.map θ.unop) ≫ fst _ _ ≫ w
    rw [whiskerLeft_fst_assoc])

lemma cstC_app {E F : SSet.{u}} [F.Quasicategory] (w : E ⟶ F) (U : SimplexCategoryᵒᵖ) (x) :
    ((cstC w).app U x).1 = fst E (SSet.stdSimplex.obj U.unop) ≫ w := rfl

/-- **Composition on cores** `𝓕(E, F) ⊗ 𝓕(F, G) ⟶ 𝓕(E, G)`. -/
def compC (E F G : SSet.{u}) [F.Quasicategory] [G.Quasicategory] :
    Core.FCore E F ⊗ Core.FCore F G ⟶ Core.FCore E G :=
  Subcomplex.lift (((Core.core (Fun E F)).ι ⊗ₘ (Core.core (Fun F G)).ι) ≫ compF E F G) (by
    rintro U _ ⟨σ, rfl⟩ α
    have h := NatTrans.naturality_apply (compF E F G) α.op
      ((σ.1.1, σ.2.1) : (Fun E F ⊗ Fun F G : SSet.{u}).obj U)
    change IsEquivEdge (SSet.Edge.mk' ((Fun E G).map α.op ((compF E F G).app U (σ.1.1, σ.2.1))))
    rw [show (Fun E G).map α.op ((compF E F G).app U (σ.1.1, σ.2.1)) = _ from h.symm]
    exact isEquivEdge_compF _ _ (σ.1.2 α) (σ.2.2 α))

/-- **The composition formula**: `(g, f)(t, e) = g(t, f(t, e))`, as maps `E × Δ[n] → G`. -/
lemma compC_app (E F G : SSet.{u}) [F.Quasicategory] [G.Quasicategory] {U : SimplexCategoryᵒᵖ}
    (f : (Core.FCore E F).obj U) (g : (Core.FCore F G).obj U) :
    ((compC E F G).app U ((f, g) : (Core.FCore E F ⊗ Core.FCore F G : SSet.{u}).obj U)).1 =
      lift (f.1 : E ⊗ SSet.stdSimplex.obj U.unop ⟶ F) (snd _ _) ≫ (g.1 : F ⊗ SSet.stdSimplex.obj U.unop ⟶ G) :=
  rfl

/-- Left unit law on cores. -/
lemma compC_id_comp (E F : SSet.{u}) [E.Quasicategory] [F.Quasicategory] :
    (λ_ (Core.FCore E F)).inv ≫ cstC (𝟙 E) ▷ _ ≫ compC E E F = 𝟙 _ := by
  ext U x
  refine Subtype.ext ?_
  let x' : E ⊗ SSet.stdSimplex.obj U.unop ⟶ F := x.1
  change lift (fst E (SSet.stdSimplex.obj U.unop) ≫ 𝟙 E) (snd _ _) ≫ x' = x'
  rw [Category.comp_id, show lift (fst E (SSet.stdSimplex.obj U.unop)) (snd _ _) = 𝟙 _ from by
    apply CartesianMonoidalCategory.hom_ext <;> simp, Category.id_comp]

/-- Right unit law on cores. -/
lemma compC_comp_id (E F : SSet.{u}) [F.Quasicategory] :
    (ρ_ (Core.FCore E F)).inv ≫ _ ◁ cstC (𝟙 F) ≫ compC E F F = 𝟙 _ := by
  ext U x
  refine Subtype.ext ?_
  let x' : E ⊗ SSet.stdSimplex.obj U.unop ⟶ F := x.1
  change lift x' (snd _ _) ≫ (fst F (SSet.stdSimplex.obj U.unop) ≫ 𝟙 F) = x'
  rw [Category.comp_id, lift_fst]

/-- Associativity on cores. -/
lemma compC_assoc (W X Y Z : SSet.{u}) [X.Quasicategory] [Y.Quasicategory] [Z.Quasicategory] :
    (α_ _ _ _).inv ≫ compC W X Y ▷ _ ≫ compC W Y Z = _ ◁ compC X Y Z ≫ compC W X Z := by
  ext U ⟨f, g, h⟩
  refine Subtype.ext ?_
  let f' : W ⊗ SSet.stdSimplex.obj U.unop ⟶ X := f.1
  let g' : X ⊗ SSet.stdSimplex.obj U.unop ⟶ Y := g.1
  let h' : Y ⊗ SSet.stdSimplex.obj U.unop ⟶ Z := h.1
  change lift (lift f' (snd _ _) ≫ g') (snd _ _) ≫ h' = lift f' (snd _ _) ≫ lift g' (snd _ _) ≫ h'
  rw [← Category.assoc]
  congr 1

/-- **The core enrichment** of quasicategories. -/
instance enr : EnrichedCategory SSet.{u} QCatObj.{u} where
  Hom E F := HomC E F
  id E := cstC (𝟙 E.X)
  comp E F G := compC E.X F.X G.X
  id_comp E F := compC_id_comp E.X F.X
  comp_id E F := compC_comp_id E.X F.X
  assoc W X Y Z := compC_assoc W.X X.X Y.X Z.X

end QCatEnr

end StableAdams.SectionedFibrationClassification
