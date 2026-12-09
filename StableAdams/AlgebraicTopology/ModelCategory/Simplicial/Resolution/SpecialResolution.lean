module

public import StableAdams.AlgebraicTopology.ModelCategory.Reedy.FunctorialFactorization.DegreeZeroIdentity
public import StableAdams.AlgebraicTopology.ModelCategory.Reedy.FunctorialFactorization.SimplexCategory
public import Mathlib.AlgebraicTopology.ModelCategory.Bifibrant
public import Mathlib.CategoryTheory.Limits.Shapes.FiniteProducts
import Aesop.Main
import Mathlib.Algebra.Order.Algebra
import Mathlib.AlgebraicTopology.SimplicialObject.Basic
import Mathlib.Data.EReal.Operations
import Mathlib.Geometry.Convex.ConvexSpace.Defs
import Mathlib.Tactic.Lemma
import Mathlib.Topology.MetricSpace.Bounded
import StableAdams.AlgebraicTopology.ModelCategory.Reedy.FunctorialFactorization.TrivialClasses

@[expose] public section

/-!
# Special resolutions with bifibrant levels

In a model category `M` with all small (co)limits
and chosen functorial factorizations for both model pairs, for every bifibrant `X`, `Y` there are
an augmented cosimplicial object `X^• → cX` and a coaugmented simplicial object `cY → Y_•` with
`X^0 = X`, `Y_0 = Y`, all levels bifibrant, `X^•` Reedy cofibrant and `Y_•` Reedy fibrant, every
augmentation `X^n → X` a trivial fibration and every coaugmentation `Y → Y_n` a trivial
cofibration; all functorial in ordinary maps of bifibrant objects.

Construction: `X^•` is the Reedy factorization of `c∅ → cX` into a
Reedy cofibration followed by a Reedy trivial fibration, built degree by degree with the identity
in degree zero (`StableAdams.GammaSpaceHomotopyTheory.StrictSequentialSpectrumModel.ReedyZero`); dually `Y_•` factors `cY → c*`. The inverse-limit
(matching) and direct-colimit (latching) lifting inductions are
`fst_mem_rlp` / `inl_mem_llp`.
-/

open CategoryTheory Limits HomotopicalAlgebra MorphismProperty Opposite
set_option linter.unusedSectionVars false

namespace StableAdams.GammaSpaceHomotopyTheory.StrictSequentialSpectrumModel.SpecialResolution

open ReedyFunctorialFactorization Reedy SimplexReedy ReedyZero

universe u v' u'

section Generic

variable {R : Type u} [SmallCategory R] {W₁ W₂ : MorphismProperty R}
  [W₁.IsMultiplicative] [W₂.IsMultiplicative] (r : ReedyStructure W₁ W₂ ℕ)
variable {C : Type u'} [Category.{v'} C] [HasColimitsOfSize.{u, u} C] [HasLimitsOfSize.{u, u} C]
  [ModelCategory C]

attribute [local instance] hasPushouts_of_small hasPullbacks_of_small

variable {F G : R ⥤ C} (i : F ⟶ G)

/-- **Direct latching induction**: relative latching cofibrations give levelwise cofibrations. -/
lemma app_mem_cofibrations (h : ∀ x, cofibrations C (relLatch r i x)) (x : R) :
    cofibrations C (i.app x) := by
  have hinl : cofibrations C (pushout.inl (latchMap r F x) (latchFMap r i x)) := by
    rw [cofibrations_eq_llp]
    exact inl_mem_llp r i _ x fun s _ => cofibrations_eq_llp (C := C) ▸ h s
  rw [← inl_relLatch r i x]
  exact (cofibrations C).comp_mem _ _ hinl (h x)

/-- Relative latching trivial cofibrations give levelwise trivial cofibrations. -/
lemma app_mem_trivialCofibrations (h : ∀ x, trivialCofibrations C (relLatch r i x)) (x : R) :
    trivialCofibrations C (i.app x) := by
  have hinl : trivialCofibrations C (pushout.inl (latchMap r F x) (latchFMap r i x)) := by
    rw [trivialCofibrations_eq_llp]
    exact inl_mem_llp r i _ x fun s _ => trivialCofibrations_eq_llp (C := C) ▸ h s
  rw [← inl_relLatch r i x]
  exact (trivialCofibrations C).comp_mem _ _ hinl (h x)

/-- **Inverse matching induction**: relative matching fibrations give levelwise fibrations. -/
lemma app_mem_fibrations (h : ∀ x, fibrations C (relMatch r i x)) (x : R) :
    fibrations C (i.app x) := by
  have hfst : fibrations C (pullback.fst (matchMap r G x) (matchFMap r i x)) := by
    rw [fibrations_eq_rlp]
    exact fst_mem_rlp r i _ x fun s _ => fibrations_eq_rlp (C := C) ▸ h s
  rw [← relMatch_fst r i x]
  exact (fibrations C).comp_mem _ _ (h x) hfst

/-- Relative matching trivial fibrations give levelwise trivial fibrations. -/
lemma app_mem_trivialFibrations (h : ∀ x, trivialFibrations C (relMatch r i x)) (x : R) :
    trivialFibrations C (i.app x) := by
  have hfst : trivialFibrations C (pullback.fst (matchMap r G x) (matchFMap r i x)) := by
    rw [trivialFibrations_eq_rlp]
    exact fst_mem_rlp r i _ x fun s _ => trivialFibrations_eq_rlp (C := C) ▸ h s
  rw [← relMatch_fst r i x]
  exact (trivialFibrations C).comp_mem _ _ (h x) hfst

/-- The constant initial diagram is initial among Reedy diagrams. -/
noncomputable def isInitialConst :
    @IsInitial (ReedyDiagram r C) _ ((Functor.const R).obj (⊥_ C)) :=
  IsInitial.ofUniqueHom (fun G => { app := fun _ => initial.to _ })
    (fun _ _ => NatTrans.ext (funext fun _ => initial.hom_ext _ _))

/-- The constant terminal diagram is terminal among Reedy diagrams. -/
noncomputable def isTerminalConst :
    @IsTerminal (ReedyDiagram r C) _ ((Functor.const R).obj (⊤_ C)) :=
  IsTerminal.ofUniqueHom (fun G => { app := fun _ => terminal.from _ })
    (fun _ _ => NatTrans.ext (funext fun _ => terminal.hom_ext _ _))

end Generic

/-! ### The cosimplicial and simplicial resolutions -/

variable {M : Type u'} [Category.{v'} M] [ModelCategory M]
  [HasColimitsOfSize.{0, 0} M] [HasLimitsOfSize.{0, 0} M]

attribute [local instance] hasPushouts_of_small hasPullbacks_of_small

/-- The arrow `c∅ → cX` of constant cosimplicial objects. -/
@[simps]
noncomputable def coArrow : M ⥤ Arrow (SimplexCategory ⥤ M) where
  obj X := Arrow.mk ((Functor.const SimplexCategory).map (initial.to X))
  map g := Arrow.homMk (𝟙 _) ((Functor.const SimplexCategory).map g) (by
    ext; exact initial.hom_ext _ _)

/-- The arrow `cY → c*` of constant simplicial objects. -/
@[simps]
noncomputable def simpArrow : M ⥤ Arrow (SimplexCategoryᵒᵖ ⥤ M) where
  obj Y := Arrow.mk ((Functor.const SimplexCategoryᵒᵖ).map (terminal.from Y))
  map g := Arrow.homMk ((Functor.const SimplexCategoryᵒᵖ).map g) (𝟙 _) (by
    ext; exact terminal.hom_ext _ _)

variable (ffd₁ : FunctorialFactorizationData (cofibrations M) (trivialFibrations M))
  (ffd₂ : FunctorialFactorizationData (trivialCofibrations M) (fibrations M))

/-- **The cosimplicial resolution** `X ↦ X^•`, functorial in maps of bifibrant objects. -/
noncomputable def coRes : BifibrantObject M ⥤ (SimplexCategory ⥤ M) :=
  (BifibrantObject.ι ⋙ coArrow) ⋙ zFunctor reedy true _ _ ffd₁

/-- The augmentation `X^• → cX`. -/
noncomputable def coAug :
    coRes ffd₁ ⟶ BifibrantObject.ι ⋙ Functor.const SimplexCategory :=
  Functor.whiskerLeft (BifibrantObject.ι ⋙ coArrow) (zFunctorπ reedy true _ _ ffd₁)

/-- The canonical map `c∅ → X^•` (Reedy cofibrancy datum). -/
noncomputable def coUnit (X : BifibrantObject M) :
    (Functor.const SimplexCategory).obj (⊥_ M) ⟶ (coRes ffd₁).obj X :=
  ziInf reedy _ true _ _ ffd₁.factorizationData

/-- **The simplicial resolution** `Y ↦ Y_•`, functorial in maps of bifibrant objects. -/
noncomputable def simpRes : BifibrantObject M ⥤ (SimplexCategoryᵒᵖ ⥤ M) :=
  (BifibrantObject.ι ⋙ simpArrow) ⋙ zFunctor reedyOp false _ _ ffd₂

/-- The coaugmentation `cY → Y_•`. -/
noncomputable def simpCoaug :
    BifibrantObject.ι ⋙ Functor.const SimplexCategoryᵒᵖ ⟶ simpRes ffd₂ :=
  Functor.whiskerLeft (BifibrantObject.ι ⋙ simpArrow) (zFunctorι reedyOp false _ _ ffd₂)

/-- The canonical map `Y_• → c*` (Reedy fibrancy datum). -/
noncomputable def simpCounit (Y : BifibrantObject M) :
    (simpRes ffd₂).obj Y ⟶ (Functor.const SimplexCategoryᵒᵖ).obj (⊤_ M) :=
  zpInf reedyOp _ false _ _ ffd₂.factorizationData

/-! ### The cosimplicial resolution: properties -/

section Cosimplicial

variable (X : BifibrantObject M)

/-- Every relative latching map of `c∅ → X^•` is a cofibration. -/
lemma coUnit_relLatch (n : SimplexCategory) :
    cofibrations M (relLatch reedy (coUnit ffd₁ X) n) :=
  zrelLatch_mem (r := reedy) (f := ((BifibrantObject.ι ⋙ coArrow).obj X).hom) true _ _
    ffd₁.factorizationData (fun _ _ => show cofibrations M (initial.to X.obj) from mem_cofibrations _) n

/-- Every relative matching map of the augmentation `X^• → cX` is a trivial fibration. -/
lemma coAug_relMatch (n : SimplexCategory) :
    trivialFibrations M (relMatch reedy ((coAug ffd₁).app X) n) :=
  zrelMatch_mem (r := reedy) (f := ((BifibrantObject.ι ⋙ coArrow).obj X).hom) true _ _
    ffd₁.factorizationData (fun _ _ => (trivialFibrations M).id_mem _) n

/-- Every augmentation `X^n → X` is a trivial fibration. -/
lemma coAug_app_trivialFibration (n : SimplexCategory) :
    trivialFibrations M (((coAug ffd₁).app X).app n) :=
  app_mem_trivialFibrations reedy _ (coAug_relMatch ffd₁ X) n

/-- `X^•` is Reedy cofibrant. -/
lemma coRes_isCofibrant : IsCofibrant (show ReedyDiagram reedy M from (coRes ffd₁).obj X) := by
  rw [isCofibrant_iff_of_isInitial
    (show @Quiver.Hom (ReedyDiagram reedy M) _ ((Functor.const _).obj (⊥_ M)) ((coRes ffd₁).obj X)
      from coUnit ffd₁ X) (isInitialConst reedy)]
  exact ⟨coUnit_relLatch ffd₁ X⟩

/-- Every level `X^n` is cofibrant. -/
lemma coRes_level_isCofibrant (n : SimplexCategory) : IsCofibrant (((coRes ffd₁).obj X).obj n) := by
  rw [isCofibrant_iff, show initial.to _ = (coUnit ffd₁ X).app n from initial.hom_ext _ _]
  exact ⟨app_mem_cofibrations reedy _ (coUnit_relLatch ffd₁ X) n⟩

/-- Every level `X^n` is fibrant. -/
lemma coRes_level_isFibrant (n : SimplexCategory) : IsFibrant (((coRes ffd₁).obj X).obj n) := by
  have h := coAug_app_trivialFibration ffd₁ X n
  have : Fibration (((coAug ffd₁).app X).app n) := ⟨h.1⟩
  have : IsFibrant (((BifibrantObject.ι ⋙ Functor.const SimplexCategory).obj X).obj n) :=
    (inferInstance : IsFibrant X.obj)
  exact isFibrant_of_fibration (((coAug ffd₁).app X).app n)

end Cosimplicial

/-! ### The simplicial resolution: properties -/

section Simplicial

variable (Y : BifibrantObject M)

/-- Every relative latching map of the coaugmentation `cY → Y_•` is a trivial cofibration. -/
lemma simpCoaug_relLatch (n : SimplexCategoryᵒᵖ) :
    trivialCofibrations M (relLatch reedyOp ((simpCoaug ffd₂).app Y) n) :=
  zrelLatch_mem (r := reedyOp) (f := ((BifibrantObject.ι ⋙ simpArrow).obj Y).hom) false _ _
    ffd₂.factorizationData (fun _ _ => (trivialCofibrations M).id_mem _) n

/-- Every relative matching map of `Y_• → c*` is a fibration. -/
lemma simpCounit_relMatch (n : SimplexCategoryᵒᵖ) :
    fibrations M (relMatch reedyOp (simpCounit ffd₂ Y) n) :=
  zrelMatch_mem (r := reedyOp) (f := ((BifibrantObject.ι ⋙ simpArrow).obj Y).hom) false _ _
    ffd₂.factorizationData (fun _ _ => show fibrations M (terminal.from Y.obj) from mem_fibrations _) n

/-- Every coaugmentation `Y → Y_n` is a trivial cofibration. -/
lemma simpCoaug_app_trivialCofibration (n : SimplexCategoryᵒᵖ) :
    trivialCofibrations M (((simpCoaug ffd₂).app Y).app n) :=
  app_mem_trivialCofibrations reedyOp _ (simpCoaug_relLatch ffd₂ Y) n

/-- `Y_•` is Reedy fibrant. -/
lemma simpRes_isFibrant : IsFibrant (show ReedyDiagram reedyOp M from (simpRes ffd₂).obj Y) := by
  rw [isFibrant_iff_of_isTerminal
    (show @Quiver.Hom (ReedyDiagram reedyOp M) _ ((simpRes ffd₂).obj Y) ((Functor.const _).obj (⊤_ M))
      from simpCounit ffd₂ Y)
    (isTerminalConst reedyOp)]
  exact ⟨simpCounit_relMatch ffd₂ Y⟩

/-- Every level `Y_n` is fibrant. -/
lemma simpRes_level_isFibrant (n : SimplexCategoryᵒᵖ) : IsFibrant (((simpRes ffd₂).obj Y).obj n) := by
  rw [isFibrant_iff, show terminal.from _ = (simpCounit ffd₂ Y).app n from terminal.hom_ext _ _]
  exact ⟨app_mem_fibrations reedyOp _ (simpCounit_relMatch ffd₂ Y) n⟩

/-- Every level `Y_n` is cofibrant. -/
lemma simpRes_level_isCofibrant (n : SimplexCategoryᵒᵖ) :
    IsCofibrant (((simpRes ffd₂).obj Y).obj n) := by
  have h := simpCoaug_app_trivialCofibration ffd₂ Y n
  have : Cofibration (((simpCoaug ffd₂).app Y).app n) := ⟨h.1⟩
  have : IsCofibrant (((BifibrantObject.ι ⋙ Functor.const SimplexCategoryᵒᵖ).obj Y).obj n) :=
    (inferInstance : IsCofibrant Y.obj)
  exact isCofibrant_of_cofibration (((simpCoaug ffd₂).app Y).app n)

end Simplicial

end StableAdams.GammaSpaceHomotopyTheory.StrictSequentialSpectrumModel.SpecialResolution
