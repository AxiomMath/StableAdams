module

public import Mathlib.CategoryTheory.Sites.LocalSite
public import Mathlib.Combinatorics.Quiver.ReflQuiver
public import StableAdams.AlgebraicTopology.ModelCategory.Simplicial.Basic
import Mathlib.Tactic.Lemma
import StableAdams.AlgebraicTopology.ModelCategory.KanQuillen.ModelStructure
import StableAdams.AlgebraicTopology.ModelCategory.Simplicial.MappingSpaceInvariance
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Tensor and cotensor adjunctions of the simplicial model convention

For `D : SimplicialModelFunctionComplex.SimplicialModelData M`:

* `tensorAdj D A : A ⊗ - ⊣ Map(A, -)` and `cotensorAdj D B : Map(-, B)ᵒᵖ ⊣ B^(-)` (with
  `B^(-) : SSetᵒᵖ ⥤ M`), built from the stipulated natural bijections;
* `cotensorAdj_hasLiftingProperty_iff`: `i : A ⟶ A'` lifts against `B^u` iff `u : K ⟶ K'` lifts
  against `Map(i, B)`;
* `trivialFibration_cotensor_map`: for fibrant `B`, `B^(-)` sends monomorphic weak equivalences to
  trivial fibrations.

The proof is the adjoint transposition of lifting problems against `Map(i, B)`, which is a Kan
fibration by SM7.
-/

open CategoryTheory Limits HomotopicalAlgebra MonoidalCategory Opposite Simplicial
  SimplicialCategory MorphismProperty

universe v u

namespace StableAdams.GammaSpaceHomotopyTheory.PuncturedCellRetraction

open SimplicialModelFunctionComplex

variable {M : Type u} [Category.{v} M] [ModelCategory M] [SimplicialCategory M]

namespace SimplicialModelData

/-- The tensor adjunction `A ⊗ - ⊣ Map(A, -)`. -/
noncomputable def tensorAdj (D : SimplicialModelData M) (A : M) :
    D.tensor.obj A ⊣ (sHomFunctor M).obj (op A) :=
  Adjunction.mkOfHomEquiv
    { homEquiv := fun K B => D.tensorEquiv A B K
      homEquiv_naturality_left_symm := fun {K' K B} k g => by
        have := D.tensorEquiv_naturality_K A B k ((D.tensorEquiv A B K).symm g)
        erw [Equiv.apply_symm_apply] at this
        exact (D.tensorEquiv A B K').symm_apply_eq.2 this.symm
      homEquiv_naturality_right := fun {K B B'} f g => D.tensorEquiv_naturality_B A K g f }

/-- The cotensor functor `B^(-) : SSetᵒᵖ ⥤ M`. -/
noncomputable def cotensorFunctor (D : SimplicialModelData M) (B : M) : SSet.{v}ᵒᵖ ⥤ M :=
  D.cotensor ⋙ (evaluation M M).obj B

/-- The functor `A ↦ Map(A, B)ᵒᵖ`. -/
noncomputable def mapOpFunctor (B : M) : M ⥤ SSet.{v}ᵒᵖ where
  obj A := op (sHom A B)
  map a := (((sHomFunctor M).map a.op).app B).op
  map_id A := by
    rw [op_id, CategoryTheory.Functor.map_id, NatTrans.id_app, op_id]; rfl
  map_comp a b := by
    rw [op_comp, CategoryTheory.Functor.map_comp, NatTrans.comp_app, op_comp]; rfl

/-- The cotensor adjunction `Map(-, B)ᵒᵖ ⊣ B^(-)`. -/
noncomputable def cotensorAdj (D : SimplicialModelData M) (B : M) :
    mapOpFunctor B ⊣ cotensorFunctor D B :=
  Adjunction.mkOfHomEquiv
    { homEquiv := fun A K => (opEquiv _ _).trans (D.cotensorEquiv A B K.unop).symm
      homEquiv_naturality_left_symm := fun {A' A K} a g => by
        apply Quiver.Hom.unop_inj
        change D.cotensorEquiv A' B K.unop (a ≫ g) =
          D.cotensorEquiv A B K.unop g ≫ ((sHomFunctor M).map a.op).app B
        exact D.cotensorEquiv_naturality_A B K.unop a g
      homEquiv_naturality_right := fun {A K K'} f g => by
        change (D.cotensorEquiv A B K'.unop).symm (g.unop ≫ f.unop) =
          (D.cotensorEquiv A B K.unop).symm f.unop ≫ (D.cotensor.map g.unop.op).app B
        have := D.cotensorEquiv_naturality_K A B g.unop ((D.cotensorEquiv A B K.unop).symm f.unop)
        erw [Equiv.apply_symm_apply] at this
        exact (D.cotensorEquiv A B K'.unop).symm_apply_eq.2 this.symm }

lemma cotensorAdj_hasLiftingProperty_iff (D : SimplicialModelData M) (B : M) {A A' : M}
    (i : A ⟶ A') {K K' : SSet.{v}} (u : K ⟶ K') :
    HasLiftingProperty i ((D.cotensor.map u.op).app B) ↔
      HasLiftingProperty u (((sHomFunctor M).map i.op).app B) := by
  have h := (cotensorAdj D B).hasLiftingProperty_iff i (u.op)
  change HasLiftingProperty (((sHomFunctor M).map i.op).app B).op u.op ↔
    HasLiftingProperty i ((D.cotensor.map u.op).app B) at h
  rw [← h]
  constructor
  · intro hl
    exact HasLiftingProperty.iff_op.2 hl
  · intro hl
    exact HasLiftingProperty.iff_op.1 hl

section Lifting

attribute [local instance] KanQuillen.modelCategory

lemma hasLiftingProperty_mono_rlp_I {K L X Y : SSet.{v}} (u : K ⟶ L) [Mono u] (q : X ⟶ Y)
    (hq : SSet.modelCategoryQuillen.I.rlp q) : HasLiftingProperty u q := by
  rw [← SSet.rlp_monomorphisms] at hq
  exact hq _ (monomorphisms.infer_property u)

lemma hasLiftingProperty_trivCof_kan {K L X Y : SSet.{v}} (u : K ⟶ L) [Mono u]
    (hu : SSetW.IsWeakEquivalence u) (q : X ⟶ Y) (hq : IsKanFibration q) :
    HasLiftingProperty u q := by
  have : Cofibration u := (SSet.modelCategoryQuillen.cofibration_iff u).2 inferInstance
  have : WeakEquivalence u := (KanQuillen.weakEquivalence_iff u).2 hu
  have : Fibration q := (SSet.modelCategoryQuillen.fibration_iff q).2 hq
  exact KanQuillen.hasLiftingProperty_of_trivialCofibration KanQuillen.keyFacts u q

/-- For fibrant `B`, `B^(-)` sends monomorphic weak equivalences to trivial fibrations. -/
theorem trivialFibration_cotensor_map (D : SimplicialModelData M) (B : M) [IsFibrant B]
    {K L : SSet.{v}} (u : K ⟶ L) [Mono u] (hu : SSetW.IsWeakEquivalence u) :
    trivialFibrations M ((D.cotensor.map u.op).app B) := by
  rw [← cofibrations_rlp]
  intro A A' i hi
  have : Cofibration i := (HomotopicalAlgebra.cofibration_iff i).2 hi
  rw [cotensorAdj_hasLiftingProperty_iff]
  exact hasLiftingProperty_trivCof_kan u hu _ (sm7_terminal D B i).1

end Lifting

end SimplicialModelData

end StableAdams.GammaSpaceHomotopyTheory.PuncturedCellRetraction
