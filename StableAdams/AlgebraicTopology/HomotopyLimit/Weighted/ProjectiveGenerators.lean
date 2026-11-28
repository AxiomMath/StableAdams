module

public import Mathlib.CategoryTheory.Adjunction.Evaluation
public import Mathlib.AlgebraicTopology.SimplicialSet.AnodyneExtensions.Basic
public import Mathlib.CategoryTheory.Limits.FunctorCategory.Shapes.Products
public import Mathlib.CategoryTheory.Presentable.Finite
public import Mathlib.Combinatorics.Quiver.ReflQuiver
public import StableAdams.Topology.Homotopy.WeakHomotopyEquivalence.Basic
import Mathlib.AlgebraicTopology.SimplicialSet.Presentable
import Mathlib.CategoryTheory.Limits.FunctorCategory.Finite
import Mathlib.CategoryTheory.Presentable.Type
import Mathlib.Tactic.Lemma
import StableAdams.AlgebraicTopology.ModelCategory.KanQuillen.Anodyne
import StableAdams.AlgebraicTopology.ModelCategory.KanQuillen.ModelStructure
import StableAdams.Topology.Homotopy.WeakHomotopyEquivalence.TwoOutOfThree
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Projective lifting theory for diagrams of simplicial sets

For `J : Type u₁` with `Category.{v₁} J`, diagrams `J ⥤ SSet.{max u₁ v₁ w}` carry the projective
generating classes

* `Iproj`: the maps `Fr_j(∂Δ[n] ⟶ Δ[n])`,
* `Jproj`: the maps `Fr_j(Λ[n+1, k] ⟶ Δ[n+1])`,

where `Fr_j ⊣ ev_j` is the free diagram on `j` (`evaluationLeftAdjoint`). Then

* `rlp_Iproj_iff`, `rlp_Jproj_iff`: their right lifting classes are the objectwise trivial
  fibrations and the objectwise Kan fibrations;
* both classes permit the small object argument (`hasSmallObjectArgument_Iproj`, `_Jproj`), so
  there are functorial factorizations;
* `anodyne_app_of_llp_rlp_Jproj`: a map in `Jproj.rlp.llp` is objectwise anodyne
  (via the cofree right adjoint of evaluation);
* `llp_rlp_Jproj_of_weq` (the projective lifting axiom): a projective cofibration
  (`Iproj.rlp.llp`) which is objectwise a weak equivalence lies in `Jproj.rlp.llp`. This uses the
  Kan–Quillen key fact.
-/

noncomputable section

universe w v₁ u₁

open CategoryTheory Limits MorphismProperty HomotopicalAlgebra SmallObject Simplicial SSet
  StableAdams.GammaSpaceHomotopyTheory

open SSet.modelCategoryQuillen

namespace StableAdams.EtaleHomotopyType

namespace HoLim

namespace Proj

variable (J : Type u₁) [Category.{v₁} J]

/-- The free diagram functor at `j`. -/
abbrev Fr (j : J) : SSet.{max u₁ v₁ w} ⥤ (J ⥤ SSet.{max u₁ v₁ w}) := evaluationLeftAdjoint _ j

/-- `Fr_j ⊣ ev_j`. -/
abbrev frAdj (j : J) : Fr.{w} J j ⊣ (evaluation J SSet.{max u₁ v₁ w}).obj j :=
  evaluationAdjunctionRight _ j

/-- The projective generating cofibrations. -/
def Iproj : MorphismProperty (J ⥤ SSet.{max u₁ v₁ w}) :=
  .ofHoms (fun (x : J × ℕ) => (Fr.{w} J x.1).map (∂Δ[x.2] : (Δ[x.2] : SSet).Subcomplex).ι)

/-- The projective generating trivial cofibrations. -/
def Jproj : MorphismProperty (J ⥤ SSet.{max u₁ v₁ w}) :=
  .ofHoms (fun (x : J × (Σ n : ℕ, Fin (n + 2))) =>
    (Fr.{w} J x.1).map (Λ[x.2.1 + 1, x.2.2] : (Δ[x.2.1 + 1] : SSet).Subcomplex).ι)

variable {J}

lemma rlp_Iproj_iff {E B : J ⥤ SSet.{max u₁ v₁ w}} (p : E ⟶ B) :
    (Iproj.{w} J).rlp p ↔ ∀ j, I.rlp (p.app j) := by
  constructor
  · intro hp j _ _ _ hi
    obtain ⟨n⟩ := hi
    exact ((frAdj.{w} J j).hasLiftingProperty_iff _ p).1 (hp _ ⟨(j, n)⟩)
  · intro hp _ _ _ hi
    obtain ⟨⟨j, n⟩⟩ := hi
    exact ((frAdj.{w} J j).hasLiftingProperty_iff _ p).2 (hp j _ (boundary_ι_mem_I n))

lemma rlp_Jproj_iff {E B : J ⥤ SSet.{max u₁ v₁ w}} (p : E ⟶ B) :
    (Jproj.{w} J).rlp p ↔ ∀ j, SSet.modelCategoryQuillen.J.rlp (p.app j) := by
  constructor
  · intro hp j _ _ _ hi
    simp only [SSet.modelCategoryQuillen.J, MorphismProperty.iSup_iff] at hi
    obtain ⟨n, ⟨k⟩⟩ := hi
    exact ((frAdj.{w} J j).hasLiftingProperty_iff _ p).1
      (hp _ (MorphismProperty.ofHoms.mk (j, (⟨n, k⟩ : Σ n : ℕ, Fin (n + 2))) : Jproj.{w} J _))
  · intro hp _ _ _ hi
    obtain ⟨⟨j, ⟨n, k⟩⟩⟩ := hi
    exact ((frAdj.{w} J j).hasLiftingProperty_iff _ p).2 (hp j _ (horn_ι_mem_J (n + 1) k))

/-! ### The small object argument -/

attribute [local instance] Cardinal.fact_isRegular_aleph0 Cardinal.orderBotAleph0OrdToType

instance isSmall_Iproj : MorphismProperty.IsSmall.{max u₁ v₁ w} (Iproj.{w} J) := isSmall_ofHoms ..

instance isSmall_Jproj : MorphismProperty.IsSmall.{max u₁ v₁ w} (Jproj.{w} J) := isSmall_ofHoms ..

lemma isFinitelyPresentable_Fr (j : J) (K : SSet.{max u₁ v₁ w}) [IsFinitelyPresentable.{max u₁ v₁ w} K] :
    IsFinitelyPresentable.{max u₁ v₁ w} ((Fr.{w} J j).obj K) :=
  (frAdj.{w} J j).isCardinalPresentable_leftAdjoint_obj _ K

instance isCardinalForSmallObjectArgument_Iproj :
    IsCardinalForSmallObjectArgument (Iproj.{w} J) Cardinal.aleph0.{max u₁ v₁ w} where
  preservesColimit {A B X Y} i hi f hf := by
    have : IsFinitelyPresentable.{max u₁ v₁ w} A := by
      obtain ⟨⟨j, n⟩⟩ := hi
      exact isFinitelyPresentable_Fr j _
    infer_instance

instance isCardinalForSmallObjectArgument_Jproj :
    IsCardinalForSmallObjectArgument (Jproj.{w} J) Cardinal.aleph0.{max u₁ v₁ w} where
  preservesColimit {A B X Y} i hi f hf := by
    have : IsFinitelyPresentable.{max u₁ v₁ w} A := by
      obtain ⟨⟨j, ⟨n, k⟩⟩⟩ := hi
      exact isFinitelyPresentable_Fr j _
    infer_instance

instance hasSmallObjectArgument_Iproj : HasSmallObjectArgument.{max u₁ v₁ w} (Iproj.{w} J) :=
  ⟨.aleph0, inferInstance, inferInstance, inferInstance⟩

instance hasSmallObjectArgument_Jproj : HasSmallObjectArgument.{max u₁ v₁ w} (Jproj.{w} J) :=
  ⟨.aleph0, inferInstance, inferInstance, inferInstance⟩

/-! ### Objectwise properties of the left lifting classes -/

lemma rlp_J_cofree (k : J) {X Y : SSet.{max u₁ v₁ w}} (q : X ⟶ Y)
    (hq : SSet.modelCategoryQuillen.J.rlp q) :
    (Jproj.{w} J).rlp ((evaluationRightAdjoint SSet.{max u₁ v₁ w} k).map q) := by
  rw [rlp_Jproj_iff]
  intro t
  have e : ((evaluationRightAdjoint SSet.{max u₁ v₁ w} k).map q).app t =
      Limits.Pi.map (fun (_ : t ⟶ k) => q) := by
    apply Limits.Pi.hom_ext
    intro g
    simp [evaluationRightAdjoint]
  rw [e]
  exact MorphismProperty.limMap (W := SSet.modelCategoryQuillen.J.rlp) _ (fun _ => hq)

/-- **Maps in `Jproj.rlp.llp` are objectwise anodyne.** -/
lemma anodyne_app_of_llp_rlp_Jproj {A B : J ⥤ SSet.{max u₁ v₁ w}} (i : A ⟶ B)
    (hi : (Jproj.{w} J).rlp.llp i) (k : J) : anodyneExtensions (i.app k) := by
  intro X Y q hq
  rw [fibrations_eq] at hq
  exact ((evaluationAdjunctionLeft SSet.{max u₁ v₁ w} k).hasLiftingProperty_iff i q).2
    (hi _ (rlp_J_cofree k q hq))

/-! ### The projective lifting axiom -/

/-- **A projective cofibration which is objectwise a weak equivalence lifts against all objectwise
Kan fibrations.** -/
theorem llp_rlp_Jproj_of_weq {A B : J ⥤ SSet.{max u₁ v₁ w}} (i : A ⟶ B)
    (hi : (Iproj.{w} J).rlp.llp i) (hw : ∀ k, SSetW.IsWeakEquivalence (i.app k)) :
    (Jproj.{w} J).rlp.llp i := by
  let F := (functorialFactorizationData (Jproj.{w} J).rlp.llp (Jproj.{w} J).rlp).factorizationData i
  have hjw : ∀ k, SSetW.IsWeakEquivalence (F.i.app k) := fun k =>
    StableAdams.GammaSpaceHomotopyTheory.KanQuillen.anodyneExtensions_le_weakEquivalences _
      (anodyne_app_of_llp_rlp_Jproj _ F.hi k)
  have hpw : ∀ k, SSetW.IsWeakEquivalence (F.p.app k) := fun k =>
    SSetW.IsWeakEquivalence.of_comp_right (hjw k) (by rw [← NatTrans.comp_app, F.fac]; exact hw k)
  have hpI : (Iproj.{w} J).rlp F.p := by
    rw [rlp_Iproj_iff]
    intro k
    exact StableAdams.GammaSpaceHomotopyTheory.KanQuillen.keyFacts.trivialFibration_of_fibration _
      ((rlp_Jproj_iff F.p).1 F.hp k) (hpw k)
  have : HasLiftingProperty i F.p := hi _ hpI
  exact MorphismProperty.of_retract (RetractArrow.ofLeftLiftingProperty F.fac) F.hi

end Proj

end HoLim

end StableAdams.EtaleHomotopyType
