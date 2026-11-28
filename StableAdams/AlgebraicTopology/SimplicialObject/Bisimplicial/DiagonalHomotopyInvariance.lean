module

public import StableAdams.AlgebraicTopology.SimplicialObject.Bisimplicial.DiagonalRightAdjointFibrant
import Mathlib.AlgebraicTopology.ModelCategory.BrownLemma
import Mathlib.Tactic.Lemma
import StableAdams.AlgebraicTopology.SimplicialObject.Bisimplicial.ReedyCofibrant
import StableAdams.AlgebraicTopology.ModelCategory.Reedy.FunctorialFactorization.SimplicialSet
import StableAdams.AlgebraicTopology.ModelCategory.KanQuillen.Anodyne
import StableAdams.Topology.Homotopy.WeakHomotopyEquivalence.TwoOutOfThree
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Homotopy invariance of the diagonal

`diag_weakEquivalence_of_levelwise`: a map of
bisimplicial sets which is a weak equivalence in each outer degree has a diagonal which is a weak
equivalence; `diag_weakEquivalence_of_levelwise_inner` is the version for the inner degree.

Proof: the diagonal of a Reedy trivial cofibration has the left lifting property against every
Kan fibration `p` (adjunction `diag ⊣ D` and Reedy fibrancy of `D p`), so is anodyne and hence a
weak equivalence; every bisimplicial set is Reedy cofibrant, and Ken Brown's factorization
reduces a levelwise weak equivalence to Reedy trivial cofibrations and a retraction of one.
-/

open CategoryTheory Limits Opposite Simplicial MorphismProperty HomotopicalAlgebra

universe u

namespace StableAdams.GammaSpaceHomotopyTheory

namespace Diagonal

open ReedyFunctorialFactorization Reedy SimplexReedy SSet Bisimplicial

attribute [local instance] KanQuillen.modelCategory reedySSetModelCategory

/-- **The diagonal of a Reedy trivial cofibration is an anodyne extension.** -/
theorem anodyne_diag_of_reedyTrivialCofibration {A B : BisSet.{u}} (i : toReedy A ⟶ toReedy B)
    [Cofibration i] [WeakEquivalence i] : anodyneExtensions (diag.map i) := by
  intro E Y p hp
  have : Fibration p := by
    rw [HomotopicalAlgebra.fibration_iff]; exact hp
  have := fibration_DReedy p
  exact (Bisimplicial.adjunction.hasLiftingProperty_iff i p).2 (inferInstanceAs
    (HasLiftingProperty i (DReedy p)))

lemma isWeakEquivalence_diag_of_reedyTrivialCofibration {A B : BisSet.{u}}
    (i : toReedy A ⟶ toReedy B) [Cofibration i] [WeakEquivalence i] :
    SSetW.IsWeakEquivalence (diag.map i) :=
  KanQuillen.anodyneExtensions_le_weakEquivalences _ (anodyne_diag_of_reedyTrivialCofibration i)

/-- The diagonal, on Reedy diagrams. -/
abbrev diagR : ReedyDiagram reedyOp SSet.{u} ⥤ SSet.{u} := diag

/-- **Invariance of the diagonal**: a map of bisimplicial sets which is a weak equivalence in
every outer degree induces a weak equivalence of diagonals. -/
theorem diag_weakEquivalence_of_levelwise {A B : BisSet.{u}} (f : A ⟶ B)
    (hf : ∀ m, SSetW.IsWeakEquivalence (f.app m)) : SSetW.IsWeakEquivalence (diag.map f) := by
  let f' : toReedy A ⟶ toReedy B := f
  have : WeakEquivalence f' := (reedySSet_weakEquivalence_iff.{0, u} f').2 hf
  have : IsCofibrant (toReedy A) := isCofibrant_toReedy A
  have : IsCofibrant (toReedy B) := isCofibrant_toReedy B
  let h : CofibrantBrownFactorization f' := Nonempty.some inferInstance
  have : Cofibration h.i := (HomotopicalAlgebra.cofibration_iff _).2 h.hi
  have hi : SSetW.IsWeakEquivalence (diagR.map h.i) :=
    isWeakEquivalence_diag_of_reedyTrivialCofibration h.i
  have hs : SSetW.IsWeakEquivalence (diagR.map h.s) :=
    isWeakEquivalence_diag_of_reedyTrivialCofibration h.s
  have hp : SSetW.IsWeakEquivalence (diagR.map h.p) := by
    refine SSetW.IsWeakEquivalence.of_comp_right hs ?_
    rw [← Functor.map_comp, h.s_p, CategoryTheory.Functor.map_id]
    exact SSetW.isWeakEquivalence_id _
  have e : diagR.map f' = diagR.map h.i ≫ diagR.map h.p := by
    rw [← Functor.map_comp, h.fac]
  change SSetW.IsWeakEquivalence (diagR.map f')
  rw [e]
  exact hi.comp hp

/-- The diagonal is unchanged by exchanging the two simplicial directions. -/
def diagFlipIso (A : BisSet.{u}) : diag.obj A.flip ≅ diag.obj A :=
  NatIso.ofComponents (fun _ => Iso.refl _) (by
    intro K L θ
    change ((A.obj K).map θ ≫ (A.map θ).app L) ≫ 𝟙 _ = 𝟙 _ ≫ ((A.map θ).app K ≫ (A.obj L).map θ)
    rw [Category.comp_id, Category.id_comp]
    exact (A.map θ).naturality θ)

/-- **Invariance of the diagonal, inner version**: a map of bisimplicial sets which is a weak
equivalence in every inner degree induces a weak equivalence of diagonals. -/
theorem diag_weakEquivalence_of_levelwise_inner {A B : BisSet.{u}} (f : A ⟶ B)
    (hf : ∀ n, SSetW.IsWeakEquivalence (((flipFunctor _ _ _).map f).app n)) :
    SSetW.IsWeakEquivalence (diag.map f) := by
  have h := diag_weakEquivalence_of_levelwise ((flipFunctor _ _ _).map f) hf
  have e : diag.map f = (diagFlipIso A).inv ≫ diag.map ((flipFunctor _ _ _).map f) ≫
      (diagFlipIso B).hom := by
    ext K x
    rfl
  rw [e]
  exact (SSetW.isWeakEquivalence_of_isIso _).comp (h.comp (SSetW.isWeakEquivalence_of_isIso _))

/-! ### Trisimplicial iteration -/

/-- Trisimplicial sets, as simplicial objects in bisimplicial sets. -/
abbrev TrisSet := SimplexCategoryᵒᵖ ⥤ BisSet.{u}

/-- The iterated diagonal `T ↦ diag (m ↦ diag (T m))` of a trisimplicial set. -/
noncomputable abbrev diag₃ : TrisSet.{u} ⥤ SSet.{u} :=
  (Functor.whiskeringRight _ _ _).obj diag ⋙ diag

/-- **Iterated invariance**: a map of trisimplicial sets which is levelwise (in the outermost
index) a diagonal weak equivalence induces a weak equivalence of iterated diagonals. -/
theorem diag₃_weakEquivalence_of_diag {T T' : TrisSet.{u}} (f : T ⟶ T')
    (hf : ∀ m, SSetW.IsWeakEquivalence (diag.map (f.app m))) :
    SSetW.IsWeakEquivalence (diag₃.map f) :=
  diag_weakEquivalence_of_levelwise (Functor.whiskerRight f diag) hf

end Diagonal

end StableAdams.GammaSpaceHomotopyTheory
