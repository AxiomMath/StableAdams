module

public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.PullbackObjObj
public import Mathlib.AlgebraicTopology.ModelCategory.Basic
public import Mathlib.AlgebraicTopology.ModelCategory.IsCofibrant
public import Mathlib.AlgebraicTopology.SimplicialSet.CategoryWithFibrations
public import Mathlib.CategoryTheory.Sites.LocalSite
public import Mathlib.Combinatorics.Quiver.ReflQuiver
public import StableAdams.Topology.Homotopy.WeakHomotopyEquivalence.Basic
import Mathlib.AlgebraicTopology.ModelCategory.BrownLemma
import Mathlib.Tactic.Lemma
import StableAdams.AlgebraicTopology.ModelCategory.KanQuillen.TrivialFibration
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Weak invariance of simplicial mapping complexes in a simplicial model category

Support for gamma-spaces record, generic (`simplicial-model-mapping-weak-invariance` and its proof).

Setting: a model category `C` (Mathlib's `HomotopicalAlgebra.ModelCategory`) and a bifunctor
`Map : Cᵒᵖ ⥤ C ⥤ SSet` such that
* `Map(-, X)` sends the initial object to a terminal simplicial set and `Map(A, -)` preserves the terminal
  object (both hold when `Map` is the right adjoint of a parametrized adjunction whose tensor with the
  initial object is initial, see `MapInv.preservesTerminal_flip_of_adj₂`);
* SM7: for a cofibration `i` and a fibration `p`, every pullback-corner map of `Map` is a Kan fibration
  (`J.rlp`), and a trivial Kan fibration (`I.rlp`) if `i` or `p` is a weak equivalence.

Then `Map(A, B)` is Kan for `A` cofibrant and `B` fibrant; trivial fibrations (resp. trivial cofibrations) in
the covariant (resp. contravariant) variable give actual trivial Kan fibrations; weak equivalences between
fibrant targets (resp. cofibrant sources) give Kan–Quillen weak equivalences (`SSetW.IsWeakEquivalence`).
-/

open CategoryTheory Limits Opposite MorphismProperty HomotopicalAlgebra SSet.modelCategoryQuillen

namespace StableAdams.SectionedFibrationClassification

namespace MapInv

universe w v u

section Generic

variable {C : Type u} [Category.{v} C] [ModelCategory C] (Map : Cᵒᵖ ⥤ C ⥤ SSet.{w})

/-- The SM7 hypothesis for `Map`, in exactly the form proved for the projective and slice models. -/
def SM7 : Prop :=
  ∀ {A A' X Y : C} (i : A ⟶ A') [Cofibration i] (p : X ⟶ Y) [Fibration p] (sq : Map.PullbackObjObj i p),
    J.rlp sq.π ∧ (WeakEquivalence i → I.rlp sq.π) ∧ (WeakEquivalence p → I.rlp sq.π)

variable {Map}

section

variable (sm7 : SM7 Map)
include sm7

/-- **Trivial fibrations, covariantly.** For `A` cofibrant and `p` a trivial fibration, `Map(A, p)` is a
trivial Kan fibration. -/
theorem rlpI_map_of_trivialFibration [∀ X : C, PreservesLimitsOfShape (Discrete PEmpty.{1}) (Map.flip.obj X)]
    (A : C) [IsCofibrant A] {X Y : C} (p : X ⟶ Y) [Fibration p]
    [WeakEquivalence p] : I.rlp ((Map.obj (op A)).map p) :=
  (sm7 (initial.to A) p (Functor.PullbackObjObj.ofIsInitial Map (initial.to A) p initialIsInitial)).2.2 ‹_›

/-- **Trivial cofibrations, contravariantly.** For `B` fibrant and `i` a trivial cofibration, `Map(i, B)` is a
trivial Kan fibration. -/
theorem rlpI_map_of_trivialCofibration [∀ A : Cᵒᵖ, PreservesLimitsOfShape (Discrete PEmpty.{1}) (Map.obj A)]
    (B : C) [IsFibrant B] {A A' : C} (i : A ⟶ A') [Cofibration i]
    [WeakEquivalence i] : I.rlp ((Map.map i.op).app B) :=
  (sm7 i (terminal.from B) (Functor.PullbackObjObj.ofIsTerminal Map i (terminal.from B)
    terminalIsTerminal)).2.1 ‹_›

/-- Restriction along a cofibration into a fibrant target is a Kan fibration. -/
theorem rlpJ_map_of_cofibration [∀ A : Cᵒᵖ, PreservesLimitsOfShape (Discrete PEmpty.{1}) (Map.obj A)]
    (B : C) [IsFibrant B] {A A' : C} (i : A ⟶ A') [Cofibration i] :
    J.rlp ((Map.map i.op).app B) :=
  (sm7 i (terminal.from B) (Functor.PullbackObjObj.ofIsTerminal Map i (terminal.from B)
    terminalIsTerminal)).1

/-- **Kan mapping complexes.** For `A` cofibrant and `B` fibrant, `Map(A, B)` is a Kan complex. -/
theorem rlpJ_terminal [∀ X : C, PreservesLimitsOfShape (Discrete PEmpty.{1}) (Map.flip.obj X)]
    [∀ A : Cᵒᵖ, PreservesLimitsOfShape (Discrete PEmpty.{1}) (Map.obj A)] (A B : C) [IsCofibrant A] [IsFibrant B] :
    J.rlp (terminal.from ((Map.obj (op A)).obj B)) := by
  have h₀ : IsTerminal ((Map.obj (op (⊥_ C))).obj B) :=
    IsTerminal.isTerminalObj (Map.flip.obj B) _ initialIsInitial.op
  have h := rlpJ_map_of_cofibration sm7 B (initial.to A)
  have e : terminal.from ((Map.obj (op A)).obj B) =
      (Map.map (initial.to A).op).app B ≫ (h₀.uniqueUpToIso terminalIsTerminal).hom :=
    terminal.hom_ext _ _
  rw [e]
  exact J.rlp.comp_mem _ _ h (J.rlp_of_isIso _)

/-- **Covariant weak invariance.** For `A` cofibrant and a weak equivalence `f` between fibrant objects,
`Map(A, f)` is a weak equivalence. -/
theorem isWeakEquivalence_map_right
    [∀ X : C, PreservesLimitsOfShape (Discrete PEmpty.{1}) (Map.flip.obj X)] (A : C) [IsCofibrant A] {X Y : C} [IsFibrant X] [IsFibrant Y]
    (f : X ⟶ Y) [WeakEquivalence f] : StableAdams.GammaSpaceHomotopyTheory.SSetW.IsWeakEquivalence ((Map.obj (op A)).map f) := by
  obtain ⟨h⟩ := (inferInstance : Nonempty (FibrantBrownFactorization f))
  have hr := StableAdams.GammaSpaceHomotopyTheory.KanQuillen.rlp_I_le_weakEquivalences _ (rlpI_map_of_trivialFibration sm7 A h.r)
  have hp := StableAdams.GammaSpaceHomotopyTheory.KanQuillen.rlp_I_le_weakEquivalences _ (rlpI_map_of_trivialFibration sm7 A h.p)
  have hi : StableAdams.GammaSpaceHomotopyTheory.SSetW.IsWeakEquivalence ((Map.obj (op A)).map h.i) := by
    refine StableAdams.GammaSpaceHomotopyTheory.SSetW.IsWeakEquivalence.of_comp_left hr ?_
    rw [← Functor.map_comp, h.i_r, CategoryTheory.Functor.map_id]
    exact StableAdams.GammaSpaceHomotopyTheory.SSetW.isWeakEquivalence_id _
  rw [← h.fac, Functor.map_comp]
  exact hi.comp hp

/-- **Contravariant weak invariance.** For `B` fibrant and a weak equivalence `f` between cofibrant objects,
`Map(f, B)` is a weak equivalence. -/
theorem isWeakEquivalence_map_left
    [∀ A : Cᵒᵖ, PreservesLimitsOfShape (Discrete PEmpty.{1}) (Map.obj A)] (B : C) [IsFibrant B] {X Y : C} [IsCofibrant X] [IsCofibrant Y]
    (f : X ⟶ Y) [WeakEquivalence f] : StableAdams.GammaSpaceHomotopyTheory.SSetW.IsWeakEquivalence ((Map.map f.op).app B) := by
  obtain ⟨h⟩ := (inferInstance : Nonempty (CofibrantBrownFactorization f))
  have hi := StableAdams.GammaSpaceHomotopyTheory.KanQuillen.rlp_I_le_weakEquivalences _ (rlpI_map_of_trivialCofibration sm7 B h.i)
  have hs := StableAdams.GammaSpaceHomotopyTheory.KanQuillen.rlp_I_le_weakEquivalences _ (rlpI_map_of_trivialCofibration sm7 B h.s)
  have hp : StableAdams.GammaSpaceHomotopyTheory.SSetW.IsWeakEquivalence ((Map.map h.p.op).app B) := by
    refine StableAdams.GammaSpaceHomotopyTheory.SSetW.IsWeakEquivalence.of_comp_left hs ?_
    rw [← NatTrans.comp_app, ← Functor.map_comp, ← op_comp, h.s_p, op_id, CategoryTheory.Functor.map_id]
    exact StableAdams.GammaSpaceHomotopyTheory.SSetW.isWeakEquivalence_id _
  rw [← h.fac, op_comp, Functor.map_comp, NatTrans.comp_app]
  exact hp.comp hi

end

/-! ### The terminal-object hypotheses from a parametrized adjunction -/

end Generic

section Adj

variable {C : Type u} [Category.{v} C] {Map : Cᵒᵖ ⥤ C ⥤ SSet.{w}} {tens : C ⥤ SSet.{w} ⥤ C}

/-- If `tens ⊣₂ Map`, every `Map(A, -)` preserves the terminal object. -/
lemma preservesTerminal_obj_of_adj₂ (adj : tens ⊣₂ Map) (A : Cᵒᵖ) : PreservesLimitsOfShape (Discrete PEmpty.{1}) (Map.obj A) := by
  have := (adj.adj A.unop).rightAdjoint_preservesLimits
  exact inferInstance

/-- If `tens ⊣₂ Map` and the tensor of an initial object with any simplicial set is initial, every
`Map(-, X)` sends the initial object to a terminal object. -/
lemma preservesTerminal_flip_of_adj₂ [HasInitial C] (adj : tens ⊣₂ Map) (h : ∀ (I : C) (_ : IsInitial I) (K : SSet.{w}), IsInitial ((tens.obj I).obj K))
    (X : C) : PreservesLimitsOfShape (Discrete PEmpty.{1}) (Map.flip.obj X) := by
  have hT : IsTerminal ((Map.flip.obj X).obj (op (⊥_ C))) := by
    refine IsTerminal.ofUniqueHom (fun K => adj.homEquiv ((h _ initialIsInitial K).to X)) (fun K g => ?_)
    exact adj.homEquiv.symm.injective ((h _ initialIsInitial K).hom_ext _ _)
  have : PreservesLimit (Functor.empty.{0} Cᵒᵖ) (Map.flip.obj X) :=
    preservesLimit_of_preserves_limit_cone initialIsInitial.op ((isLimitMapConeEmptyConeEquiv _ _).symm hT)
  exact preservesLimitsOfShape_pempty_of_preservesTerminal _

end Adj

end MapInv

end StableAdams.SectionedFibrationClassification
