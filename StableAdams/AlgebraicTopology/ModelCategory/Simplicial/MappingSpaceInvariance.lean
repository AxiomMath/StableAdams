module

public import StableAdams.AlgebraicTopology.ModelCategory.Simplicial.Basic
public import Mathlib.AlgebraicTopology.SimplicialSet.KanComplex
public import Mathlib.CategoryTheory.Sites.LocalSite
public import Mathlib.Combinatorics.Quiver.ReflQuiver
import Mathlib.AlgebraicTopology.ModelCategory.BrownLemma
import Mathlib.Tactic.Lemma
import StableAdams.AlgebraicTopology.ModelCategory.KanQuillen.ModelStructure
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Weak invariance of function complexes in a simplicial model category

For a model
category `M` with the simplicial model data `D : SimplicialModelFunctionComplex.SimplicialModelData M`:

* `kanComplex_sHom`: `Map(A, B)` is a Kan complex if `A` is cofibrant and `B` fibrant;
* `sm7_initial` / `sm7_terminal`: a fibration `p` (with `A` cofibrant), resp. a cofibration `i`
  (with `B` fibrant), induces a Kan fibration `Map(A, p)`, resp. `Map(i, B)`, which is a weak
  equivalence if `p`, resp. `i`, is;
* `isWeakEquivalence_sHom_map`: a weak map between fibrant targets induces a weak equivalence
  `Map(A, B) ⟶ Map(A, B')` for every cofibrant `A`;
* `isWeakEquivalence_sHom_comap`: a weak map between cofibrant sources induces a weak
  equivalence `Map(A', B) ⟶ Map(A, B)` for every fibrant `B`.

Only SM7 and Ken Brown factorizations are used (no properness, no enriched replacement).
-/

open CategoryTheory Limits HomotopicalAlgebra MonoidalCategory Opposite Simplicial
  SimplicialCategory MorphismProperty

universe v u

namespace StableAdams.GammaSpaceHomotopyTheory.PuncturedCellRetraction

open SimplicialModelFunctionComplex

/-- A simplicial set all of whose levels are singletons is terminal. -/
noncomputable def isTerminalOfUnique (X : SSet.{v}) (h : ∀ n : ℕ, Unique (X _⦋n⦌)) :
    IsTerminal X := by
  have h' : ∀ n : SimplexCategoryᵒᵖ, Unique (X.obj n) := fun n => by
    induction n using Opposite.rec with | op n => ?_
    induction n using SimplexCategory.rec with | _ n => exact h n
  exact IsTerminal.ofUniqueHom
    (fun Y => { app := fun n => TypeCat.ofHom fun _ => (h' n).default
                naturality := fun _ _ _ => by
                  ext; exact @Subsingleton.elim _ (@Unique.instSubsingleton _ (h' _)) _ _ })
    (fun Y m => by ext n y; exact (h' n).2 _)

/-- Kan fibrations are closed under composition with isomorphisms on the right. -/
lemma isKanFibration_comp_iso {X Y Z : SSet.{v}} (f : X ⟶ Y) (e : Y ⟶ Z) [IsIso e]
    (hf : IsKanFibration f) : IsKanFibration (f ≫ e) := by
  unfold IsKanFibration at *
  exact MorphismProperty.comp_mem _ _ _ hf (MorphismProperty.of_isIso _ e)

lemma rlp_I_of_kan_weak {X Y : SSet.{v}} (f : X ⟶ Y) (hf : IsKanFibration f)
    (hw : SSetW.IsWeakEquivalence f) : SSet.modelCategoryQuillen.I.rlp f :=
  KanQuillen.keyFacts.trivialFibration_of_fibration f hf hw

variable {M : Type u} [Category.{v} M] [ModelCategory M] [SimplicialCategory M]

namespace SimplicialModelData

/-- `Map(∅, B)` is terminal. -/
noncomputable def isTerminal_sHom_initial (D : SimplicialModelData M) (B : M) : IsTerminal (sHom (⊥_ M) B) :=
  isTerminalOfUnique _ fun n =>
    (Equiv.unique ((D.mapping_simplices' (⊥_ M) B n).symm.trans (Equiv.refl _) :
      (sHom (⊥_ M) B) _⦋n⦌ ≃ (⊥_ M ⟶ (D.cotensor.obj (op Δ[n])).obj B)))

/-- `Map(A, *)` is terminal. -/
noncomputable def isTerminal_sHom_terminal (D : SimplicialModelData M) (A : M) : IsTerminal (sHom A (⊤_ M)) :=
  isTerminalOfUnique _ fun n =>
    (Equiv.unique ((D.mapping_simplices A (⊤_ M) n).symm :
      (sHom A (⊤_ M)) _⦋n⦌ ≃ ((D.tensor.obj A).obj Δ[n] ⟶ ⊤_ M)))

/-- SM7 with the initial map `∅ ⟶ A`: for a fibration `p : B ⟶ B'` and cofibrant `A`,
`Map(A, p)` is a Kan fibration, weak if `p` is. -/
lemma sm7_initial (D : SimplicialModelData M) (A : M) [IsCofibrant A] {B B' : M} (p : B ⟶ B') [Fibration p] :
    IsKanFibration (((sHomFunctor M).obj (op A)).map p) ∧
      (WeakEquivalence p → SSetW.IsWeakEquivalence (((sHomFunctor M).obj (op A)).map p)) := by
  have : Cofibration (initial.to A) := (isCofibrant_iff A).1 inferInstance
  let sq := Functor.PullbackObjObj.ofHasPullback (sHomFunctor M) (initial.to A) p
  obtain ⟨h1, h2⟩ := D.sm7 (initial.to A) p sq
  have : IsIso (((sHomFunctor M).obj (op (⊥_ M))).map p) :=
    isIso_of_isTerminal (isTerminal_sHom_initial D B) (isTerminal_sHom_initial D B') _
  have : IsIso sq.snd := sq.isPullback.isIso_snd_of_isIso
  have e : sq.π ≫ sq.snd = ((sHomFunctor M).obj (op A)).map p := sq.π_snd
  refine ⟨e ▸ isKanFibration_comp_iso _ _ h1, fun hp => ?_⟩
  rw [← e]
  exact (h2 (Or.inr hp)).comp (SSetW.isWeakEquivalence_of_isIso _)

/-- SM7 with the terminal map `B ⟶ *`: for a cofibration `i : A ⟶ A'` and fibrant `B`,
`Map(i, B)` is a Kan fibration, weak if `i` is. -/
lemma sm7_terminal (D : SimplicialModelData M) (B : M) [IsFibrant B] {A A' : M} (i : A ⟶ A') [Cofibration i] :
    IsKanFibration (((sHomFunctor M).map i.op).app B) ∧
      (WeakEquivalence i → SSetW.IsWeakEquivalence (((sHomFunctor M).map i.op).app B)) := by
  have : Fibration (terminal.from B) := (isFibrant_iff B).1 inferInstance
  let sq := Functor.PullbackObjObj.ofHasPullback (sHomFunctor M) i (terminal.from B)
  obtain ⟨h1, h2⟩ := D.sm7 i (terminal.from B) sq
  have : IsIso (((sHomFunctor M).map i.op).app (⊤_ M)) :=
    isIso_of_isTerminal (isTerminal_sHom_terminal D A') (isTerminal_sHom_terminal D A) _
  have : IsIso sq.fst := sq.isPullback.isIso_fst_of_isIso
  have e : sq.π ≫ sq.fst = ((sHomFunctor M).map i.op).app B := sq.π_fst
  refine ⟨e ▸ isKanFibration_comp_iso _ _ h1, fun hi => ?_⟩
  rw [← e]
  exact (h2 (Or.inl hi)).comp (SSetW.isWeakEquivalence_of_isIso _)

open SSet.modelCategoryQuillen in
/-- **`Map(A, B)` is a Kan complex** for `A` cofibrant and `B` fibrant. -/
theorem kanComplex_sHom (D : SimplicialModelData M) (A B : M) [IsCofibrant A] [IsFibrant B] : SSet.KanComplex (sHom A B) := by
  have : Fibration (terminal.from B) := (isFibrant_iff B).1 inferInstance
  have h := (sm7_initial D A (terminal.from B)).1
  have hT := isTerminal_sHom_terminal D A
  rw [SSet.KanComplex, isFibrant_iff, SSet.modelCategoryQuillen.fibration_iff]
  have hiso : IsIso (terminal.from (sHom A (⊤_ M))) :=
    isIso_of_isTerminal hT terminalIsTerminal _
  have e : terminal.from (sHom A B) =
      ((sHomFunctor M).obj (op A)).map (terminal.from B) ≫ terminal.from (sHom A (⊤_ M)) :=
    terminal.hom_ext _ _
  rw [e]
  exact @isKanFibration_comp_iso _ _ _ _ _ hiso h

/-- **Covariant weak invariance**: a weak map `f : B ⟶ B'` between fibrant objects induces a
weak equivalence `Map(A, B) ⟶ Map(A, B')` for every cofibrant `A`. -/
theorem isWeakEquivalence_sHom_map (D : SimplicialModelData M) (A : M) [IsCofibrant A] {B B' : M} [IsFibrant B]
    [IsFibrant B'] (f : B ⟶ B') [WeakEquivalence f] :
    SSetW.IsWeakEquivalence (((sHomFunctor M).obj (op A)).map f) := by
  let F := FibrantBrownFactorization.mk' f
    (MorphismProperty.factorizationData (trivialCofibrations M) (fibrations M) (prod.lift f (𝟙 B)))
  have : Fibration F.p := (fibration_iff _).2 F.hp
  have : IsFibrant F.Z := isFibrant_of_fibration F.p
  have hr := (sm7_initial D A F.r).2 inferInstance
  have hp := (sm7_initial D A F.p).2 inferInstance
  have hi : SSetW.IsWeakEquivalence (((sHomFunctor M).obj (op A)).map F.i) := by
    refine SSetW.IsWeakEquivalence.of_comp_left hr ?_
    rw [← Functor.map_comp, F.i_r, CategoryTheory.Functor.map_id]
    exact SSetW.isWeakEquivalence_id _
  rw [← F.fac, Functor.map_comp]
  exact hi.comp hp

/-- **Contravariant weak invariance**: a weak map `f : A ⟶ A'` between cofibrant objects induces
a weak equivalence `Map(A', B) ⟶ Map(A, B)` for every fibrant `B`. -/
theorem isWeakEquivalence_sHom_comap (D : SimplicialModelData M) (B : M) [IsFibrant B] {A A' : M} [IsCofibrant A]
    [IsCofibrant A'] (f : A ⟶ A') [WeakEquivalence f] :
    SSetW.IsWeakEquivalence (((sHomFunctor M).map f.op).app B) := by
  let F := CofibrantBrownFactorization.mk' f
    (MorphismProperty.factorizationData (cofibrations M) (trivialFibrations M)
      (coprod.desc f (𝟙 A')))
  have : Cofibration F.i := (cofibration_iff _).2 F.hi
  have : IsCofibrant F.Z := isCofibrant_of_cofibration F.i
  have hs := (sm7_terminal D B F.s).2 inferInstance
  have hi := (sm7_terminal D B F.i).2 inferInstance
  have hp : SSetW.IsWeakEquivalence (((sHomFunctor M).map F.p.op).app B) := by
    refine SSetW.IsWeakEquivalence.of_comp_left hs ?_
    rw [← NatTrans.comp_app, ← Functor.map_comp, ← op_comp, F.s_p, op_id, CategoryTheory.Functor.map_id,
      NatTrans.id_app]
    exact SSetW.isWeakEquivalence_id _
  rw [← F.fac, op_comp, Functor.map_comp, NatTrans.comp_app]
  exact hp.comp hi

end SimplicialModelData

end StableAdams.GammaSpaceHomotopyTheory.PuncturedCellRetraction
