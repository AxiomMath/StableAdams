module

public import StableAdams.AlgebraicTopology.ModelCategory.Reedy.ModelStructure
public import Mathlib.CategoryTheory.Limits.FunctorCategory.Shapes.Products
public import Mathlib.CategoryTheory.Sites.LocalSite
public import StableAdams.AlgebraicTopology.ModelCategory.KanQuillen.ModelStructure
public import StableAdams.AlgebraicTopology.ModelCategory.CosimplicialFrame.ParametrizedAdjunction
import Mathlib.AlgebraicTopology.ModelCategory.BrownLemma
import Mathlib.Tactic.Lemma
import StableAdams.AlgebraicTopology.ModelCategory.CosimplicialFrame.KanFibration
import StableAdams.AlgebraicTopology.ModelCategory.KanQuillen.TrivialFibrationLifting
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Brown calculus for resolution hom objects

In an ordinary model category `M` with small (co)limits, `H(F, T)_n = Hom_M(F^n, T)`.

* For a Reedy trivial cofibration `τ : F → G` and fibrant `T`, `H(τ, T) : H(G, T) → H(F, T)` lifts
  every monomorphism: its boundary squares are the relative latching maps against `T → ∗`.
* For Reedy-cofibrant `F`, `H(F, -)` sends trivial fibrations to maps lifting every monomorphism.
* Hence (Brown factorizations, `HomotopicalAlgebra.CofibrantBrownFactorization` in the Reedy model
  category and `FibrantBrownFactorization` in `M`) `H(-, T)` sends objectwise weak maps between
  Reedy-cofibrant objects, and `H(F, -)` weak maps between fibrant objects, to weak equivalences.
-/

open CategoryTheory Limits HomotopicalAlgebra Simplicial Opposite MorphismProperty

set_option linter.unusedSectionVars false

namespace StableAdams.SectionedFibrationClassification

namespace HomBrown

universe v u

open SSet Frame StableAdams.GammaSpaceHomotopyTheory

variable {M : Type u} [Category.{v} M] [HasColimitsOfSize.{0, v} M] [ModelCategory M]
  [HasColimitsOfSize.{0, 0} M] [HasLimitsOfSize.{0, 0} M]

local notation "R" => SimplexReedy.reedy

attribute [local instance] Reedy.hasPushouts_of_small Reedy.hasPullbacks_of_small

lemma isIso_homNat_terminal {F G : SimplexCategory ⥤ M} (τ : F ⟶ G) : IsIso ((homNat τ).app (⊤_ M)) :=
  ⟨⟨(isTerminal_homObj_terminal G).from _, (isTerminal_homObj_terminal G).hom_ext _ _,
    (isTerminal_homObj_terminal F).hom_ext _ _⟩⟩

/-- **A Reedy trivial cofibration induces a map lifting every monomorphism** on `H(-, T)`, `T`
fibrant. -/
theorem homNat_rlp_mono {F G : SimplexCategory ⥤ M} (τ : F ⟶ G)
    (hτ : Reedy.reedyCof R M τ ∧ Reedy.reedyW M τ) (T : M) [IsFibrant T] :
    (monomorphisms SSet.{v}).rlp ((homNat τ).app T) := by
  have hT : Fibration (terminal.from T) := (isFibrant_iff T).1 inferInstance
  have hπ := relRestr_rlp_mono τ (terminal.from T) (fun n => by
    obtain ⟨_, _⟩ := (mem_trivialCofibrations_iff _).1 (bdrySq_trivialCofibration τ hτ n)
    infer_instance)
  have := isIso_homNat_terminal τ
  have hfst : IsIso (relRestr τ (terminal.from T)).fst := by
    have : IsIso ((homBif.map τ.op).app (⊤_ M)) := this
    change IsIso (pullback.fst _ _)
    exact pullback_fst_iso_of_right_iso _ _
  have e : (homNat τ).app T = (relRestr τ (terminal.from T)).π ≫ (relRestr τ (terminal.from T)).fst :=
    (pullback.lift_fst _ _ _).symm
  rw [e]
  exact MorphismProperty.comp_mem _ _ _ hπ (MorphismProperty.rlp_of_isIso _ _)

lemma we_of_rlp {X Y : SSet.{v}} (p : X ⟶ Y) (hp : (monomorphisms SSet.{v}).rlp p) :
    letI := StableAdams.GammaSpaceHomotopyTheory.KanQuillen.modelCategory.{v}
    WeakEquivalence p :=
  letI := StableAdams.GammaSpaceHomotopyTheory.KanQuillen.modelCategory.{v}
  ((KQ.fibration_weakEquivalence_iff p).2 hp).2

/-- `H(-, T)` is contravariantly functorial. -/
lemma homNat_comp {F G H : SimplexCategory ⥤ M} (σ : F ⟶ G) (τ : G ⟶ H) (T : M) :
    (homNat (σ ≫ τ)).app T = (homNat τ).app T ≫ (homNat σ).app T := by
  ext U φ
  exact Category.assoc _ _ _

lemma homNat_id (F : SimplexCategory ⥤ M) (T : M) : (homNat (𝟙 F)).app T = 𝟙 _ := by
  ext U φ
  exact Category.id_comp _

attribute [local instance] StableAdams.GammaSpaceHomotopyTheory.KanQuillen.modelCategory

/-- A cosimplicial object as a Reedy diagram. -/
def asR (F : SimplexCategory ⥤ M) : Reedy.ReedyDiagram R M := F

/-- Objects of the initial cosimplicial object are initial. -/
noncomputable def initial_obj_isInitial (x : SimplexCategory) : IsInitial ((⊥_ (SimplexCategory ⥤ M)).obj x) :=
  IsInitial.isInitialObj ((evaluation SimplexCategory M).obj x) _ initialIsInitial

/-- **Reedy-cofibrant cosimplicial objects are cofibrant in the Reedy model structure.** -/
theorem isCofibrant_of_latch (X : Reedy.ReedyDiagram R M)
    (h : ∀ x, Cofibration (Reedy.latchMap R (X : SimplexCategory ⥤ M) x)) : IsCofibrant X := by
  rw [isCofibrant_iff, HomotopicalAlgebra.cofibration_iff]
  intro x
  let cc : ∀ Y : M, Cocone (Reedy.latchDiag R (x := x) le_rfl ⋙
      Reedy.restr R (⊥_ (SimplexCategory ⥤ M)) (SimplexReedy.reedy.deg x)) :=
    fun Y => { pt := Y
               ι := { app := fun a => (initial_obj_isInitial _).to Y
                      naturality := fun _ _ _ => (initial_obj_isInitial _).hom_ext _ _ } }
  have hI : IsInitial (Reedy.latchF R (⊥_ (SimplexCategory ⥤ M)) x) :=
    IsInitial.ofUniqueHom (fun Y => colimit.desc _ (cc Y))
      (fun Y f => colimit.hom_ext fun a => (initial_obj_isInitial _).hom_ext _ _)
  haveI : IsIso (Reedy.latchMap R (⊥_ (SimplexCategory ⥤ M)) x) :=
    ⟨⟨(initial_obj_isInitial x).to _, hI.hom_ext _ _, (initial_obj_isInitial x).hom_ext _ _⟩⟩
  have e := Reedy.inr_relLatch R (initial.to X : (⊥_ (Reedy.ReedyDiagram R M) : SimplexCategory ⥤ M) ⟶ X) x
  have : IsIso (pushout.inr (Reedy.latchMap R (⊥_ (Reedy.ReedyDiagram R M) : SimplexCategory ⥤ M) x)
      (Reedy.latchFMap R (initial.to X : (⊥_ (Reedy.ReedyDiagram R M) : SimplexCategory ⥤ M) ⟶ X) x)) := by
    have : IsIso (Reedy.latchMap R (⊥_ (Reedy.ReedyDiagram R M) : SimplexCategory ⥤ M) x) := by
      change IsIso (Reedy.latchMap R (⊥_ (SimplexCategory ⥤ M)) x); infer_instance
    infer_instance
  have hrel : Reedy.relLatch R (initial.to X : (⊥_ (Reedy.ReedyDiagram R M) : SimplexCategory ⥤ M) ⟶ X) x =
      inv (pushout.inr _ _) ≫ Reedy.latchMap R (X : SimplexCategory ⥤ M) x := by
    rw [← e, IsIso.inv_hom_id_assoc]
  rw [hrel]
  exact (cofibrations M).comp_mem _ _ ((cofibrations M).of_isIso _) ((cofibration_iff _).1 (h x))

/-- **`H(-, T)` sends objectwise weak maps between Reedy-cofibrant objects to weak equivalences.** -/
theorem homNat_weq {F G : SimplexCategory ⥤ M} (hF : IsReedyCofibrant F) (hG : IsReedyCofibrant G) (u : F ⟶ G)
    (hu : ∀ x, WeakEquivalence (u.app x)) (T : M) [IsFibrant T] : SSetW.IsWeakEquivalence ((homNat u).app T) := by
  haveI := isCofibrant_of_latch (asR F) hF
  haveI := isCofibrant_of_latch (asR G) hG
  let u' : asR F ⟶ asR G := u
  haveI : WeakEquivalence u' := (HomotopicalAlgebra.weakEquivalence_iff u').2 fun x =>
    (HomotopicalAlgebra.weakEquivalence_iff _).1 (hu x)
  obtain ⟨h⟩ : Nonempty (CofibrantBrownFactorization u') := inferInstance
  have hi : Reedy.reedyCof R M h.i ∧ Reedy.reedyW M h.i :=
    ⟨h.hi, (HomotopicalAlgebra.weakEquivalence_iff (C := Reedy.ReedyDiagram R M) h.i).1 inferInstance⟩
  have hs : Reedy.reedyCof R M h.s ∧ Reedy.reedyW M h.s :=
    ⟨(HomotopicalAlgebra.cofibration_iff (C := Reedy.ReedyDiagram R M) h.s).1 inferInstance,
      (HomotopicalAlgebra.weakEquivalence_iff (C := Reedy.ReedyDiagram R M) h.s).1 inferInstance⟩
  have wi := we_of_rlp _ (homNat_rlp_mono h.i hi T)
  have ws := we_of_rlp _ (homNat_rlp_mono h.s hs T)
  have e1 : (homNat h.p).app T ≫ (homNat h.s).app T = 𝟙 _ :=
    (homNat_comp h.s h.p T).symm.trans ((congrArg (fun g => (homNat g).app T) h.s_p).trans (homNat_id _ T))
  haveI : WeakEquivalence (𝟙 ((homFunctor (G : SimplexCategory ⥤ M)).obj T)) :=
    ((KQ.fibration_weakEquivalence_iff _).2 (MorphismProperty.rlp_of_isIso _ _)).2
  have : WeakEquivalence ((homNat h.p).app T ≫ (homNat h.s).app T) := by rw [e1]; infer_instance
  have wp : WeakEquivalence ((homNat h.p).app T) := weakEquivalence_of_postcomp ((homNat h.p).app T) ((homNat h.s).app T)
  have e2 : (homNat u).app T = (homNat h.p).app T ≫ (homNat h.i).app T :=
    (congrArg (fun g => (homNat g).app T) h.fac.symm).trans (homNat_comp h.i h.p T)
  rw [← KanQuillen.weakEquivalence_iff, e2]
  exact (HomotopicalAlgebra.weakEquivalence_iff _).2 ((weakEquivalences _).comp_mem _ _
    ((HomotopicalAlgebra.weakEquivalence_iff _).1 wp) ((HomotopicalAlgebra.weakEquivalence_iff _).1 wi))

end HomBrown

end StableAdams.SectionedFibrationClassification
